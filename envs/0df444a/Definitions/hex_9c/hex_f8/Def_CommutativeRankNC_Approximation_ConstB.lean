-- Prove2me | Definitions.hex_9c.hex_f8.Def_CommutativeRankNC_Approximation_ConstB
-- name    : CommutativeRankNC_Approximation_ConstB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:22:11.555095+00:00
-- url     : https://prove2.me/theorems/9cf8d09b-2457-50fd-8a3f-1128d33ef20b
-- title:
--   Field arithmetic and sign seeds as index expressions
-- statement:
--   Index expressions computing the mission's finite-field operations in $\mathbb F_{2^r}$ (addition, multiplication, powers, inverses, the trace bit), the seed evaluations and sign bits of the 4-wise independent sign family, the subset sign sums of the polarization directions, and two's-complement bits, each with an evaluation lemma stating that it computes the corresponding mission function.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_e6.hex_e2.Def_CommutativeRankNC_Approximation_ConstA
import Definitions.hex_ec.hex_be.Def_CommutativeRankNC_Approximation_Boosting
section
open Polynomial
namespace CommutativeRankNC.Approximation
namespace CN
theorem fieldCard_eq (m : ℕ) : fieldCard m = 2 ^ fieldDegree m := rfl
theorem fieldCard_pos (m : ℕ) : 0 < fieldCard m := by rw [fieldCard_eq]; positivity
theorem mod_two_pow_bit (a r i : ℕ) :
    a % 2 ^ r / 2 ^ i % 2 = if i < r then a / 2 ^ i % 2 else 0 := by
  rw [← dsum_bits a r, dsum_div_two_pow _ _ (fun j => by omega)]
theorem testBit_ite_eq (a i : ℕ) :
    (if a.testBit i then (1 : ZMod 2) else 0) = ((a / 2 ^ i : ℕ) : ZMod 2) := by
  rw [natCast_zmod2_eq_mod, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ i) with h | h <;> simp [h]
theorem sum_testBit_eq_PZ (r a : ℕ) :
    ∑ j ∈ Finset.range r, C (if a.testBit j then (1 : ZMod 2) else 0) * X ^ j = PZ (a % 2 ^ r) := by
  ext i
  rw [finsetSum_coeff, coeff_PZ]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq, natCast_zmod2_eq_mod, mod_two_pow_bit]
  simp only [Finset.mem_range]
  by_cases h : i < r
  · rw [if_pos h, if_pos h, testBit_ite_eq, natCast_zmod2_eq_mod]
  · rw [if_neg h, if_neg h]; simp
theorem PZ_add_two_pow (d c : ℕ) (hc : c < 2 ^ d) : PZ (2 ^ d + c) = X ^ d + PZ c := by
  ext j
  rw [coeff_add, coeff_X_pow, coeff_PZ, coeff_PZ]
  rcases lt_trichotomy j d with h | h | h
  · rw [if_neg (by omega)]
    have e : 2 ^ d + c = c + 2 ^ j * 2 ^ (d - j) := by
      rw [← pow_add, Nat.add_sub_cancel' h.le]; ring
    rw [e, Nat.add_mul_div_left _ _ (by positivity)]
    obtain ⟨t, ht⟩ : ∃ t, d - j = t + 1 := ⟨d - j - 1, by omega⟩
    rw [ht, pow_succ]; push_cast
    rw [show (2 : ZMod 2) = 0 from rfl]; ring
  · subst h
    rw [if_pos rfl, Nat.add_div_of_dvd_right (dvd_refl _), Nat.div_self (by positivity),
      Nat.div_eq_of_lt hc]
    simp
  · rw [if_neg (by omega)]
    have h1 : 2 ^ d + c < 2 ^ j := by
      calc 2 ^ d + c < 2 ^ d + 2 ^ d := by omega
        _ = 2 ^ (d + 1) := by ring
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
    rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt (by omega)]; simp
theorem binaryPolynomial_eq (r a : ℕ) : binaryPolynomial r a = PZ (2 ^ r + a % 2 ^ r) := by
  rw [binaryPolynomial, sum_testBit_eq_PZ, PZ_add_two_pow _ _ (Nat.mod_lt _ (by positivity))]
theorem fieldRepresentative_eq (m a : ℕ) : fieldRepresentative m a = PZ (a % fieldCard m) := by
  rw [fieldRepresentative, sum_testBit_eq_PZ]; rfl
theorem fieldPolynomial_eq (m : ℕ) :
    fieldPolynomial m = PZ (fieldCard m + fieldPolynomialCode m % fieldCard m) := by
  rw [fieldPolynomial, binaryPolynomial_eq]; rfl
theorem packField_PZ (m x : ℕ) (hx : x < fieldCard m) : packField m (PZ x) = x := by
  rw [packField]
  have : ∑ j ∈ Finset.range (fieldDegree m), ((PZ x).coeff j).val * 2 ^ j =
      dsum (fieldDegree m) (fun j => x / 2 ^ j % 2) := by
    unfold dsum
    apply Finset.sum_congr rfl; intro j _
    rw [coeff_PZ, ZMod.val_natCast, mul_comm]
  rw [this, dsum_bits, ← fieldCard_eq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx]
theorem clmulN_spec' (L L2 a b : ℕ) (ha : a * 2 ^ L ≤ 2 ^ L2) (hb : b < 2 ^ L) :
    PZ (clmulN L L2 a b) = PZ a * PZ b ∧ clmulN L L2 a b < 2 ^ L2 := by
  rcases clmulN_spec L L2 a b ha hb with h | ⟨h0, h1⟩
  · exact h
  · subst h0
    have : b = 0 := by simpa using hb
    rw [h1, this, PZ_zero]; simp
theorem fieldMul_eq (m a b : ℕ) :
    fieldMul m a b = pmodN (2 * fieldDegree m) (fieldDegree m)
      (clmulN (fieldDegree m) (2 * fieldDegree m) (a % fieldCard m) (b % fieldCard m))
      (fieldCard m + fieldPolynomialCode m % fieldCard m) := by
  set r := fieldDegree m with hr
  have hq : fieldCard m = 2 ^ r := rfl
  have hqp : 0 < fieldCard m := fieldCard_pos m
  have ha : a % fieldCard m * 2 ^ r ≤ 2 ^ (2 * r) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul_right _ (hq ▸ (Nat.mod_lt _ hqp).le)
  obtain ⟨h1, h2⟩ := clmulN_spec' r (2 * r) _ _ ha (Nat.mod_lt b hqp : b % fieldCard m < 2 ^ r)
  have hc : fieldPolynomialCode m % fieldCard m < 2 ^ r := hq ▸ Nat.mod_lt _ hqp
  have key := PZ_pmodN (2 * r) r _ _ (by omega) h2 hc
  rw [← hq] at key
  rw [fieldMul, fieldRepresentative_eq, fieldRepresentative_eq, fieldPolynomial_eq, ← h1, key]
  exact packField_PZ m _ (pmodN_lt _ _ _ _ (by omega) h2 hc)
theorem fieldAdd_eq (m a b : ℕ) :
    fieldAdd m a b = xorN (fieldDegree m) (a % fieldCard m) (b % fieldCard m) := by
  have hqp := fieldCard_pos m
  have h := PZ_xorN (L := fieldDegree m) (a := a % fieldCard m) (b := b % fieldCard m)
    (Nat.mod_lt _ hqp) (Nat.mod_lt _ hqp)
  rw [fieldAdd, fieldRepresentative_eq, fieldRepresentative_eq, ← h]
  exact packField_PZ m _ (xorN_lt _ _ _)
theorem fieldMul_lt (m a b : ℕ) : fieldMul m a b < fieldCard m := by
  unfold fieldMul packField; exact Nat.mod_lt _ (fieldCard_pos m)
theorem fieldAdd_lt (m a b : ℕ) : fieldAdd m a b < fieldCard m := by
  unfold fieldAdd packField; exact Nat.mod_lt _ (fieldCard_pos m)
theorem fieldPow_eq_foldl (m a d : ℕ) :
    fieldPow m a d = (List.range d).foldl (fun acc _ => fieldMul m a acc) 1 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [List.range_succ, List.foldl_append, ← ih]; rfl
theorem rawTrace_eq (m a : ℕ) :
    rawTrace m a = (List.range (fieldDegree m)).foldl
      (fun acc j => fieldAdd m acc (fieldPow m a (2 ^ j))) 0 := by
  rw [rawTrace, List.foldl_map]
theorem fieldCard_pow (m j : ℕ) : fieldCard m ^ j = 2 ^ (fieldDegree m * j) := by
  rw [fieldCard_eq, ← pow_mul]
theorem seedEvaluation_eq (m t a i : ℕ) :
    seedEvaluation m t a i = (List.range t).foldl (fun acc j =>
      fieldAdd m acc (fieldMul m (a / 2 ^ (fieldDegree m * j) % fieldCard m) (fieldPow m i j))) 0 := by
  rw [seedEvaluation, List.foldl_map]
  simp only [seedCoefficient, fieldCard_pow]
theorem PZ_pmodN' (L d p c : ℕ) (hp : p < 2 ^ L) (hc : c < 2 ^ d) :
    PZ p %ₘ PZ (2 ^ d + c) = PZ (pmodN L d p (2 ^ d + c)) := by
  by_cases hdL : d ≤ L
  · exact PZ_pmodN L d p c hdL hp hc
  · have h0 : pmodN L d p (2 ^ d + c) = p := by simp [pmodN, show L - d = 0 by omega]
    rw [h0]
    obtain ⟨hm, hdeg⟩ := PZ_monic_of d c hc
    rw [modByMonic_eq_self_iff hm, degree_eq_natDegree hm.ne_zero, hdeg]
    exact degree_PZ_lt (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) (by omega)))
theorem passes_eq (r a : ℕ) :
    passesIrreducibilityTest r a = (List.range (r / 2)).all (fun j =>
      (List.range (2 ^ (j + 1))).all (fun b =>
        decide (0 < pmodN (r + 1) (j + 1) (2 ^ r + a % 2 ^ r) (2 ^ (j + 1) + b % 2 ^ (j + 1))))) := by
  rw [passesIrreducibilityTest, List.range_succ_eq_map]
  simp only [List.drop_succ_cons, List.drop_zero, List.all_map, Function.comp_def,
    Nat.succ_eq_add_one]
  congr 1; funext j; congr 1; funext b
  have hp : 2 ^ r + a % 2 ^ r < 2 ^ (r + 1) := by
    rw [pow_succ]; have := Nat.mod_lt a (show 0 < 2 ^ r by positivity); omega
  rw [binaryPolynomial_eq, binaryPolynomial_eq,
    PZ_pmodN' (r + 1) (j + 1) _ _ hp (Nat.mod_lt _ (by positivity))]
  simp only [ne_eq, PZ_eq_zero_iff, Nat.pos_iff_ne_zero]
def findN (P : ℕ → ℕ) (n : ℕ) : ℕ :=
  (List.range n).foldl (fun acc j => if acc < 1 then (if 0 < P j then j + 1 else acc) else acc) 0
theorem findN_eq (P : ℕ → ℕ) (n : ℕ) :
    findN P n = (((List.range n).find? (fun j => decide (0 < P j))).map (· + 1)).getD 0 := by
  unfold findN
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.find?_append]
    cases h : (List.range n).find? (fun j => decide (0 < P j)) with
    | none =>
      by_cases hP : 0 < P n
      · simp [hP]
      · simp [hP]
    | some j => simp
theorem allN_eq (T : ℕ → ℕ) (n : ℕ) :
    (List.range n).foldl (fun acc j => if 0 < acc then (if 0 < T j then 1 else 0) else 0) 1
      = if (List.range n).all (fun j => decide (0 < T j)) then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.all_append]
    by_cases h1 : (List.range n).all (fun j => decide (0 < T j)) <;>
      by_cases h2 : 0 < T n <;> simp [h1, h2]
def clogN (x : ℕ) : ℕ := (List.range x).foldl (fun acc _ => if 2 ^ acc < x then acc + 1 else acc) 0
theorem clogN_prefix (x j : ℕ) :
    (List.range j).foldl (fun acc _ => if 2 ^ acc < x then acc + 1 else acc) 0 =
      min j (Nat.clog 2 x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hj : j < Nat.clog 2 x
    · rw [min_eq_left hj.le, if_pos ((Nat.lt_clog_iff_pow_lt (by norm_num)).1 hj),
        min_eq_left (by omega)]
    · rw [min_eq_right (by omega), if_neg (not_lt.2 (Nat.le_pow_clog (by norm_num) x)),
        min_eq_right (by omega)]
theorem clogN_eq (x : ℕ) : clogN x = Nat.clog 2 x := by
  rw [clogN, clogN_prefix, min_eq_right]
  exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
theorem seedCard_eq (s : ℕ) : seedCard s 4 = 2 ^ (4 * fieldDegree s) := by
  rw [seedCard, fieldCard_eq, ← pow_mul, mul_comm]
theorem seedCard_pow (s j : ℕ) : seedCard s 4 ^ j = 2 ^ (4 * fieldDegree s * j) := by
  rw [seedCard_eq, ← pow_mul]
@[simp] theorem decide_pos_ite (b : Bool) : decide (0 < (if b = true then 1 else 0 : ℕ)) = b := by
  cases b <;> rfl
end CN
namespace UC
namespace CE
def bitE (x b : E) : E := .mod (.div x (.pow2 b)) (.c 2)
def eqE (a b x y : E) : E := .lt a b y (.lt b a y x)
def maxE (a b : E) : E := .lt a b b a
def xorE (L a b : E) : E :=
  .iter L (.add (.v 0) (.mul (.pow2 (.v 1))
    (.mod (.add (bitE (sh a) (.v 1)) (bitE (sh b) (.v 1))) (.c 2)))) (.c 0)
def clmulE (L L2 a b : E) : E :=
  .iter L (xorE (sh L2) (.v 0) (.mul (bitE (sh b) (.v 1)) (.mul (sh a) (.pow2 (.v 1))))) (.c 0)
def pmodE (L d p f : E) : E :=
  .iter (.sub L d) (eqE (bitE (.v 0) (.sub (.sub (sh L) (.c 1)) (.v 1))) (.c 1)
    (xorE (sh L) (.v 0) (.mul (sh f) (.pow2 (.sub (.sub (.sub (sh L) (.c 1)) (.v 1)) (sh d)))))
    (.v 0)) p
def clogE (x : E) : E := .iter x (.lt (.pow2 (.v 0)) (sh x) (.add (.v 0) (.c 1)) (.v 0)) (.c 0)
def rE (m : E) : E := clogE (maxE (.c 2) m)
def qE (m : E) : E := .pow2 (rE m)
def allE (n t : E) : E := .iter n (.lt (.c 0) (.v 0) (.lt (.c 0) t (.c 1) (.c 0)) (.c 0)) (.c 1)
def findE (n p : E) : E :=
  .sub (.iter n (.lt (.v 0) (.c 1) (.lt (.c 0) p (.add (.v 1) (.c 1)) (.v 0)) (.v 0)) (.c 0)) (.c 1)
def passesE (r a : E) : E :=
  allE (.div r (.c 2)) (allE (.pow2 (.add (.v 1) (.c 1)))
    (pmodE (.add (sh (sh r)) (.c 1)) (.add (.v 3) (.c 1))
      (.add (.pow2 (sh (sh r))) (.mod (sh (sh a)) (.pow2 (sh (sh r)))))
      (.add (.pow2 (.add (.v 3) (.c 1))) (.mod (.v 1) (.pow2 (.add (.v 3) (.c 1)))))))
def fieldPolynomialCodeE (m : E) : E := findE (qE m) (passesE (sh (rE m)) (.v 1))
def fieldMulE (m a b : E) : E :=
  pmodE (.mul (.c 2) (rE m)) (rE m)
    (clmulE (rE m) (.mul (.c 2) (rE m)) (.mod a (qE m)) (.mod b (qE m)))
    (.add (qE m) (.mod (fieldPolynomialCodeE m) (qE m)))
def fieldAddE (m a b : E) : E := xorE (rE m) (.mod a (qE m)) (.mod b (qE m))
def fieldPowE (m a d : E) : E := .iter d (fieldMulE (sh m) (sh a) (.v 0)) (.c 1)
def fieldInvE (m a : E) : E :=
  findE (qE m) (eqE (fieldMulE (sh m) (sh a) (.v 1)) (.c 1) (.c 1) (.c 0))
def rawTraceE (m a : E) : E :=
  .iter (rE m) (fieldAddE (sh m) (.v 0) (fieldPowE (sh m) (sh a) (.pow2 (.v 1)))) (.c 0)
def traceBitE (m a : E) : E := eqE (rawTraceE m a) (.c 1) (.c 1) (.c 0)
def seedEvaluationE (m t a i : E) : E :=
  .iter t (fieldAddE (sh m) (.v 0) (fieldMulE (sh m)
    (.mod (.div (sh a) (.pow2 (.mul (rE (sh m)) (.v 1)))) (qE (sh m)))
    (fieldPowE (sh m) (sh i) (.v 1)))) (.c 0)
def signSeedE (m t a i : E) : E := traceBitE m (seedEvaluationE m t a i)
def subsetSignSumOffE (k : ℕ) (s tuple subset i : E) : E :=
  .iter (.c k) (.add (.v 0) (eqE (bitE (sh subset) (.v 1)) (.c 1)
    (eqE (signSeedE (sh s) (.c 4)
      (.mod (.div (sh tuple) (.pow2 (.mul (.mul (.c 4) (rE (sh s))) (.v 1))))
        (.pow2 (.mul (.c 4) (rE (sh s))))) (sh i)) (.c 1) (.c 0) (.c 2))
    (.c 1))) (.c 0)
def twosBitE (u k L b : E) : E :=
  .lt b L (.lt u k (bitE (.sub (.pow2 L) (.sub k u)) (.lt b L b L)) (bitE (.sub u k) (.lt b L b L)))
    (.lt u k (.c 1) (.c 0))
section
variable (N : ℕ) (σ : List ℕ)
@[simp] theorem eval_bitE (x b : E) : (bitE x b).eval N σ = x.eval N σ / 2 ^ b.eval N σ % 2 := rfl
@[simp] theorem eval_eqE (a b x y : E) :
    (eqE a b x y).eval N σ = if a.eval N σ = b.eval N σ then x.eval N σ else y.eval N σ := by
  simp only [eqE, E.eval]
  split_ifs <;> omega
@[simp] theorem eval_maxE (a b : E) : (maxE a b).eval N σ = max (a.eval N σ) (b.eval N σ) := by
  simp only [maxE, E.eval]
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (not_lt.1 h)).symm
@[simp] theorem eval_xorE (L a b : E) :
    (xorE L a b).eval N σ = CN.xorN (L.eval N σ) (a.eval N σ) (b.eval N σ) := by
  rw [xorE, eval_iter, CN.xorN]
  simp only [E.eval, eval_bitE, eval_sh, List.getD_cons_zero, List.getD_cons_succ]
@[simp] theorem eval_clmulE (L L2 a b : E) :
    (clmulE L L2 a b).eval N σ = CN.clmulN (L.eval N σ) (L2.eval N σ) (a.eval N σ) (b.eval N σ) := by
  rw [clmulE, eval_iter, CN.clmulN]
  simp only [E.eval, eval_xorE, eval_bitE, eval_sh, List.getD_cons_zero, List.getD_cons_succ]
@[simp] theorem eval_pmodE (L d p f : E) :
    (pmodE L d p f).eval N σ = CN.pmodN (L.eval N σ) (d.eval N σ) (p.eval N σ) (f.eval N σ) := by
  rw [pmodE, eval_iter, CN.pmodN]
  simp only [E.eval, eval_eqE, eval_xorE, eval_bitE, eval_sh, List.getD_cons_zero,
    List.getD_cons_succ]
  rfl
@[simp] theorem eval_clogE (x : E) : (clogE x).eval N σ = Nat.clog 2 (x.eval N σ) := by
  rw [clogE, eval_iter, ← CN.clogN_eq, CN.clogN]
  simp only [E.eval, eval_sh, List.getD_cons_zero, List.getD_cons_succ]
@[simp] theorem eval_rE (m : E) : (rE m).eval N σ = fieldDegree (m.eval N σ) := by
  rw [rE, eval_clogE, eval_maxE]; rfl
@[simp] theorem eval_qE (m : E) : (qE m).eval N σ = fieldCard (m.eval N σ) := by
  rw [qE]; simp only [E.eval, eval_rE]; rfl
theorem eval_allE (n t : E) (T : ℕ → ℕ) (h : ∀ a j, t.eval N (a :: j :: σ) = T j) :
    (allE n t).eval N σ =
      if (List.range (n.eval N σ)).all (fun j => decide (0 < T j)) then 1 else 0 := by
  rw [allE, eval_iter]
  simp only [E.eval, h, List.getD_cons_zero]
  exact CN.allN_eq T _
theorem eval_findE (n p : E) (P : ℕ → ℕ) (h : ∀ a j, p.eval N (a :: j :: σ) = P j) :
    (findE n p).eval N σ = ((List.range (n.eval N σ)).find? (fun j => decide (0 < P j))).getD 0 := by
  rw [findE]
  show (E.iter _ _ _).eval N σ - 1 = _
  rw [eval_iter]
  simp only [E.eval, h, List.getD_cons_zero, List.getD_cons_succ]
  have := CN.findN_eq P (n.eval N σ)
  unfold CN.findN at this
  rw [this]
  cases (List.range (n.eval N σ)).find? (fun j => decide (0 < P j)) <;> simp
@[simp] theorem eval_passesE (r a : E) :
    (passesE r a).eval N σ = if passesIrreducibilityTest (r.eval N σ) (a.eval N σ) then 1 else 0 := by
  rw [passesE, CN.passes_eq]
  have hin : ∀ acc j, (allE (.pow2 (.add (.v 1) (.c 1)))
      (pmodE (.add (sh (sh r)) (.c 1)) (.add (.v 3) (.c 1))
        (.add (.pow2 (sh (sh r))) (.mod (sh (sh a)) (.pow2 (sh (sh r)))))
        (.add (.pow2 (.add (.v 3) (.c 1))) (.mod (.v 1) (.pow2 (.add (.v 3) (.c 1))))))).eval N
        (acc :: j :: σ) =
      if (List.range (2 ^ (j + 1))).all (fun b => decide (0 < CN.pmodN (r.eval N σ + 1) (j + 1)
        (2 ^ r.eval N σ + a.eval N σ % 2 ^ r.eval N σ) (2 ^ (j + 1) + b % 2 ^ (j + 1)))) then 1
      else 0 := by
    intro acc j
    rw [eval_allE _ _ _ _ (fun b => CN.pmodN (r.eval N σ + 1) (j + 1)
        (2 ^ r.eval N σ + a.eval N σ % 2 ^ r.eval N σ) (2 ^ (j + 1) + b % 2 ^ (j + 1)))]
    · simp only [E.eval, List.getD_cons_zero, List.getD_cons_succ]
    · intro acc' b
      simp only [eval_pmodE, E.eval, eval_sh, List.getD_cons_zero, List.getD_cons_succ]
  rw [eval_allE _ _ _ _ _ hin]
  simp only [E.eval, CN.decide_pos_ite]
@[simp] theorem eval_fieldPolynomialCodeE (m : E) :
    (fieldPolynomialCodeE m).eval N σ = fieldPolynomialCode (m.eval N σ) := by
  rw [fieldPolynomialCodeE, eval_findE N σ _ _
    (fun j => if passesIrreducibilityTest (fieldDegree (m.eval N σ)) j then 1 else 0)]
  · rw [eval_qE, fieldPolynomialCode]
    congr 1; congr 1; funext j; exact CN.decide_pos_ite _
  · intro acc j
    simp only [eval_passesE, eval_sh, eval_rE, E.eval, List.getD_cons_zero, List.getD_cons_succ]
@[simp] theorem eval_fieldMulE (m a b : E) :
    (fieldMulE m a b).eval N σ = fieldMul (m.eval N σ) (a.eval N σ) (b.eval N σ) := by
  rw [fieldMulE, eval_pmodE, CN.fieldMul_eq]
  simp only [E.eval, eval_clmulE, eval_rE, eval_qE, eval_fieldPolynomialCodeE]
@[simp] theorem eval_fieldAddE (m a b : E) :
    (fieldAddE m a b).eval N σ = fieldAdd (m.eval N σ) (a.eval N σ) (b.eval N σ) := by
  rw [fieldAddE, eval_xorE, CN.fieldAdd_eq]
  simp only [E.eval, eval_rE, eval_qE]
@[simp] theorem eval_fieldPowE (m a d : E) :
    (fieldPowE m a d).eval N σ = fieldPow (m.eval N σ) (a.eval N σ) (d.eval N σ) := by
  rw [fieldPowE, eval_iter, CN.fieldPow_eq_foldl]
  simp only [eval_fieldMulE, eval_sh, E.eval, List.getD_cons_zero]
@[simp] theorem eval_fieldInvE (m a : E) :
    (fieldInvE m a).eval N σ = fieldInv (m.eval N σ) (a.eval N σ) := by
  rw [fieldInvE, eval_findE N σ _ _
    (fun j => if fieldMul (m.eval N σ) (a.eval N σ) j = 1 then 1 else 0)]
  · rw [eval_qE, fieldInv]
    congr 1; congr 1; funext j
    split_ifs with h <;> simp [h]
  · intro acc j
    simp only [eval_eqE, eval_fieldMulE, eval_sh, E.eval, List.getD_cons_zero, List.getD_cons_succ]
@[simp] theorem eval_rawTraceE (m a : E) :
    (rawTraceE m a).eval N σ = rawTrace (m.eval N σ) (a.eval N σ) := by
  rw [rawTraceE, eval_iter, CN.rawTrace_eq]
  simp only [eval_fieldAddE, eval_fieldPowE, eval_sh, eval_rE, E.eval, List.getD_cons_zero,
    List.getD_cons_succ]
@[simp] theorem eval_traceBitE (m a : E) :
    (traceBitE m a).eval N σ = if traceBit (m.eval N σ) (a.eval N σ) then 1 else 0 := by
  rw [traceBitE, eval_eqE, eval_rawTraceE, traceBit]
  by_cases h : rawTrace (m.eval N σ) (a.eval N σ) = 1 <;> simp [h, E.eval]
@[simp] theorem eval_seedEvaluationE (m t a i : E) :
    (seedEvaluationE m t a i).eval N σ =
      seedEvaluation (m.eval N σ) (t.eval N σ) (a.eval N σ) (i.eval N σ) := by
  rw [seedEvaluationE, eval_iter, CN.seedEvaluation_eq]
  simp only [eval_fieldAddE, eval_fieldMulE, eval_fieldPowE, eval_rE, eval_qE, eval_sh, E.eval,
    List.getD_cons_zero, List.getD_cons_succ]
@[simp] theorem eval_signSeedE (m t a i : E) :
    (signSeedE m t a i).eval N σ =
      if traceBit (m.eval N σ) (seedEvaluation (m.eval N σ) (t.eval N σ) (a.eval N σ) (i.eval N σ))
      then 1 else 0 := by
  rw [signSeedE, eval_traceBitE, eval_seedEvaluationE]
theorem eval_signSeedE' (m t a i : E) (hi : i.eval N σ < m.eval N σ) :
    (signSeedE m t a i).eval N σ =
      if signSeed (m.eval N σ) (t.eval N σ) (a.eval N σ) ⟨i.eval N σ, hi⟩ then 1 else 0 := by
  rw [eval_signSeedE]; rfl
theorem eval_subsetSignSumOffE (k : ℕ) (s tuple subset i : E) (hi : i.eval N σ < s.eval N σ) :
    (((subsetSignSumOffE k s tuple subset i).eval N σ : ℕ) : ℤ) =
      subsetSignSum k (s.eval N σ) (tuple.eval N σ) (subset.eval N σ) ⟨i.eval N σ, hi⟩ + k := by
  rw [subsetSignSumOffE, eval_iter]
  simp only [E.eval, eval_eqE, eval_bitE, eval_signSeedE, eval_rE, eval_sh, List.getD_cons_zero,
    List.getD_cons_succ]
  rw [CN.foldl_add_range, subsetSignSum, zero_add]
  have hk : ((k : ℕ) : ℤ) = ∑ j ∈ Finset.range k, (1 : ℤ) := by simp
  rw [hk, ← Finset.sum_add_distrib]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rw [CN.seedCard_pow, CN.seedCard_eq, Nat.testBit_eq_decide_div_mod_eq]
  show _ = (if decide _ = true then
      (if traceBit _ (seedEvaluation _ 4 _ (i.eval N σ)) then (-1 : ℤ) else 1) else 0) + 1
  by_cases h1 : subset.eval N σ / 2 ^ j % 2 = 1 <;>
  by_cases h2 : traceBit (s.eval N σ) (seedEvaluation (s.eval N σ) 4
    (tuple.eval N σ / 2 ^ (4 * fieldDegree (s.eval N σ) * j) % 2 ^ (4 * fieldDegree (s.eval N σ)))
    (i.eval N σ)) <;> simp [h1, h2]
theorem eval_twosBitE (u k L b : E) (W : ℕ) (hb : b.eval N σ < W) (hLW : L.eval N σ ≤ W)
    (h1 : u.eval N σ < k.eval N σ + 2 ^ L.eval N σ) (h2 : k.eval N σ ≤ u.eval N σ + 2 ^ L.eval N σ) :
    (twosBitE u k L b).eval N σ =
      (((u.eval N σ : ℤ) - k.eval N σ) % 2 ^ W).toNat / 2 ^ b.eval N σ % 2 := by
  simp only [twosBitE, E.eval, eval_bitE]
  generalize u.eval N σ = u at *
  generalize k.eval N σ = k at *
  generalize L.eval N σ = L at *
  generalize b.eval N σ = b at *
  have hLW' : 2 ^ L ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hLW
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ W := ⟨_, rfl⟩
  have hPz : (2 : ℤ) ^ W = (P : ℤ) := by rw [hP]; push_cast; rfl
  rw [hPz]
  by_cases huk : u < k
  · 
    set x := k - u with hx
    have hval : ((u : ℤ) - k) % (P : ℤ) = ((P - x : ℕ) : ℤ) := by
      have e : (u : ℤ) - k = ((P - x : ℕ) : ℤ) + (-1) * (P : ℤ) := by omega
      rw [e, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hval, Int.toNat_natCast, if_pos huk, if_pos huk]
    have hM : P - x = (2 ^ L - x) + 2 ^ L * (2 ^ (W - L) - 1) := by
      have : 2 ^ L * 2 ^ (W - L) = P := by rw [hP, ← pow_add]; congr 1; omega
      have h3 : 1 ≤ 2 ^ (W - L) := Nat.one_le_two_pow
      rw [Nat.mul_sub, mul_one, this]; omega
    rw [hM]
    split_ifs with hbL
    · have e2 : 2 ^ L * (2 ^ (W - L) - 1) = 2 ^ b * (2 ^ (L - b) * (2 ^ (W - L) - 1)) := by
        rw [← mul_assoc, ← pow_add]; congr 2; omega
      rw [e2, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mod]
      obtain ⟨t, ht⟩ : ∃ t, L - b = t + 1 := ⟨L - b - 1, by omega⟩
      rw [ht, pow_succ]
      simp [Nat.mul_mod, Nat.mul_assoc, Nat.mul_left_comm]
    · have hy : 2 ^ L - x < 2 ^ L := by omega
      have e3 : 2 ^ b = 2 ^ L * 2 ^ (b - L) := by rw [← pow_add]; congr 1; omega
      rw [e3, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt hy, zero_add]
      have := Nat.testBit_two_pow_sub_one (W - L) (b - L)
      rw [Nat.testBit_eq_decide_div_mod_eq] at this
      have hlt : b - L < W - L := by omega
      simp only [hlt, decide_true, decide_eq_true_eq] at this
      exact this.symm
  · have hku : k ≤ u := by omega
    have hval : ((u : ℤ) - k) % (P : ℤ) = ((u - k : ℕ) : ℤ) := by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    rw [hval, Int.toNat_natCast, if_neg huk, if_neg huk]
    split_ifs with hbL
    · rfl
    · rw [Nat.div_eq_of_lt (lt_of_lt_of_le (by omega : u - k < 2 ^ L)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))]
end
end CE
end UC
end CommutativeRankNC.Approximation
end


