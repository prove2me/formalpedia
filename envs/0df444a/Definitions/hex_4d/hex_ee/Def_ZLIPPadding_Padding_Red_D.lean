-- Prove2me | Definitions.hex_4d.hex_ee.Def_ZLIPPadding_Padding_Red_D
-- name    : ZLIPPadding_Padding_Red_D
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:29:19.932157+00:00
-- url     : https://prove2.me/theorems/4deef2c2-f794-5ae6-8bb7-9247942700b6
-- title:
--   Dimension padding (Thm 7.1): laws of the controller event loops
-- statement:
--   For the three controllers of Theorem 7.1 it proves, for every valid Gram matrix $G$, correct oracle $A$ and dyadic request $(b,u)$, that the abstract event loop started on $\mathrm{enc}(G,b,u)$ terminates within a polynomial number of events with polynomially bounded sizes, that its decoded output law equals respectively the exact vector law (first success among `vectorTrials` padding trials), the basis law (finishing the collected axes of `basisRounds` rounds) and the sampler law, and that all oracle requests are valid Gram matrices of dimension $N$ with polynomially bounded query cost (at most `vectorTrials` requests for the vector reduction). It also contains the encoding and list-arithmetic lemmas linking the bit-level controllers to matrices and vectors.
--
--   **Formalization Note** Supporting library module (definitions together with their proofs), one of five units whose union proves Theorem 7.1 (`ZLIPPadding.Padding.dimension_padding_reduction`) in the platform's bit-machine model.
-- source:
--   S. Jiang, On ZLIP: Combinatorial Structures and Reduction to sqrt(n)-ZSVP, Section 7 (dimension padding), Theorem 7.1 and its proof (Sections 7.1-7.6); this unit is part of the machine-checked proof of the platform theorem ZLIPPadding.Padding.dimension_padding_reduction.

import Definitions.hex_f4.hex_8e.Def_ZLIPPadding_Padding_Red_C
section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL
open ZLIPPadding.Padding
noncomputable section
open Classical
namespace LIB
theorem foldr_bits (n : ℕ) : (n.bits).foldr (fun x a => 2 * a + if x then 1 else 0) 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    simp only [List.foldr_cons, ih]
    cases b <;> simp [Nat.bit_val]
theorem drop_rep (L : ℕ) (X : Bits) : List.drop (L + 1) (List.replicate L true ++ false :: X) = X := by
  induction L with
  | zero => simp
  | succ L ih => simpa [List.replicate_succ] using ih
theorem takeWhile_enc (L : ℕ) (r : Bits) :
    (List.replicate L true ++ false :: r).takeWhile id = List.replicate L true := by
  induction L with
  | zero => simp
  | succ L ih => simp [List.replicate_succ, ih]
end LIB
theorem readNat_encNat_append (k : ℕ) (r : Bits) : readNat (encNat k ++ r) = some (k, r) := by
  unfold readNat
  have e : encNat k ++ r = List.replicate k.bits.length true ++ false :: (k.bits ++ r) := by
    simp [encNat]
  rw [e, LIB.takeWhile_enc]
  simp only [List.length_replicate, List.length_append, List.length_cons]
  have h1 : (List.drop (k.bits.length + 1) (List.replicate k.bits.length true ++ false :: (k.bits ++ r))) = k.bits ++ r :=
    LIB.drop_rep _ _
  have h2 : List.take (2 * k.bits.length + 1) (List.replicate k.bits.length true ++ false :: (k.bits ++ r))
      = encNat k := by
    simp only [encNat]
    rw [show 2 * k.bits.length + 1 = (List.replicate k.bits.length true ++ [false] ++ k.bits).length by
      simp; omega]
    rw [show List.replicate k.bits.length true ++ false :: (k.bits ++ r) =
      (List.replicate k.bits.length true ++ [false] ++ k.bits) ++ r by simp]
    rw [List.take_left]
  have h3 : List.drop (2 * k.bits.length + 1) (List.replicate k.bits.length true ++ false :: (k.bits ++ r)) = r := by
    rw [show 2 * k.bits.length + 1 = (List.replicate k.bits.length true ++ [false] ++ k.bits).length by
      simp; omega]
    rw [show List.replicate k.bits.length true ++ false :: (k.bits ++ r) =
      (List.replicate k.bits.length true ++ [false] ++ k.bits) ++ r by simp]
    rw [List.drop_left]
  rw [h1, List.take_left' rfl, LIB.foldr_bits, h2, h3]
  simp
  omega
namespace LIB
theorem readInt_encInt_append (z : ℤ) (r : Bits) : readInt (encInt z ++ r) = some (z, r) := by
  simp only [encInt, List.cons_append, readInt]
  rw [readNat_encNat_append]
  simp only [bind, Option.bind]
  by_cases hz : z < 0
  · have : z.natAbs ≠ 0 := by omega
    simp [hz, this, abs_of_neg hz]
  · simp [hz]; omega
theorem length_encNat_pos (k : ℕ) : 1 ≤ (encNat k).length := by simp [encNat]; omega
theorem length_encInt (z : ℤ) : 2 ≤ (encInt z).length := by
  have := length_encNat_pos z.natAbs
  simp [encInt]; omega
theorem readIntsAux_encInts (zs : List ℤ) : ∀ k, (encInts zs).length ≤ k →
    readIntsAux k (encInts zs) = some zs := by
  induction zs with
  | nil => intro k _; cases k <;> simp [readIntsAux, encInts]
  | cons z zs ih =>
    intro k hk
    have e : encInts (z :: zs) = encInt z ++ encInts zs := by simp [encInts]
    have hl := length_encInt z
    rw [e] at hk ⊢
    simp only [List.length_append] at hk
    cases k with
    | zero => omega
    | succ k =>
    have hk' : (encInts zs).length ≤ k := by
      omega
    have hne : encInt z ++ encInts zs ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_append, List.length_nil] at this; omega
    simp only [readIntsAux, hne, if_false]
    rw [readInt_encInt_append]
    simp only [bind, Option.bind]
    rw [ih k hk']
    rfl
end LIB
theorem readInts_encInts (zs : List ℤ) : readInts (encInts zs) = some zs :=
  LIB.readIntsAux_encInts zs _ le_rfl
namespace LIB
theorem pos_of_fin_sq {N : ℕ} (k : Fin (N * N)) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; exact absurd k.2 (by simp)
  · exact h
def qf {N : ℕ} (k : Fin (N * N)) : Fin N := ⟨k / N, Nat.div_lt_of_lt_mul k.2⟩
def rf {N : ℕ} (k : Fin (N * N)) : Fin N := ⟨k % N, Nat.mod_lt _ (pos_of_fin_sq k)⟩
theorem matEntries_eq {N : ℕ} (H : ZMat N) :
    matEntries H = List.ofFn (fun k : Fin (N * N) => H (qf k) (rf k)) := by
  rw [List.ofFn_mul]
  unfold matEntries
  congr 1; congr 1; funext i; congr 1; funext j
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  congr 1
  · apply Fin.ext; simp only [qf]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt j.2]; simp
  · apply Fin.ext; simp only [rf]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
theorem length_matEntries {N : ℕ} (H : ZMat N) : (matEntries H).length = N * N := by
  simp [matEntries_eq]
theorem matEntries_getElem? {N : ℕ} (H : ZMat N) (i j : Fin N) :
    (matEntries H)[N * i.val + j.val]? = some (H i j) := by
  have hlt : N * i.val + j.val < N * N := by
    have := i.2; have := j.2; nlinarith
  rw [matEntries_eq, List.getElem?_ofFn]
  simp only [Option.dite_none_right_eq_some]
  refine ⟨hlt, ?_⟩
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  have h1 : qf (⟨N * i.val + j.val, hlt⟩ : Fin (N * N)) = i := by
    apply Fin.ext; simp only [qf]
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt j.2]; simp
  have h2 : rf (⟨N * i.val + j.val, hlt⟩ : Fin (N * N)) = j := by
    apply Fin.ext; simp only [rf]
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  rw [h1, h2]
theorem matEntries_getD {N : ℕ} (H : ZMat N) (i j : Fin N) :
    (matEntries H).getD (N * i.val + j.val) 0 = H i j := by
  rw [List.getD_eq_getElem?_getD, matEntries_getElem?]; rfl
theorem matFromList_matEntries {N : ℕ} (H : ZMat N) : matFromList N (matEntries H) = H := by
  funext i j; simp only [matFromList]; rw [matEntries_getElem?]; rfl
theorem matEntries_matFromList {N : ℕ} (l : List ℤ) (hl : l.length = N * N) :
    matEntries (matFromList N l) = l := by
  rw [matEntries_eq]
  apply List.ext_getElem (by simp [hl])
  intro k h1 h2
  simp only [List.getElem_ofFn, matFromList, qf, rf]
  rw [Nat.div_add_mod]
  simp [List.getElem?_eq_getElem h2]
theorem vecEntries_vecFromList {N : ℕ} (l : List ℤ) (hl : l.length = N) :
    vecEntries (vecFromList N l) = l := by
  apply List.ext_getElem (by simp [vecEntries, hl])
  intro k h1 h2
  simp [vecEntries, vecFromList, List.getElem?_eq_getElem h2]
theorem vecFromList_vecEntries {N : ℕ} (a : ZVec N) : vecFromList N (vecEntries a) = a := by
  funext i; simp [vecFromList, vecEntries]
theorem length_vecEntries {N : ℕ} (a : ZVec N) : (vecEntries a).length = N := by simp [vecEntries]
end LIB
theorem parseReq_encRequest {n : ℕ} (G : ZMat n) (b u : ℕ) :
    parseReq (encRequest G b u) = some (n, b, u, matEntries G) := by
  unfold parseReq encRequest encMat
  simp only [List.append_assoc]
  rw [readNat_encNat_append]; simp only
  rw [readNat_encNat_append]; simp only
  rw [readNat_encNat_append]; simp only
  rw [readInts_encInts]; simp [LIB.length_matEntries]
theorem decRandomL_spec (N : ℕ) (w : Bits) :
    decRandom N w = (decRandomL N w).map fun p => (matFromList N p.1, matFromList N p.2) := by
  unfold decRandom decRandomL
  cases readInts w with
  | none => rfl
  | some z =>
    simp only [bind, Option.bind]
    split_ifs <;> rfl
theorem decRandomL_some {N : ℕ} {w : Bits} {Hl Ul : List ℤ} (h : decRandomL N w = some (Hl, Ul)) :
    matEntries (matFromList N Hl) = Hl ∧ matEntries (matFromList N Ul) = Ul := by
  unfold decRandomL at h
  cases hz : readInts w with
  | none => rw [hz] at h; cases h
  | some z =>
    rw [hz] at h
    simp only at h
    split_ifs at h with hl
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨LIB.matEntries_matFromList _ ?_, LIB.matEntries_matFromList _ ?_⟩
    · simp only [List.length_take, hl]; rw [Nat.mul_assoc]; omega
    · simp [List.length_drop, hl]; rw [Nat.mul_assoc, Nat.two_mul]; omega
theorem decVecL_spec (N : ℕ) (w : Bits) :
    decVec N w = (decVecL N w).map (vecFromList N) := by
  unfold decVec decVecL
  cases readInts w with
  | none => rfl
  | some z =>
    simp only [bind, Option.bind]
    split_ifs <;> rfl
theorem decVecL_some {N : ℕ} {w : Bits} {q : List ℤ} (h : decVecL N w = some q) :
    vecEntries (vecFromList N q) = q := by
  unfold decVecL at h
  cases hz : readInts w with
  | none => rw [hz] at h; cases h
  | some z =>
    rw [hz] at h
    simp only at h
    split_ifs at h with hl
    simp only [Option.some.injEq] at h
    subst h
    exact LIB.vecEntries_vecFromList _ hl
theorem decVecL_encVec {N : ℕ} (q : ZVec N) : decVecL N (encVec q) = some (vecEntries q) := by
  unfold decVecL encVec
  rw [readInts_encInts]
  simp [LIB.length_vecEntries]
theorem decGram_encGram {N : ℕ} (H : ZMat N) : decGram (encNat N ++ encInts (matEntries H)) = some ⟨N, H⟩ := by
  unfold decGram decMat
  rw [readNat_encNat_append]
  simp only [bind, Option.bind]
  rw [readInts_encInts]
  simp [LIB.length_matEntries, LIB.matFromList_matEntries]
namespace LIB
theorem range_map_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i) :=
  List.ext_getElem (by simp) (by intro k h1 h2; simp)
theorem grid_eq {α : Type} (N : ℕ) (g : ℕ → ℕ → α) :
    (List.range N).flatMap (fun i => (List.range N).map (g i)) =
      (List.ofFn fun i : Fin N => List.ofFn fun j : Fin N => g i j).flatten := by
  rw [List.flatMap_def, range_map_eq_ofFn]
  congr 1; congr 1; funext i; rw [range_map_eq_ofFn]
theorem sum_range_map (n : ℕ) (f : ℕ → ℤ) : ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]; simp
theorem vecEntries_getD {n : ℕ} (a : ZVec n) (i : Fin n) : (vecEntries a).getD i.val 0 = a i := by
  simp [vecEntries, List.getD_eq_getElem?_getD]
theorem vecEntries_getD_ge {n : ℕ} (a : ZVec n) (i : ℕ) (h : n ≤ i) : (vecEntries a).getD i 0 = 0 := by
  simp [vecEntries, List.getD_eq_getElem?_getD, dif_neg (show ¬ i < n by omega)]
end LIB
theorem reqL_padL {n : ℕ} (G : ZMat n) (N : ℕ) :
    reqL N (8 * N) (padL n N (matEntries G)) = encRequest (padGram G N) (8 * N) 0 := by
  unfold reqL encRequest encMat
  congr 2
  unfold padL matEntries
  rw [LIB.grid_eq]
  congr 1; congr 1; funext i; congr 1; funext j
  simp only [padGram]
  by_cases hi : i.val < n
  · by_cases hj : j.val < n
    · simp only [hi, hj, and_self, if_true, dif_pos]
      have := LIB.matEntries_getD G ⟨i, hi⟩ ⟨j, hj⟩
      simpa [matEntries] using this
    · have : i.val ≠ j.val := fun h => hj (h ▸ hi)
      simp [hi, hj, this]
  · simp only [hi, false_and, if_false, dif_neg, not_false_eq_true]
    by_cases hij : i = j
    · subst hij; simp
    · have : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, this]
theorem reqL_self {n : ℕ} (G : ZMat n) (m : ℕ) : reqL n m (matEntries G) = encRequest G m 0 := rfl
theorem mulVecL_spec {N : ℕ} (U : ZMat N) (q : ZVec N) :
    mulVecL N (matEntries U) (vecEntries q) = vecEntries (U.mulVec q) := by
  unfold mulVecL
  rw [LIB.range_map_eq_ofFn]
  unfold vecEntries
  congr 1; funext i
  rw [LIB.sum_range_map]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [LIB.matEntries_getD U i j]
  have := LIB.vecEntries_getD q j
  simp only [vecEntries] at this
  rw [this]
theorem projectL_spec {n N : ℕ} (c : ZVec N) : projectL n (vecEntries c) = vecEntries (project (n := n) c) := by
  unfold projectL
  rw [LIB.range_map_eq_ofFn]
  unfold vecEntries
  congr 1; funext i
  simp only [project]
  split_ifs with h
  · have := LIB.vecEntries_getD c ⟨i, h⟩
    simpa [vecEntries] using this
  · have := LIB.vecEntries_getD_ge c i (by omega)
    simpa [vecEntries] using this
theorem innerL_spec {n : ℕ} (G : ZMat n) (a c : ZVec n) :
    innerL n (matEntries G) (vecEntries a) (vecEntries c) = innerProduct G a c := by
  unfold innerL innerProduct
  rw [LIB.sum_range_map]
  apply Finset.sum_congr rfl
  intro i _
  rw [LIB.vecEntries_getD a i, LIB.sum_range_map]
  simp only [Matrix.mulVec, dotProduct]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [LIB.matEntries_getD G i j, LIB.vecEntries_getD c j]
theorem screenL_spec {n : ℕ} (G : ZMat n) (a : ZVec n) :
    screenL n (matEntries G) (vecEntries a) = (screen G a).map vecEntries := by
  unfold screenL screen
  have h0 : ((vecEntries a).all (· = 0)) = true ↔ a = 0 := by
    simp [vecEntries, List.all_eq_true, funext_iff]
  have hg : ((vecEntries a).map Int.natAbs).foldl Nat.gcd 0 = coordGcd a := by
    simp [vecEntries, coordGcd, List.map_ofFn]; rfl
  have hp : (vecEntries a).map (fun x => x / ((coordGcd a : ℕ) : ℤ)) = vecEntries (primitive a) := by
    simp [vecEntries, primitive, List.map_ofFn]; rfl
  by_cases ha : a = 0
  · have : ((vecEntries a).all (· = 0)) = true := h0.2 ha
    rw [if_pos this, if_pos ha]; rfl
  · have : ((vecEntries a).all (· = 0)) = false := by
      cases h : ((vecEntries a).all (· = 0)) with
      | true => exact absurd (h0.1 h) ha
      | false => rfl
    simp only [this, Bool.false_eq_true, if_false, ha]
    simp only [hg, hp]
    rw [qnormL, innerL_spec]
    simp only [qnorm, innerProduct]
    by_cases hq : (∑ i, primitive a i * G.mulVec (primitive a) i) = 1 <;> simp [hq]
theorem basisUnitL_spec {n : ℕ} (A : ZMat n) (j : ℕ) :
    basisUnitL n (matEntries A) j = vecEntries (basisUnit A j) := by
  unfold basisUnitL
  rw [LIB.range_map_eq_ofFn]
  unfold vecEntries
  congr 1; funext i
  simp only [basisUnit]
  by_cases h2 : j / 2 < n
  · have := LIB.matEntries_getD A i ⟨j / 2, h2⟩
    simp only [List.getD_eq_getElem?_getD] at this
    simp [h2, this]
  · simp [h2]
theorem fR_spec (R : RandomizerCode) {N : ℕ} (K : ZMat N) (m : ℕ) :
    fR R (encRequest K m 0) = randomFuel R K m := by
  unfold fR encRequest randomFuel encGram
  simp only [List.append_assoc]
  rw [readNat_encNat_append]; simp only
  rw [readNat_encNat_append]; simp only
  congr 1
  simp [encNat]
  omega
theorem fD_spec (D : DimensionCode) (n : ℕ) : fD D (encNat n) = D.clock.eval (n + 1) := by
  unfold fD
  have := readNat_encNat_append n []
  simp only [List.append_nil] at this
  rw [this]
namespace LIB
theorem trial_iff (n N num den t : ℕ) (hden : 0 < den) (hN : 0 < N) :
    (((8 * N : ℤ) - 5 * n) ^ t * den ≤ (num : ℤ) * (8 * N : ℤ) ^ t) ↔
      ((1 - (5 * n : ℚ) / (8 * N)) ^ t ≤ (num : ℚ) / den) := by
  have h8 : (0 : ℚ) < 8 * N := by positivity
  rw [show (1 - (5 * n : ℚ) / (8 * N)) = ((8 * N : ℚ) - 5 * n) / (8 * N) by field_simp]
  rw [div_pow, div_le_div_iff₀ (by positivity) (by exact_mod_cast hden)]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h
end LIB
theorem trialsV_spec {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) (b u : ℕ) :
    trialsV n N b u = vectorTrials n N b u := by
  unfold trialsV vectorTrials rationalTrials trialsZ errorBudget
  congr 2
  funext t
  apply decide_eq_decide.2
  rw [LIB.trial_iff n N u (2 ^ (b + 1)) t (by positivity) (by omega)]
  have : ((u : ℚ) / 2 ^ b) / 2 = (u : ℚ) / ((2 ^ (b + 1) : ℕ) : ℚ) := by
    push_cast; rw [pow_succ]; field_simp
  rw [this]
theorem trialsB_spec {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) (b u : ℕ) :
    trialsB n N b u = basisTrials n N b u := by
  unfold trialsB basisTrials rationalTrials trialsZ errorBudget
  have hR : 0 < basisRounds n b u := by unfold basisRounds; positivity
  congr 2
  funext t
  apply decide_eq_decide.2
  rw [LIB.trial_iff n N u (2 ^ (b + 1) * (64 * n * basisRounds n b u)) t (by positivity) (by omega)]
  have : ((u : ℚ) / 2 ^ b) / (64 * n * basisRounds n b u : ℕ) / 2 =
      (u : ℚ) / ((2 ^ (b + 1) * (64 * n * basisRounds n b u) : ℕ) : ℚ) := by
    push_cast; rw [pow_succ]; field_simp
  rw [← this]
  push_cast
  rfl
namespace LIB
theorem lv_initial (P : Program) (p : Bits) : lv P (initial p) = startView p := by
  simp [lv, initial, startView]
theorem execute_map_lv (P : Program) (A : Oracle) (t : ℕ) (p : Bits) :
    (execute P A t p).map (lv P) = kexec (lstep P A) ∅ t (startView p) := by
  unfold execute
  rw [executeFrom_eq_execS, ← lv_initial P p]
  have h := execS_map_lv (P := P) (A := A) ∅ t (initial p) (statInv_initial P p)
  have hs : StopOf P (∅ : Set LV) = ∅ := by simp [StopOf]
  rw [hs] at h
  exact h
end LIB
theorem lawOf_finiteLaw (R : RandomizerCode) {N : ℕ} (K : ZMat N) (m : ℕ) :
    (lawOf R.code (randomFuel R K m) (encRequest K m 0)).map (fun o => o.bind (decRandom N)) =
      finiteLaw R K m := by
  unfold lawOf finiteLaw decodedRun
  rw [← LIB.execute_map_lv, PMF.map_comp, PMF.map_comp]
  congr 1
  funext c
  simp only [Function.comp, lv]
  by_cases h : c.running = true <;> simp [h]
namespace LIB
def OutInv (c : Configuration) : Prop := c.cells ≤ c.peakCells ∧ c.output.length ≤ c.peakCells
theorem outInv_store {c : Configuration} (h : OutInv c) (r : ℕ) (w : Bits) : OutInv (store c r w) := by
  unfold OutInv at *; simp only [store]; constructor <;> omega
theorem outInv_step {P : Program} {A : Oracle} {c0 : ℕ} {c : Configuration}
    (hs : StatInv P c0 c) (h : OutInv c) : ∀ c' ∈ (step P A c).support, OutInv c' := by
  intro c' hc'
  unfold step at hc'
  by_cases hr : c.running = false
  · simp [hr] at hc'; subst hc'; exact h
  · have hr' : c.running = true := by simpa using hr
    simp only [hr', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc'
    rcases hP : (P[c.pc]? : Option Instruction) with _ | ⟨ins⟩
    · rw [hP] at hc'; simp at hc'; subst hc'
      unfold OutInv at *; simp; exact h.1
    · rw [hP] at hc'
      cases ins with
      | halt r =>
        simp at hc'; subst hc'
        have := hs.cellsum {r}; simp only [Finset.sum_singleton] at this
        unfold OutInv at *; simp only; constructor <;> omega
      | push r b j =>
        simp at hc'; subst hc'
        exact outInv_store (c := { c with ticks := c.ticks + 1, bitCost := c.bitCost + P.length + 1 }) h _ _
      | pop r e z o =>
        simp only at hc'
        rcases ht : c.tapes r with _ | ⟨b, w⟩
        · rw [ht] at hc'; simp at hc'; subst hc'; exact h
        · rw [ht] at hc'; simp at hc'; subst hc'
          exact outInv_store (c := { c with ticks := c.ticks + 1, bitCost := c.bitCost + P.length + 1 }) h _ _
      | coin r j =>
        simp only [PMF.mem_support_map_iff] at hc'
        obtain ⟨b, -, rfl⟩ := hc'
        exact outInv_store (c := { c with ticks := c.ticks + 1, bitCost := c.bitCost + P.length + 1 }) h _ _
      | query src dst j =>
        simp only at hc'
        rcases hd : decGram (c.tapes src) with _ | ⟨H⟩
        · rw [hd] at hc'; simp at hc'; subst hc'
          have := outInv_store (c := { c with ticks := c.ticks + 1, bitCost := c.bitCost + P.length + 1 }) h dst []
          exact this
        · rw [hd] at hc'
          simp only [PMF.mem_support_map_iff] at hc'
          obtain ⟨q, -, rfl⟩ := hc'
          have := outInv_store (c := { c with ticks := c.ticks + 1, bitCost := c.bitCost + P.length + 1 }) h dst (encVec q)
          exact this
theorem outInv_executeFrom {P : Program} {A : Oracle} {c0 : ℕ} (t : ℕ) (c : Configuration)
    (hs : StatInv P c0 c) (h : OutInv c) : ∀ c' ∈ (executeFrom P A t c).support, OutInv c' := by
  induction t generalizing c with
  | zero => intro c' hc'; simp [executeFrom] at hc'; subst hc'; exact h
  | succ t ih =>
    intro c' hc'
    simp only [executeFrom, PMF.mem_support_bind_iff] at hc'
    obtain ⟨c1, hc1, hc'⟩ := hc'
    exact ih c1 (statInv_step hs c1 hc1) (outInv_step hs h c1 hc1) c' hc'
theorem outInv_execute (P : Program) (A : Oracle) (t : ℕ) (p : Bits) :
    ∀ c ∈ (execute P A t p).support, OutInv c :=
  outInv_executeFrom t _ (statInv_initial P p) (by simp [OutInv, initial])
theorem mem_lawOf {Q : Program} {F : ℕ} {p : Bits} {o : Option Bits}
    (h : o ∈ (lawOf Q F p).support) :
    ∃ c ∈ (execute Q noOracle F p).support, o = if c.running then none else some c.output := by
  unfold lawOf at h
  rw [← execute_map_lv, PMF.map_comp, PMF.mem_support_map_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, hc, by simp only [Function.comp, lv]; rfl⟩
end LIB
theorem lawOf_R_halts (R : RandomizerCode) (hR : FiniteImplementation R) {N : ℕ} (K : ZMat N)
    (hK : ValidGram K) (m : ℕ) (hm : 0 < m) :
    ∀ o ∈ (lawOf R.code (randomFuel R K m) (encRequest K m 0)).support,
      ∃ w, o = some w ∧ w.length ≤ randomFuel R K m := by
  intro o ho
  obtain ⟨c, hc, rfl⟩ := LIB.mem_lawOf ho
  have hTB := (hR.2 N K hK m hm).1 c ((PMF.mem_support_iff _ _).1 hc)
  have hO := LIB.outInv_execute _ _ _ _ c hc
  refine ⟨c.output, by simp [hTB.1], ?_⟩
  have := hTB.2; have := hO.2; omega
theorem lawOf_D (Γ : ℕ → ℝ) (D : DimensionCode) (hD : DimensionImplementation Γ D) (n : ℕ)
    (hn : 0 < n) :
    lawOf D.code (D.clock.eval (n + 1)) (encNat n) = PMF.pure (some (encNat (D.dimension n))) := by
  have key : ∀ o ∈ (lawOf D.code (D.clock.eval (n + 1)) (encNat n)).support,
      o = some (encNat (D.dimension n)) := by
    intro o ho
    obtain ⟨c, hc, rfl⟩ := LIB.mem_lawOf ho
    have h := (hD.2.2.2 n hn).2.2.2 c ((PMF.mem_support_iff _ _).1 hc)
    simp [h.1.1, h.2]
  apply PMF.ext
  intro x
  by_cases hx : x = some (encNat (D.dimension n))
  · subst hx
    rw [PMF.pure_apply, if_pos rfl]
    have := PMF.tsum_coe (lawOf D.code (D.clock.eval (n + 1)) (encNat n))
    rw [tsum_eq_single (some (encNat (D.dimension n)))] at this
    · exact this
    · intro b hb
      by_contra h'
      exact hb (key b ((PMF.mem_support_iff _ _).2 h'))
  · rw [PMF.pure_apply, if_neg hx]
    by_contra h'
    exact hx (key x ((PMF.mem_support_iff _ _).2 h'))
namespace LIB
theorem collectL_spec {n : ℕ} (G : ZMat n) (xs : List (Option (ZVec n))) :
    collectL n (matEntries G) (xs.map (Option.map vecEntries)) = (collectAxes G xs).map vecEntries := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => simpa [collectL, collectAxes] using ih
    | some a =>
      simp only [List.map_cons, Option.map_some, collectL, collectAxes, ih]
      have hq : qnormL n (matEntries G) (vecEntries a) = qnorm G a := by
        rw [qnormL, innerL_spec]; rfl
      have hc : (∀ c ∈ (collectAxes G xs).map vecEntries, innerL n (matEntries G) (vecEntries a) c = 0) ↔
          ∀ c ∈ collectAxes G xs, innerProduct G a c = 0 := by
        simp [innerL_spec]
      by_cases h : qnorm G a = 1 ∧ ∀ c ∈ collectAxes G xs, innerProduct G a c = 0
      · rw [if_pos (by rw [hq, hc]; exact h), if_pos h]; rfl
      · rw [if_neg (by rw [hq, hc]; exact h), if_neg h]
theorem collect_props {n : ℕ} (G : ZMat n) (xs : List (Option (ZVec n))) :
    (∀ a ∈ collectAxes G xs, qnorm G a = 1) ∧
      (collectAxes G xs).Pairwise (fun a c => innerProduct G a c = 0) := by
  induction xs with
  | nil => simp [collectAxes]
  | cons x xs ih =>
    cases x with
    | none => simpa [collectAxes] using ih
    | some a =>
      simp only [collectAxes]
      split_ifs with h
      · refine ⟨?_, List.Pairwise.cons h.2 ih.2⟩
        intro c hc; rcases List.mem_cons.1 hc with rfl | hc
        · exact h.1
        · exact ih.1 c hc
      · exact ih
theorem inner_symm {n : ℕ} (G : ZMat n) (hG : G.transpose = G) (a c : ZVec n) :
    innerProduct G a c = innerProduct G c a := by
  unfold innerProduct
  have h1 : (∑ i, a i * G.mulVec c i) = a ⬝ᵥ G.mulVec c := rfl
  have h2 : (∑ i, c i * G.mulVec a i) = c ⬝ᵥ G.mulVec a := rfl
  rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG, dotProduct_comm]
theorem gram_entry {n : ℕ} (G A : ZMat n) (i j : Fin n) :
    (A.transpose * G * A) i j = innerProduct G (fun k => A k i) (fun k => A k j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, innerProduct, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring
end LIB
theorem finishL_spec {n : ℕ} (G : ZMat n) (hG : ValidGram G) (xs : List (Option (ZVec n))) :
    finishL n (matEntries G) (xs.map (Option.map vecEntries)) = (finishBasis G xs).map matEntries := by
  have hsym : G.transpose = G := by
    obtain ⟨_, M, _, rfl⟩ := hG
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  unfold finishL finishBasis
  simp only [LIB.collectL_spec, List.length_map]
  set vs := collectAxes G xs with hvs
  by_cases hl : vs.length = n
  · set A : ZMat n := fun i j => ((vs[j.val]?).getD 0) i with hA
    have hgram : A.transpose * G * A = 1 := by
      obtain ⟨hq, hp⟩ := LIB.collect_props G xs
      rw [← hvs] at hq hp
      ext i j
      rw [LIB.gram_entry]
      have hcol : ∀ k : Fin n, (fun l => A l k) = vs[k.val]'(by rw [hl]; exact k.2) := by
        intro k; funext l; simp [hA, List.getElem?_eq_getElem (show k.val < vs.length by rw [hl]; exact k.2)]
      rw [hcol i, hcol j]
      by_cases hij : i = j
      · subst hij; rw [Matrix.one_apply_eq]; exact hq _ (List.getElem_mem _)
      · rw [Matrix.one_apply_ne hij]
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact List.pairwise_iff_getElem.1 hp _ _ _ _ h
        · rw [LIB.inner_symm G hsym]; exact List.pairwise_iff_getElem.1 hp _ _ _ _ h
    have hdet : A.det.natAbs = 1 := by
      have := congrArg Matrix.det hgram
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
      have hu : IsUnit A.det := IsUnit.of_mul_eq_one (G.det * A.det) (by rw [← this]; ring)
      exact Int.isUnit_iff_natAbs_eq.1 hu
    rw [if_pos hl, if_pos ⟨hl, hdet, hgram⟩]
    simp only [Option.map_some, Option.some.injEq]
    unfold matEntries
    rw [LIB.grid_eq]
    congr 1; congr 1; funext i; congr 1; funext j
    have hj : j.val < vs.length := by rw [hl]; exact j.2
    simp only [hA, List.getElem?_eq_getElem hj, Option.getD_some, List.getD_map]
    have e : (List.map vecEntries vs).getD j.val [] = vecEntries vs[j.val] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
    rw [e]
    have := LIB.vecEntries_getD vs[j.val] i
    rw [List.getD_eq_getElem?_getD] at this
    exact this
  · rw [if_neg hl, if_neg (fun h => hl h.1)]; rfl
namespace LIB
theorem length_encInt_eq (z : ℤ) : (encInt z).length = 2 * z.natAbs.size + 2 := by
  simp [encInt, encNat, Nat.size_eq_bits_len]; omega
theorem length_encInts (l : List ℤ) : (encInts l).length = (l.map fun z => (encInt z).length).sum := by
  induction l with
  | nil => rfl
  | cons z l ih => simp [encInts, List.flatMap_cons] at ih ⊢
theorem encInt_le_encInts {l : List ℤ} {z : ℤ} (h : z ∈ l) : (encInt z).length ≤ (encInts l).length := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [length_encInts, List.map_cons, List.sum_cons, ← length_encInts]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega
theorem entry_lt {N : ℕ} (H : ZMat N) (i j : Fin N) : (H i j).natAbs < 2 ^ (encMat H).length := by
  have hm : H i j ∈ matEntries H := List.mem_of_getElem? (matEntries_getElem? H i j)
  have h1 := encInt_le_encInts hm
  rw [length_encInt_eq] at h1
  have h2 := Nat.lt_size_self (H i j).natAbs
  have h3 : 2 ^ (H i j).natAbs.size ≤ 2 ^ (encMat H).length :=
    Nat.pow_le_pow_right (by norm_num) (by unfold encMat; omega)
  omega
theorem qnorm_factor {N : ℕ} (M : ZMat N) (q : ZVec N) :
    qnorm (M.transpose * M) q = ∑ k, (M.mulVec q k) ^ 2 := by
  have : qnorm (M.transpose * M) q = q ⬝ᵥ ((M.transpose * M).mulVec q) := rfl
  rw [this, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [dotProduct, sq]
theorem adj_eq {N : ℕ} (M W : ZMat N) (hMW : M * W = 1) (hWM : W * M = 1) :
    (M.transpose * M).adjugate = W * W.transpose := by
  have hdM : IsUnit M.det := IsUnit.of_mul_eq_one W.det (by rw [← Matrix.det_mul, hMW, Matrix.det_one])
  have hdet : (M.transpose * M).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    rcases Int.isUnit_iff.1 hdM with h | h <;> rw [h] <;> norm_num
  have hinv : (M.transpose * M) * (W * W.transpose) = 1 := by
    calc (M.transpose * M) * (W * W.transpose) = M.transpose * ((M * W) * W.transpose) := by
          simp only [Matrix.mul_assoc]
      _ = (W * M).transpose := by rw [hMW, Matrix.one_mul, Matrix.transpose_mul]
      _ = 1 := by rw [hWM, Matrix.transpose_one]
  calc (M.transpose * M).adjugate = (M.transpose * M).adjugate * ((M.transpose * M) * (W * W.transpose)) := by
        rw [hinv, Matrix.mul_one]
    _ = ((M.transpose * M).adjugate * (M.transpose * M)) * (W * W.transpose) := by simp only [Matrix.mul_assoc]
    _ = W * W.transpose := by rw [Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul]
theorem adj_le {N : ℕ} (H : ZMat N) (i j : Fin N) :
    |H.adjugate i j| ≤ (N.factorial : ℤ) * (2 ^ (encMat H).length) ^ N := by
  rw [Matrix.adjugate_apply]
  have hx : ∀ k l, (AbsoluteValue.abs : AbsoluteValue ℤ ℤ) ((H.updateRow j (Pi.single i 1)) k l) ≤
      2 ^ (encMat H).length := by
    intro k l
    simp only [AbsoluteValue.abs_apply, Matrix.updateRow_apply]
    split_ifs
    · simp only [Pi.single_apply]
      split_ifs <;> simp <;> first | positivity | exact one_le_pow₀ (by norm_num)
    · have h1 := entry_lt H k l
      have h2 : ((H k l).natAbs : ℤ) < (2 : ℤ) ^ (encMat H).length := by exact_mod_cast h1
      rw [Int.abs_eq_natAbs]; exact h2.le
  have := Matrix.det_le hx
  simpa [AbsoluteValue.abs_apply, nsmul_eq_mul] using this
theorem coord_sq_le {N : ℕ} (H : ZMat N) (q : ZVec N) (hH : ValidGram H) (i : Fin N) :
    (q i) ^ 2 ≤ (N.factorial : ℤ) * (2 ^ (encMat H).length) ^ N * qnorm H q := by
  obtain ⟨_, M, ⟨W, hMW, hWM⟩, rfl⟩ := hH
  have hq : q = W.mulVec (M.mulVec q) := by rw [Matrix.mulVec_mulVec, hWM, Matrix.one_mulVec]
  have hqi : q i = ∑ k, W i k * M.mulVec q k := by
    conv_lhs => rw [hq]
    rfl
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => W i k) (fun k => M.mulVec q k)
  rw [← hqi] at cs
  have hW : ∑ k, W i k ^ 2 = (M.transpose * M).adjugate i i := by
    rw [adj_eq M W hMW hWM, Matrix.mul_apply]; simp [sq]
  rw [hW, ← qnorm_factor] at cs
  have hadj := adj_le (M.transpose * M) i i
  have hqn : 0 ≤ qnorm (M.transpose * M) q := by rw [qnorm_factor]; positivity
  calc q i ^ 2 ≤ (M.transpose * M).adjugate i i * qnorm (M.transpose * M) q := cs
    _ ≤ |(M.transpose * M).adjugate i i| * qnorm (M.transpose * M) q :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hqn
    _ ≤ _ := mul_le_mul_of_nonneg_right hadj hqn
theorem natAbs_le_sq (z : ℤ) : (z.natAbs : ℤ) ≤ z ^ 2 := by
  have h : z ^ 2 = (z.natAbs : ℤ) * (z.natAbs : ℤ) := by rw [sq, ← Int.natAbs_mul_self]; push_cast; ring
  rw [h]
  rcases Nat.eq_zero_or_pos z.natAbs with h0 | h0
  · rw [h0]; simp
  · have : (1 : ℤ) ≤ z.natAbs := by exact_mod_cast h0
    nlinarith
end LIB
theorem answer_size : ∃ P : Polynomial ℕ, ∀ (N : ℕ) (H : ZMat N) (q : ZVec N), ValidGram H →
    (qnorm H q : ℝ) ≤ N → (encVec q).length ≤ P.eval (N + (encMat H).length) := by
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 3, ?_⟩
  intro N H q hH hq
  set L := (encMat H).length
  have hqZ : qnorm H q ≤ N := by exact_mod_cast hq
  set E := N * N + L * N + N + 1
  have hcoord : ∀ i, (encInt (q i)).length ≤ 2 * E + 2 := by
    intro i
    rw [LIB.length_encInt_eq]
    have h1 := LIB.coord_sq_le H q hH i
    have h2 := LIB.natAbs_le_sq (q i)
    have hf : (N.factorial : ℤ) ≤ 2 ^ (N * N) := by
      have := Nat.factorial_le_pow N
      have h3 : N ^ N ≤ 2 ^ (N * N) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le N
      exact_mod_cast this.trans h3
    have hN : (N : ℤ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self).le
    have hb : ((q i).natAbs : ℤ) ≤ 2 ^ (N * N) * 2 ^ (L * N) * 2 ^ N := by
      have e : ((2 : ℤ) ^ L) ^ N = 2 ^ (L * N) := by rw [← pow_mul]
      have p1 : (0 : ℤ) ≤ 2 ^ (L * N) := by positivity
      have p2 : (0 : ℤ) ≤ (N.factorial : ℤ) := by positivity
      calc ((q i).natAbs : ℤ) ≤ q i ^ 2 := h2
        _ ≤ (N.factorial : ℤ) * (2 ^ L) ^ N * qnorm H q := h1
        _ ≤ (N.factorial : ℤ) * (2 ^ L) ^ N * N := by
            apply mul_le_mul_of_nonneg_left hqZ; rw [e]; positivity
        _ ≤ 2 ^ (N * N) * 2 ^ (L * N) * 2 ^ N := by
            rw [e]
            apply mul_le_mul (mul_le_mul_of_nonneg_right hf p1) hN (by positivity) (by positivity)
    have hb' : (q i).natAbs < 2 ^ E := by
      have : (q i).natAbs ≤ 2 ^ (N * N + L * N + N) := by
        rw [pow_add, pow_add]; exact_mod_cast hb
      have h4 : 2 ^ (N * N + L * N + N) < 2 ^ E := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    have := Nat.size_le.2 hb'
    omega
  have hlen : (encVec q).length ≤ N * (2 * E + 2) := by
    unfold encVec vecEntries
    rw [LIB.length_encInts, List.map_ofFn]
    rw [List.sum_ofFn]
    calc ∑ i : Fin N, (Function.comp (fun z => (encInt z).length) q) i ≤ ∑ _i : Fin N, (2 * E + 2) :=
          Finset.sum_le_sum (fun i _ => hcoord i)
      _ = N * (2 * E + 2) := by simp
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  have : N * (2 * E + 2) ≤ 16 * (N + L + 1) ^ 3 := by
    simp only [E]
    set x := N + L + 1 with hx
    have hN : N ≤ x := by omega
    have hL : L ≤ x := by omega
    have h1 : 1 ≤ x := by omega
    have a1 : N * N ≤ x * x := Nat.mul_le_mul hN hN
    have a2 : N * N * N ≤ x * x * x := Nat.mul_le_mul a1 hN
    have a3 : L * N * N ≤ x * x * x := Nat.mul_le_mul (Nat.mul_le_mul hL hN) hN
    have a4 : x * x ≤ x * x * x := Nat.le_mul_of_pos_right _ h1
    have a5 : x ≤ x * x := Nat.le_mul_of_pos_right _ h1
    have e : N * (2 * (N * N + L * N + N + 1) + 2) = 2 * (N * N * N) + 2 * (L * N * N) + 2 * (N * N) + 4 * N := by ring
    rw [e, show x ^ 3 = x * x * x by ring]
    omega
  omega
end
end ZLIPPadding.Padding.ZL
end
section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ZLIPPadding.Padding.ZL
open ZLIPPadding.Padding
noncomputable section
open Classical
def outDec {α : Type} (dec : Bits → Option α) : Option (Bits × Req × ℕ) → Option α
  | some (out, _, _) => dec out
  | none => none
end
end ZLIPPadding.Padding.ZL
end
section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL
open ZLIPPadding.Padding
noncomputable section
open Classical
namespace LV
theorem frame_eq (w : Bits) : frame w = Turing.MultiTapeTM.frame w := rfl
theorem unframe_frame_app (w p : Bits) : unframe (frame w ++ p) = some (w, p) := by
  induction w with
  | nil => simp [frame, unframe]
  | cons b w ih =>
    have : frame (b :: w) ++ p = true :: b :: (frame w ++ p) := by simp [frame]
    rw [this, unframe, ih]; rfl
theorem decBlobs_encBlobs (l : List Bits) : decBlobs (encBlobs l) = l := by
  have h := Turing.MultiTapeTM.frames_encList Turing.MultiTapeTM.encBits l
  have e : Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits l = encBlobs l := rfl
  rw [e] at h
  rw [decBlobs, h]; exact List.map_id l
theorem ctrlV_frame (st : List Bits) (res : Bits) :
    ctrlV (frame (encBlobs st) ++ res) = stepV st res := by
  simp only [ctrlV, mkCtrl, frame_eq, Turing.MultiTapeTM.unframe_frame_append,
    Turing.MultiTapeTM.dropFrame_frame_append, decBlobs_encBlobs]
theorem parseOut_emit (ev : Ev) (hev : ev ≠ .bad) (st : List Bits) (p : Bits) :
    parseOut (emit ev st p) = (ev, encBlobs st, p) := by
  cases ev <;> simp_all [emit, tagOf, parseOut, unframe_frame_app, evOf]
theorem x0_eq (w : Bits) : false :: w = frame (encBlobs []) ++ w := by
  simp [encBlobs, frame]
variable {ctrl : Bits → Bits} {R D : Program} {fR' fD' : Bits → ℕ} {A : Oracle}
theorem absRun_halt {e : ℕ} {x : Bits} {st : List Bits} {p : Bits} (req : Req) (qc : ℕ)
    (h : ctrl x = emit .halt st p) :
    absRun ctrl R D fR' fD' A (e + 1) x req qc = PMF.pure (some (p, req, qc)) := by
  rw [absRun, h, parseOut_emit _ (by decide)]
theorem absRun_callR {e : ℕ} {x : Bits} {st : List Bits} {p : Bits} (req : Req) (qc : ℕ)
    (h : ctrl x = emit .callR st p) :
    absRun ctrl R D fR' fD' A (e + 1) x req qc = (lawOf R (fR' p) p).bind fun o =>
        match o with
        | none => PMF.pure none
        | some w => absRun ctrl R D fR' fD' A e (frame (encBlobs st) ++ w) req qc := by
  rw [absRun, h, parseOut_emit _ (by decide)]; rfl
theorem absRun_callD {e : ℕ} {x : Bits} {st : List Bits} {p : Bits} (req : Req) (qc : ℕ)
    (h : ctrl x = emit .callD st p) :
    absRun ctrl R D fR' fD' A (e + 1) x req qc = (lawOf D (fD' p) p).bind fun o =>
        match o with
        | none => PMF.pure none
        | some w => absRun ctrl R D fR' fD' A e (frame (encBlobs st) ++ w) req qc := by
  rw [absRun, h, parseOut_emit _ (by decide)]; rfl
theorem absRun_unary {e : ℕ} {x : Bits} {st : List Bits} {p : Bits} (req : Req) (qc : ℕ)
    (h : ctrl x = emit .unary st p) :
    absRun ctrl R D fR' fD' A (e + 1) x req qc =
      absRun ctrl R D fR' fD' A e (frame (encBlobs st) ++ List.replicate (binVal p) true) req qc := by
  rw [absRun, h, parseOut_emit _ (by decide)]
theorem absRun_query {e : ℕ} {x : Bits} {st : List Bits} {p : Bits} (req : Req) (qc : ℕ)
    {H : Σ n : ℕ, ZMat n} (h : ctrl x = emit .query st p) (hH : decGram p = some H) :
    absRun ctrl R D fR' fD' A (e + 1) x req qc = (A H.1 H.2).bind fun q =>
      absRun ctrl R D fR' fD' A e (frame (encBlobs st) ++ encVec q) (H :: req)
        (qc + (p.length + 1) ^ 3 + (encVec q).length) := by
  rw [absRun, h, parseOut_emit _ (by decide)]
  simp only [hH]
theorem binVal_cons (b : Bool) (l : Bits) : binVal (b :: l) = 2 * binVal l + if b then 1 else 0 := rfl
theorem binVal_bits (k : ℕ) : binVal k.bits = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [binVal]
      · rw [Nat.bit0_bits m (by omega), binVal_cons, ih m (by omega)]; simp
    · rw [Nat.bit1_bits m, binVal_cons, ih m (by omega)]; simp
theorem len_encNat (k : ℕ) : (encNat k).length = 2 * k.bits.length + 1 := by
  simp [encNat]; omega
theorem bits_len_le (k : ℕ) : k.bits.length ≤ k := by
  rw [Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_two_pow_self
theorem len_encNat_le (k : ℕ) : (encNat k).length ≤ 2 * k + 1 := by
  rw [len_encNat]; have := bits_len_le k; omega
theorem len_frame (w : Bits) : (frame w).length = 2 * w.length + 1 := by
  induction w with
  | nil => simp [frame]
  | cons b w ih => simp [frame] at *; omega
theorem len_encBlobs (l : List Bits) :
    (encBlobs l).length = (l.map fun x => 2 * x.length + 1).sum := by
  induction l with
  | nil => simp [encBlobs]
  | cons a l ih => simp only [encBlobs, List.flatMap_cons, List.length_append, len_frame,
      List.map_cons, List.sum_cons] at *; rw [ih]
theorem len_emit (ev : Ev) (st : List Bits) (p : Bits) :
    (emit ev st p).length = 3 + (2 * (encBlobs st).length + 1) + p.length := by
  cases ev <;> simp [emit, tagOf, len_frame] <;> omega
theorem len_unaryB (k : ℕ) : (unaryB k).length = k := by simp [unaryB]
theorem encInts_append (a b : List ℤ) : encInts (a ++ b) = encInts a ++ encInts b := by
  simp [encInts]
theorem len_encInts (l : List ℤ) : (encInts l).length = (l.map fun x => (encInt x).length).sum := by
  induction l with
  | nil => simp [encInts]
  | cons a l ih => simp [encInts] at *
theorem len_encInt_le_encInts {l : List ℤ} {x : ℤ} (hx : x ∈ l) :
    (encInt x).length ≤ (encInts l).length := by
  rw [len_encInts]
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨x, hx, rfl⟩)
theorem readNat_sound {w r : Bits} {k : ℕ} (h : readNat w = some (k, r)) : encNat k ++ r = w := by
  unfold readNat at h
  simp only at h
  split_ifs at h with h1 h2
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h2]; exact List.take_append_drop _ _
theorem readInt_sound {w r : Bits} {z : ℤ} (h : readInt w = some (z, r)) : encInt z ++ r = w := by
  cases w with
  | nil => simp [readInt] at h
  | cons s w =>
    simp only [readInt] at h
    rcases hr : readNat w with _ | ⟨a, r'⟩
    · rw [hr] at h; simp at h
    rw [hr] at h
    have hw := readNat_sound hr
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    cases s <;> by_cases ha : a = 0 <;> simp_all [encInt] <;> (obtain ⟨rfl, rfl⟩ := h) <;> simp [hw] <;> omega
theorem readIntsAux_sound : ∀ (k : ℕ) {w : Bits} {zs : List ℤ}, readIntsAux k w = some zs →
    encInts zs = w
  | 0, w, zs, h => by
    simp only [readIntsAux] at h
    split_ifs at h with hw
    · simp at h; subst h; simp [encInts, hw]
  | k + 1, w, zs, h => by
    simp only [readIntsAux] at h
    split_ifs at h with hw
    · simp at h; subst h; simp [encInts, hw]
    · rcases h1 : readInt w with _ | ⟨z, r⟩
      · rw [h1] at h; simp at h
      rw [h1] at h
      rcases h2 : readIntsAux k r with _ | zs'
      · simp [h2] at h
      simp [h2] at h
      subst h
      have e1 := readInt_sound h1
      have e2 := readIntsAux_sound k h2
      simp only [encInts, List.flatMap_cons] at e2 ⊢
      rw [e2, e1]
theorem readInts_sound {w : Bits} {zs : List ℤ} (h : readInts w = some zs) : encInts zs = w :=
  readIntsAux_sound _ h
theorem decRandomL_sizes {N : ℕ} {w : Bits} {Hl Ul : List ℤ} (h : decRandomL N w = some (Hl, Ul)) :
    (encInts Hl).length ≤ w.length ∧ (encInts Ul).length ≤ w.length := by
  unfold decRandomL at h
  rcases hz : readInts w with _ | z
  · rw [hz] at h; simp at h
  rw [hz] at h
  simp only at h
  split_ifs at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have e := readInts_sound hz
  rw [← List.take_append_drop (N * N) z, encInts_append] at e
  rw [← e]; simp
theorem decVec_nil {n : ℕ} (hn : 0 < n) : decVec n [] = none := by
  simp [decVec, readInts, readIntsAux]; omega
theorem vecFromList_vecEntries {n : ℕ} (a : ZVec n) : vecFromList n (vecEntries a) = a := by
  funext i; simp [vecFromList, vecEntries]
theorem flatten_getElem?_uniform {α : Type} (n : ℕ) : ∀ (L : List (List α)), (∀ a ∈ L, a.length = n) →
    ∀ (i j : ℕ), j < n → L.flatten[n * i + j]? = L[i]?.bind (fun a => a[j]?)
  | [], _, i, j, _ => by simp
  | a :: L, hL, i, j, hj => by
    have ha := hL a (by simp)
    rw [List.flatten_cons]
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero, Option.bind_some]
      rw [List.getElem?_append_left (by omega)]
    | succ i =>
      rw [List.getElem?_append_right (by rw [ha]; nlinarith), ha]
      rw [show n * (i + 1) + j - n = n * i + j by rw [Nat.mul_succ]; omega]
      rw [flatten_getElem?_uniform n L (fun b hb => hL b (by simp [hb])) i j hj]
      simp
theorem matFromList_matEntries {n : ℕ} (G : ZMat n) : matFromList n (matEntries G) = G := by
  funext i j
  simp only [matFromList, matEntries]
  rw [flatten_getElem?_uniform n _ (by simp) i.val j.val j.isLt]
  simp
theorem decVec_encVec {n : ℕ} (a : ZVec n) : decVec n (encVec a) = some a := by
  rw [decVecL_spec, decVecL_encVec]; simp [vecFromList_vecEntries]
theorem peval_mono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)
section Ctrl
variable {n : ℕ} (G : ZMat n) (b u : ℕ)
def st5 (N t : ℕ) : List Bits :=
  [unaryB 5, encRequest G b u, unaryB N, unaryB b, unaryB u, unaryB t]
def st6 (N t : ℕ) (Ul : List ℤ) : List Bits :=
  [unaryB 6, encRequest G b u, unaryB N, unaryB b, unaryB u, unaryB t, encInts Ul]
def pR (N : ℕ) : Bits := reqL N (8 * N) (padL n N (matEntries G))
theorem c0 : ctrlV (frame (encBlobs []) ++ encRequest G b u) =
    emit .callD [unaryB 1, encRequest G b u] (encNat n) := by
  rw [ctrlV_frame]; simp [stepV, gB, parseReq_encRequest]
theorem c1 (N : ℕ) : ctrlV (frame (encBlobs [unaryB 1, encRequest G b u]) ++ encNat N) =
    emit .unary [unaryB 2, encRequest G b u] N.bits := by
  have h := readNat_encNat_append N []
  rw [List.append_nil] at h
  rw [ctrlV_frame]; simp [stepV, gB, len_unaryB, h]
theorem c2 (N : ℕ) : ctrlV (frame (encBlobs [unaryB 2, encRequest G b u]) ++ unaryB N) =
    emit .unary [unaryB 3, encRequest G b u, unaryB N] b.bits := by
  rw [ctrlV_frame]; simp [stepV, gB, len_unaryB, parseReq_encRequest]
theorem c3 (N : ℕ) : ctrlV (frame (encBlobs [unaryB 3, encRequest G b u, unaryB N]) ++ unaryB b) =
    emit .unary [unaryB 4, encRequest G b u, unaryB N, unaryB b] u.bits := by
  rw [ctrlV_frame]; simp [stepV, gB, len_unaryB, parseReq_encRequest]
theorem c4 (N : ℕ) :
    ctrlV (frame (encBlobs [unaryB 4, encRequest G b u, unaryB N, unaryB b]) ++ unaryB u) =
    if trialsV n N b u = 0 then haltWith [] else emit .callR (st5 G b u N 0) (pR G N) := by
  rw [ctrlV_frame]; simp [stepV, gB, len_unaryB, parseReq_encRequest, st5, pR, unaryB]
theorem nt5 (N t : ℕ) : nextTrialV (st5 G b u N t) =
    if trialsV n N b u ≤ t + 1 then haltWith [] else emit .callR (st5 G b u N (t + 1)) (pR G N) := by
  simp [nextTrialV, st5, gB, len_unaryB, parseReq_encRequest, pR]
theorem nt6 (N t : ℕ) (Ul : List ℤ) : nextTrialV (st6 G b u N t Ul) = nextTrialV (st5 G b u N t) := by
  simp [nextTrialV, st5, st6, gB]
theorem c5 (N t : ℕ) (w : Bits) : ctrlV (frame (encBlobs (st5 G b u N t)) ++ w) =
    match decRandomL N w with
    | none => nextTrialV (st5 G b u N t)
    | some (Hl, Ul) => emit .query (st6 G b u N t Ul) (encNat N ++ encInts Hl) := by
  rw [ctrlV_frame]
  simp only [stepV, st5, gB, len_unaryB, List.getD_cons_zero, List.getD_cons_succ]
  rcases decRandomL N w with _ | ⟨Hl, Ul⟩
  · rfl
  · simp [st6, st5]
theorem c6 (N t : ℕ) (Ul : List ℤ) (r : Bits) : ctrlV (frame (encBlobs (st6 G b u N t Ul)) ++ r) =
    match decVecL N r with
    | none => nextTrialV (st6 G b u N t Ul)
    | some q =>
      match screenL n (matEntries G) (projectL n (mulVecL N Ul q)) with
      | some a => haltWith (encInts a)
      | none => nextTrialV (st6 G b u N t Ul) := by
  rw [ctrlV_frame]
  simp only [stepV, st6, gB, len_unaryB, List.getD_cons_zero, List.getD_cons_succ,
    parseReq_encRequest, readInts_encInts]
  rcases decVecL N r with _ | q
  · rfl
  · rfl
end Ctrl
def padM {n : ℕ} (X : ZMat n) (N : ℕ) : ZMat N := fun i j =>
  if hi : i.val < n then (if hj : j.val < n then X ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0)
  else if i = j then 1 else 0
theorem padGram_eq {n : ℕ} (G : ZMat n) (N : ℕ) : padGram G N = padM G N := rfl
theorem sum_castLE {n N : ℕ} (hnN : n ≤ N) (f : Fin N → ℤ) (hf : ∀ k : Fin N, n ≤ k.val → f k = 0) :
    ∑ k, f k = ∑ k : Fin n, f (Fin.castLE hnN k) := by
  symm
  refine Fintype.sum_of_injective (Fin.castLE hnN) (Fin.castLE_injective hnN) _ f ?_ (fun _ => rfl)
  intro k hk
  apply hf
  by_contra h; push Not at h
  exact hk ⟨⟨k.val, h⟩, Fin.ext rfl⟩
theorem padM_mul {n N : ℕ} (hnN : n ≤ N) (X Y : ZMat n) : padM X N * padM Y N = padM (X * Y) N := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.val < n
  · rw [sum_castLE hnN]
    · by_cases hj : j.val < n
      · simp only [padM, hi, hj, dif_pos, Fin.val_castLE, Fin.is_lt, Matrix.mul_apply]
      · simp only [padM, hi, hj, dif_pos, dif_neg, not_false_eq_true, Fin.val_castLE, Fin.is_lt]
        rw [Finset.sum_eq_zero]
        intro k _
        have : Fin.castLE hnN k ≠ j := by intro h; apply hj; rw [← h]; simp
        simp [this]
    · intro k hk
      simp [padM, hi, show ¬ k.val < n by omega]
  · have : ∀ k, padM X N i k = if i = k then 1 else 0 := by intro k; simp [padM, hi]
    simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp [padM, hi]
theorem padM_one {n N : ℕ} : padM (1 : ZMat n) N = 1 := by
  ext i j
  simp only [padM, Matrix.one_apply]
  by_cases hi : i.val < n
  · by_cases hj : j.val < n
    · simp [hi, hj, Fin.ext_iff]
    · have : i ≠ j := by intro h; apply hj; rw [← h]; exact hi
      simp [hi, hj, this]
  · simp [hi]
theorem padM_transpose {n N : ℕ} (X : ZMat n) : (padM X N).transpose = padM X.transpose N := by
  ext i j
  simp only [Matrix.transpose_apply, padM]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp [hi, hj]
  · have : j ≠ i := by intro h; apply hj; rw [h]; exact hi
    simp [hi, hj, this]
  · have : i ≠ j := by intro h; apply hi; rw [h]; exact hj
    simp [hi, hj, this]
  · simp [hi, hj, eq_comm]
theorem padGram_valid {n N : ℕ} (G : ZMat n) (hG : ValidGram G) (hnN : n ≤ N) (hN : 0 < N) :
    ValidGram (padGram G N) := by
  obtain ⟨_, M, ⟨Minv, hM1, hM2⟩, hGM⟩ := hG
  refine ⟨hN, padM M N, ⟨padM Minv N, ?_, ?_⟩, ?_⟩
  · rw [padM_mul hnN, hM1, padM_one]
  · rw [padM_mul hnN, hM2, padM_one]
  · rw [padGram_eq, hGM, ← padM_mul hnN, ← padM_transpose]
theorem conj_valid {N : ℕ} {K U : ZMat N} (hK : ValidGram K) (hU : Unimodular U) :
    ValidGram (U.transpose * K * U) := by
  obtain ⟨hN, M, ⟨Minv, hM1, hM2⟩, hKM⟩ := hK
  obtain ⟨Uinv, hU1, hU2⟩ := hU
  refine ⟨hN, M * U, ⟨Uinv * Minv, ?_, ?_⟩, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hU1, Matrix.one_mul, hM1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Minv, hM2, Matrix.one_mul, hU2]
  · rw [hKM, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
theorem gamma_sq_le {n N : ℕ} {Γ : ℕ → ℝ} (hn : 0 < n) (hN : 0 < N) (hΓ1 : 1 ≤ Γ N)
    (h : (n : ℝ) * Γ N ^ 2 / (N : ℝ) ≤ 1 / 4) : Γ N ^ 2 ≤ (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ hN'] at h
  nlinarith [sq_nonneg (Γ N)]
theorem len_encInts_padL (n N : ℕ) (z : List ℤ) :
    (encInts (padL n N z)).length ≤ N * N * ((encInts z).length + 4) := by
  rw [len_encInts]
  have hl : (padL n N z).length = N * N := by
    simp [padL, List.length_flatMap, List.sum_replicate]
  calc ((padL n N z).map fun x => (encInt x).length).sum
      ≤ ((padL n N z).map fun x => (encInt x).length).length • ((encInts z).length + 4) := by
        apply List.sum_le_card_nsmul
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        simp only [padL, List.mem_flatMap, List.mem_map, List.mem_range] at hx
        obtain ⟨i, hi, j, hj, rfl⟩ := hx
        split_ifs with h1 h2
        · rw [List.getD_eq_getElem?_getD]
          rcases hz : z[n * i + j]? with _ | x
          · simp [encInt, encNat]
          · have := len_encInt_le_encInts (List.mem_of_getElem? hz); simp; omega
        · simp [encInt, encNat]
        · simp [encInt, encNat]
    _ = N * N * ((encInts z).length + 4) := by simp [hl]
abbrev Out := Option (Bits × Req × ℕ)
section Loop
variable (R : RandomizerCode) (D : DimensionCode) (A : Oracle) {n : ℕ} (G : ZMat n) (b u N : ℕ)
def runV (e : ℕ) (x : Bits) (req : Req) (qc : ℕ) : PMF Out :=
  absRun ctrlV R.code D.code (fR R) (fD D) A e x req qc
def Ψ (e t : ℕ) (req : Req) (qc : ℕ) : PMF Out :=
  (lawOf R.code (fR R (pR G N)) (pR G N)).bind fun o =>
    match o with
    | none => PMF.pure none
    | some w => runV R D A e (frame (encBlobs (st5 G b u N t)) ++ w) req qc
def Θn (e t : ℕ) (req : Req) (qc : ℕ) : PMF Out :=
  if trialsV n N b u ≤ t + 1 then PMF.pure (some ([], req, qc)) else Ψ R D A G b u N e (t + 1) req qc
def Θs (e t : ℕ) (req : Req) (qc : ℕ) (Hl Ul : List ℤ) : PMF Out :=
  (A N (matFromList N Hl)).bind fun q =>
    runV R D A e (frame (encBlobs (st6 G b u N t Ul)) ++ encVec q) (⟨N, matFromList N Hl⟩ :: req)
      (qc + ((encNat N ++ encInts Hl).length + 1) ^ 3 + (encVec q).length)
variable {R D A G b u N}
theorem run_callR {e t : ℕ} {x : Bits} (req : Req) (qc : ℕ)
    (h : ctrlV x = emit .callR (st5 G b u N t) (pR G N)) :
    runV R D A (e + 1) x req qc = Ψ R D A G b u N e t req qc := by
  rw [runV, absRun_callR req qc h]; rfl
theorem run_nt {e t : ℕ} {x : Bits} (req : Req) (qc : ℕ)
    (h : ctrlV x = nextTrialV (st5 G b u N t)) :
    runV R D A (e + 1) x req qc = Θn R D A G b u N e t req qc := by
  rw [nt5] at h
  unfold Θn
  split_ifs at h ⊢ with hL
  · rw [runV, absRun_halt req qc h]
  · exact run_callR req qc h
theorem run5 (e t : ℕ) (w : Bits) (req : Req) (qc : ℕ) :
    runV R D A (e + 1) (frame (encBlobs (st5 G b u N t)) ++ w) req qc =
      match decRandomL N w with
      | none => Θn R D A G b u N e t req qc
      | some (Hl, Ul) => Θs R D A G b u N e t req qc Hl Ul := by
  have h := c5 G b u N t w
  rcases hd : decRandomL N w with _ | ⟨Hl, Ul⟩
  · rw [hd] at h; exact run_nt req qc h
  · rw [hd] at h
    have hH : decGram (encNat N ++ encInts Hl) = some ⟨N, matFromList N Hl⟩ := by
      have := decGram_encGram (matFromList N Hl)
      rwa [(decRandomL_some hd).1] at this
    rw [runV, absRun_query req qc h hH]; rfl
theorem run6 (e t : ℕ) (Ul : List ℤ) (q : ZVec N) (req : Req) (qc : ℕ) :
    runV R D A (e + 1) (frame (encBlobs (st6 G b u N t Ul)) ++ encVec q) req qc =
      match screenL n (matEntries G) (projectL n (mulVecL N Ul (vecEntries q))) with
      | some a => PMF.pure (some (encInts a, req, qc))
      | none => Θn R D A G b u N e t req qc := by
  have h := c6 G b u N t Ul (encVec q)
  rw [decVecL_encVec] at h
  simp only at h
  rcases hs : screenL n (matEntries G) (projectL n (mulVecL N Ul (vecEntries q))) with _ | a
  · rw [hs] at h; rw [nt6] at h; exact run_nt req qc h
  · rw [hs] at h; rw [runV, absRun_halt req qc h]
def FRv (R : RandomizerCode) {n : ℕ} (G : ZMat n) (N : ℕ) : ℕ := randomFuel R (padGram G N) (8 * N)
theorem pR_eq : pR G N = encRequest (padGram G N) (8 * N) 0 := reqL_padL G N
theorem fR_pR : fR R (pR G N) = FRv R G N := by rw [pR_eq, fR_spec]; rfl
def Halts (R : RandomizerCode) {n : ℕ} (G : ZMat n) (N : ℕ) : Prop :=
  ∀ o ∈ (lawOf R.code (fR R (pR G N)) (pR G N)).support, ∃ w, o = some w ∧ w.length ≤ FRv R G N
theorem psi_eq (hh : Halts R G N) (e t : ℕ) (req : Req) (qc : ℕ) :
    Ψ R D A G b u N (e + 1) t req qc = (finiteLaw R (padGram G N) (8 * N)).bind fun h =>
      match h with
      | none => Θn R D A G b u N e t req qc
      | some (H, U) => Θs R D A G b u N e t req qc (matEntries H) (matEntries U) := by
  rw [← lawOf_finiteLaw, PMF.bind_map]
  unfold Ψ
  have e1 : lawOf R.code (randomFuel R (padGram G N) (8 * N)) (encRequest (padGram G N) (8 * N) 0)
      = lawOf R.code (fR R (pR G N)) (pR G N) := by rw [fR_pR, pR_eq]; rfl
  rw [e1]
  apply pmf_bind_congr
  intro o ho
  obtain ⟨w, rfl, _⟩ := hh o ho
  simp only [Function.comp, Option.bind_some]
  rw [run5, decRandomL_spec]
  rcases hd : decRandomL N w with _ | ⟨Hl, Ul⟩
  · rfl
  · simp only [Option.map_some]
    rw [(decRandomL_some hd).1, (decRandomL_some hd).2]
theorem loop_law (hn : 0 < n) (hh : Halts R G N) : ∀ k t e (req : Req) (qc : ℕ),
    t + k = trialsV n N b u → 1 ≤ k → 2 * k ≤ e →
    (Ψ R D A G b u N e t req qc).map (outDec (decVec n)) = firstSuccess (paddingTrial R A G N) k := by
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro t e req qc htk hk he
    obtain ⟨e2, rfl⟩ : ∃ e2, e = e2 + 2 := ⟨e - 2, by omega⟩
    have hnc : ∀ e' (req' : Req) (qc' : ℕ), 2 * k ≤ e' →
        (Θn R D A G b u N e' t req' qc').map (outDec (decVec n)) =
          firstSuccess (paddingTrial R A G N) k := by
      intro e' req' qc' he'
      unfold Θn
      split_ifs with hL
      · have hk0 : k = 0 := by omega
        subst hk0
        rw [PMF.pure_map]; simp [outDec, decVec_nil hn, firstSuccess]
      · exact ih (t + 1) e' req' qc' (by omega) (by omega) he'
    rw [psi_eq hh, PMF.map_bind, firstSuccess, paddingTrial, PMF.bind_bind]
    congr 1
    funext h
    rcases h with _ | ⟨H, U⟩
    · simp only [PMF.pure_bind]
      exact hnc _ _ _ (by omega)
    · simp only
      unfold Θs
      rw [matFromList_matEntries, PMF.map_bind, PMF.bind_map]
      congr 1
      funext q
      simp only [Function.comp]
      rw [run6, mulVecL_spec, projectL_spec, screenL_spec]
      rcases hs : screen G (project (n := n) (U.mulVec q)) with _ | a
      · simp only [Option.map_none]
        exact hnc _ _ _ (by omega)
      · simp only [Option.map_some, PMF.pure_map, PMF.pure_bind]
        simp [outDec]
        exact congrArg PMF.pure (decVec_encVec a)
end Loop
section Supp
variable {R : RandomizerCode} {D : DimensionCode} {A : Oracle} {n : ℕ} {G : ZMat n} {b u N : ℕ}
def Good (N Qt k : ℕ) (req : Req) (qc : ℕ) (o : Out) : Prop :=
  ∃ out req' qc', o = some (out, req', qc') ∧ qc' ≤ qc + k * Qt ∧ req'.length ≤ req.length + k ∧
    ∀ H ∈ req', H ∈ req ∨ (H.1 = N ∧ ValidGram H.2)
theorem good_mono {Qt k k' : ℕ} {req : Req} {qc : ℕ} {o : Out} (h : Good N Qt k req qc o) (hk : k ≤ k') :
    Good N Qt k' req qc o := by
  obtain ⟨out, req', qc', rfl, h1, h2, h3⟩ := h
  exact ⟨out, req', qc', rfl, le_trans h1 (by gcongr), by omega, h3⟩
theorem good_halt (Qt k : ℕ) (out : Bits) (req : Req) (qc : ℕ) : Good N Qt k req qc (some (out, req, qc)) :=
  ⟨out, req, qc, rfl, by omega, by omega, fun H hH => Or.inl hH⟩
theorem good_cons {Qt k a d : ℕ} {H : ZMat N} {req : Req} {qc : ℕ} {o : Out}
    (h : Good N Qt k (⟨N, H⟩ :: req) (qc + a + d) o) (hΔ : a + d ≤ Qt) (hH : ValidGram H) :
    Good N Qt (k + 1) req qc o := by
  obtain ⟨out, req', qc', rfl, h1, h2, h3⟩ := h
  refine ⟨out, req', qc', rfl, ?_, ?_, ?_⟩
  · rw [Nat.succ_mul]; omega
  · simp at h2; omega
  · intro H' hH'
    rcases h3 H' hH' with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr ⟨rfl, hH⟩
      · exact Or.inl h
    · exact Or.inr h
theorem loop_supp (hh : Halts R G N) {QA : ℕ}
    (hsupp : ∀ H U, finiteLaw R (padGram G N) (8 * N) (some (H, U)) ≠ 0 →
      ValidGram H ∧ (encInts (matEntries H)).length ≤ FRv R G N)
    (hA : ∀ H : ZMat N, ValidGram H → (encInts (matEntries H)).length ≤ FRv R G N →
      ∀ q, A N H q ≠ 0 → (encVec q).length ≤ QA) :
    ∀ k t e (req : Req) (qc : ℕ), t + k = trialsV n N b u → 1 ≤ k → 2 * k ≤ e →
    ∀ o ∈ (Ψ R D A G b u N e t req qc).support,
      Good N (((encNat N).length + FRv R G N + 1) ^ 3 + QA) k req qc o := by
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro t e req qc htk hk he o ho
    obtain ⟨e2, rfl⟩ : ∃ e2, e = e2 + 2 := ⟨e - 2, by omega⟩
    have hnc : ∀ e' (req' : Req) (qc' : ℕ), 2 * k ≤ e' →
        ∀ o ∈ (Θn R D A G b u N e' t req' qc').support,
          Good N (((encNat N).length + FRv R G N + 1) ^ 3 + QA) k req' qc' o := by
      intro e' req' qc' he' o ho
      unfold Θn at ho
      split_ifs at ho with hL
      · rw [PMF.support_pure, Set.mem_singleton_iff] at ho; subst ho; exact good_halt _ _ _ _ _
      · exact ih (t + 1) e' req' qc' (by omega) (by omega) he' o ho
    rw [psi_eq hh, PMF.mem_support_bind_iff] at ho
    obtain ⟨h, hh1, ho⟩ := ho
    rcases h with _ | ⟨H, U⟩
    · exact good_mono (hnc _ _ _ (by omega) o ho) (by omega)
    · obtain ⟨hHv, hHs⟩ := hsupp H U ((PMF.mem_support_iff _ _).1 hh1)
      simp only at ho
      unfold Θs at ho
      rw [matFromList_matEntries, PMF.mem_support_bind_iff] at ho
      obtain ⟨q, hq, ho⟩ := ho
      have hΔ : ((encNat N ++ encInts (matEntries H)).length + 1) ^ 3 + (encVec q).length ≤
          ((encNat N).length + FRv R G N + 1) ^ 3 + QA := by
        have h1 := hA H hHv hHs q ((PMF.mem_support_iff _ _).1 hq)
        have h2 : (encNat N ++ encInts (matEntries H)).length + 1 ≤ (encNat N).length + FRv R G N + 1 := by
          simp; omega
        have h3 := Nat.pow_le_pow_left h2 3
        omega
      rw [run6, mulVecL_spec, projectL_spec, screenL_spec] at ho
      rcases hs : screen G (project (n := n) (U.mulVec q)) with _ | a
      · rw [hs] at ho
        exact good_cons (hnc _ _ _ (by omega) o ho) hΔ hHv
      · rw [hs] at ho
        simp only [Option.map_some, PMF.support_pure, Set.mem_singleton_iff] at ho
        subst ho
        exact good_cons (good_halt _ _ _ _ _) hΔ hHv
end Supp
section Elok
variable {ctrl : Bits → Bits} {Rc Dc : Program} {fR' fD' : Bits → ℕ} {A : Oracle} {S F : ℕ}
theorem elok_halt {e : ℕ} {x : Bits} {st : List Bits} {p : Bits} (h : ctrl x = emit .halt st p)
    (h1 : x.length ≤ S) (h2 : (emit .halt st p).length ≤ S) :
    ElOK ctrl Rc Dc fR' fD' A S F (e + 1) x := by
  rw [ElOK]; refine ⟨h1, h ▸ h2, ?_⟩; rw [h, parseOut_emit _ (by decide)]; trivial
theorem elok_callR {e : ℕ} {x : Bits} {st : List Bits} {p : Bits} (h : ctrl x = emit .callR st p)
    (h1 : x.length ≤ S) (h2 : (emit .callR st p).length ≤ S) (hF : fR' p ≤ F)
    (hc : ∀ o ∈ (lawOf Rc (fR' p) p).support, ∃ w, o = some w ∧
      ElOK ctrl Rc Dc fR' fD' A S F e (frame (encBlobs st) ++ w)) :
    ElOK ctrl Rc Dc fR' fD' A S F (e + 1) x := by
  rw [ElOK]; refine ⟨h1, h ▸ h2, ?_⟩; rw [h, parseOut_emit _ (by decide)]; exact ⟨hF, hc⟩
theorem elok_callD {e : ℕ} {x : Bits} {st : List Bits} {p : Bits} (h : ctrl x = emit .callD st p)
    (h1 : x.length ≤ S) (h2 : (emit .callD st p).length ≤ S) (hF : fD' p ≤ F)
    (hc : ∀ o ∈ (lawOf Dc (fD' p) p).support, ∃ w, o = some w ∧
      ElOK ctrl Rc Dc fR' fD' A S F e (frame (encBlobs st) ++ w)) :
    ElOK ctrl Rc Dc fR' fD' A S F (e + 1) x := by
  rw [ElOK]; refine ⟨h1, h ▸ h2, ?_⟩; rw [h, parseOut_emit _ (by decide)]; exact ⟨hF, hc⟩
theorem elok_unary {e : ℕ} {x : Bits} {st : List Bits} {p : Bits} (h : ctrl x = emit .unary st p)
    (h1 : x.length ≤ S) (h2 : (emit .unary st p).length ≤ S) (hb : binVal p ≤ S)
    (hc : ElOK ctrl Rc Dc fR' fD' A S F e (frame (encBlobs st) ++ List.replicate (binVal p) true)) :
    ElOK ctrl Rc Dc fR' fD' A S F (e + 1) x := by
  rw [ElOK]; refine ⟨h1, h ▸ h2, ?_⟩; rw [h, parseOut_emit _ (by decide)]; exact ⟨hb, hc⟩
theorem elok_query {e : ℕ} {x : Bits} {st : List Bits} {p : Bits} {H0 : Σ n : ℕ, ZMat n}
    (h : ctrl x = emit .query st p) (hH : decGram p = some H0)
    (h1 : x.length ≤ S) (h2 : (emit .query st p).length ≤ S)
    (hc : ∀ q, A H0.1 H0.2 q ≠ 0 → ElOK ctrl Rc Dc fR' fD' A S F e (frame (encBlobs st) ++ encVec q)) :
    ElOK ctrl Rc Dc fR' fD' A S F (e + 1) x := by
  rw [ElOK]; refine ⟨h1, h ▸ h2, ?_⟩; rw [h, parseOut_emit _ (by decide)]
  refine ⟨fun h' => (by rw [hH] at h'; cases h'), fun H hH' q hq => ?_⟩
  rw [hH] at hH'; cases hH'; exact hc q hq
end Elok
section ElokLoop
variable {R : RandomizerCode} {D : DimensionCode} {A : Oracle} {n : ℕ} {G : ZMat n} {b u N : ℕ}
theorem len5 (t : ℕ) : (encBlobs (st5 G b u N t)).length =
    2 * (5 + (encRequest G b u).length + N + b + u + t) + 6 := by
  simp [len_encBlobs, st5, len_unaryB]; ring
theorem len6 (t : ℕ) (Ul : List ℤ) : (encBlobs (st6 G b u N t Ul)).length =
    2 * (6 + (encRequest G b u).length + N + b + u + t + (encInts Ul).length) + 7 := by
  simp [len_encBlobs, st6, len_unaryB]; ring
theorem fin_supp (hh : Halts R G N) {w : Bits} {Hl Ul : List ℤ}
    (hw : some w ∈ (lawOf R.code (fR R (pR G N)) (pR G N)).support)
    (hd : decRandomL N w = some (Hl, Ul)) :
    finiteLaw R (padGram G N) (8 * N) (some (matFromList N Hl, matFromList N Ul)) ≠ 0 := by
  rw [← PMF.mem_support_iff, ← lawOf_finiteLaw, PMF.support_map]
  refine ⟨some w, ?_, ?_⟩
  · rw [← fR_spec, ← pR_eq]; exact hw
  · simp [decRandomL_spec, hd]
theorem loop_elok (hh : Halts R G N) {S F QA UA : ℕ}
    (hsupp : ∀ H U, finiteLaw R (padGram G N) (8 * N) (some (H, U)) ≠ 0 → ValidGram H)
    (hA : ∀ H : ZMat N, ValidGram H → (encInts (matEntries H)).length ≤ FRv R G N →
      ∀ q, A N H q ≠ 0 → (encVec q).length ≤ QA)
    (hU : ∀ (c a : ZVec n), screen G c = some a → (encVec a).length ≤ UA)
    (hF : FRv R G N ≤ F)
    (hS : 16 * ((encRequest G b u).length + N + b + u + trialsV n N b u + FRv R G N + QA + UA +
      (pR G N).length) + 100 ≤ S) :
    ∀ k t e, t + k = trialsV n N b u → 1 ≤ k → 2 * k ≤ e →
    ∀ o ∈ (lawOf R.code (fR R (pR G N)) (pR G N)).support, ∃ w, o = some w ∧
      ElOK ctrlV R.code D.code (fR R) (fD D) A S F e (frame (encBlobs (st5 G b u N t)) ++ w) := by
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro t e htk hk he o ho
    obtain ⟨w, rfl, hwl⟩ := hh o ho
    refine ⟨w, rfl, ?_⟩
    obtain ⟨e2, rfl⟩ : ∃ e2, e = e2 + 2 := ⟨e - 2, by omega⟩
    have hx5 : (frame (encBlobs (st5 G b u N t)) ++ w).length ≤ S := by
      simp only [List.length_append, len_frame, len5]; omega
    have ntOK : ∀ e' (x : Bits), 2 * k ≤ e' → ctrlV x = nextTrialV (st5 G b u N t) → x.length ≤ S →
        ElOK ctrlV R.code D.code (fR R) (fD D) A S F (e' + 1) x := by
      intro e' x he' h hx
      rw [nt5] at h
      split_ifs at h with hL
      · exact elok_halt h hx (by simp [len_emit, encBlobs]; omega)
      · refine elok_callR h hx ?_ (by rw [fR_pR]; exact hF) ?_
        · simp only [len_emit, len5]; omega
        · exact ih (t + 1) e' (by omega) (by omega) he'
    have h5 := c5 G b u N t w
    rcases hd : decRandomL N w with _ | ⟨Hl, Ul⟩
    · rw [hd] at h5; exact ntOK _ _ (by omega) h5 hx5
    · rw [hd] at h5
      obtain ⟨hHs, hUs⟩ := decRandomL_sizes hd
      have hH : decGram (encNat N ++ encInts Hl) = some ⟨N, matFromList N Hl⟩ := by
        have := decGram_encGram (matFromList N Hl)
        rwa [(decRandomL_some hd).1] at this
      have hv := hsupp _ _ (fin_supp hh ho hd)
      have hN := len_encNat_le N
      refine elok_query h5 hH hx5 (by simp only [len_emit, len6, List.length_append]; omega) ?_
      intro q hq
      have hql := hA _ hv (by rw [(decRandomL_some hd).1]; omega) q hq
      have hx6 : (frame (encBlobs (st6 G b u N t Ul)) ++ encVec q).length ≤ S := by
        simp only [List.length_append, len_frame, len6]; omega
      have h6 := c6 G b u N t Ul (encVec q)
      rw [decVecL_encVec] at h6
      simp only at h6
      rcases hs : screenL n (matEntries G) (projectL n (mulVecL N Ul (vecEntries q))) with _ | a
      · rw [hs, nt6] at h6; exact ntOK _ _ (by omega) h6 hx6
      · rw [hs] at h6
        have hUl : Ul = matEntries (matFromList N Ul) := (decRandomL_some hd).2.symm
        rw [hUl, mulVecL_spec, projectL_spec, screenL_spec] at hs
        rcases hs' : screen G (project (n := n) ((matFromList N Ul).mulVec q)) with _ | a'
        · rw [hs'] at hs; cases hs
        · rw [hs'] at hs; simp only [Option.map_some, Option.some.injEq] at hs
          subst hs
          have := hU _ _ hs'
          exact elok_halt h6 hx6 (by simp [len_emit, encBlobs, haltWith]; simp [encVec] at this; omega)
end ElokLoop
section Prefix
variable {R : RandomizerCode} {D : DimensionCode} {A : Oracle} {n : ℕ} {G : ZMat n} {b u : ℕ}
theorem rep_bits (N : ℕ) : List.replicate (binVal N.bits) true = unaryB N := by rw [binVal_bits]; rfl
theorem prefix_run {Γ : ℕ → ℝ} (hD : DimensionImplementation Γ D) (hn : 0 < n) (e' : ℕ) :
    runV R D A (e' + 5) (false :: encRequest G b u) [] 0 =
      if trialsV n (D.dimension n) b u = 0 then PMF.pure (some ([], [], 0))
      else Ψ R D A G b u (D.dimension n) e' 0 [] 0 := by
  rw [x0_eq, runV, absRun_callD [] 0 (c0 G b u), fD_spec, lawOf_D Γ D hD n hn, PMF.pure_bind]
  simp only
  rw [absRun_unary [] 0 (c1 G b u _), rep_bits, absRun_unary [] 0 (c2 G b u _), rep_bits,
    absRun_unary [] 0 (c3 G b u _), rep_bits]
  have h4 := c4 G b u (D.dimension n)
  split_ifs at h4 ⊢ with hL
  · exact absRun_halt [] 0 h4
  · exact run_callR [] 0 h4
end Prefix
section Inst
variable {R : RandomizerCode} {D : DimensionCode} {A : Oracle} {n : ℕ} {G : ZMat n} {b u N : ℕ}
theorem halts_of (hR : FiniteImplementation R) (hK : ValidGram (padGram G N)) (hN : 0 < N) :
    Halts R G N := by
  unfold Halts; rw [fR_pR, pR_eq]
  intro o ho
  exact lawOf_R_halts R hR (padGram G N) hK (8 * N) (by omega) o ho
theorem supp_of (hR : FiniteImplementation R) (hK : ValidGram (padGram G N)) (hN : 0 < N) :
    ∀ H U, finiteLaw R (padGram G N) (8 * N) (some (H, U)) ≠ 0 →
      ValidGram H ∧ (encInts (matEntries H)).length ≤ FRv R G N := by
  intro H U h
  refine ⟨?_, ?_⟩
  · obtain ⟨hU, hHeq⟩ := (hR.2 N (padGram G N) hK (8 * N) (by omega)).2.1 (H, U) h
    simp only at hU hHeq
    rw [hHeq]; exact conj_valid hK hU
  · rw [← PMF.mem_support_iff, ← lawOf_finiteLaw, PMF.support_map] at h
    obtain ⟨o, ho, hg⟩ := h
    obtain ⟨w, rfl, hw⟩ := lawOf_R_halts R hR (padGram G N) hK (8 * N) (by omega) o ho
    simp only [Option.bind_some, decRandomL_spec] at hg
    rcases hd : decRandomL N w with _ | ⟨Hl, Ul⟩
    · rw [hd] at hg; cases hg
    · rw [hd] at hg
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      rw [(decRandomL_some hd).1]
      exact le_trans (decRandomL_sizes hd).1 hw
theorem ans_of {Γ : ℕ → ℝ} (hA : CorrectOracle Γ A) (hΓN : Γ N ^ 2 ≤ (N : ℝ)) {PA : Polynomial ℕ}
    (hPA : ∀ (N : ℕ) (H : ZMat N) (q : ZVec N), ValidGram H →
      (qnorm H q : ℝ) ≤ N → (encVec q).length ≤ PA.eval (N + (encMat H).length)) :
    ∀ H : ZMat N, ValidGram H → (encInts (matEntries H)).length ≤ FRv R G N →
      ∀ q, A N H q ≠ 0 → (encVec q).length ≤ PA.eval (N + FRv R G N) := by
  intro H hv hs q hq
  have h1 := (hA N H hv q hq).2
  refine le_trans (hPA N H q hv (le_trans h1 hΓN)) (peval_mono _ ?_)
  show N + (encInts (matEntries H)).length ≤ _; omega
theorem unit_of (hG : ValidGram G) {PA : Polynomial ℕ}
    (hPA : ∀ (N : ℕ) (H : ZMat N) (q : ZVec N), ValidGram H →
      (qnorm H q : ℝ) ≤ N → (encVec q).length ≤ PA.eval (N + (encMat H).length)) :
    ∀ (c a : ZVec n), screen G c = some a → (encVec a).length ≤ PA.eval (n + (encMat G).length) := by
  intro c a h
  unfold screen at h
  split_ifs at h with h1 h2
  cases h
  apply hPA n G _ hG
  rw [h2]; have : (1 : ℝ) ≤ n := by exact_mod_cast hG.1
  push_cast; linarith
theorem trialsZ_le (n N num den limit : ℕ) : trialsZ n N num den limit ≤ limit := by
  unfold trialsZ
  rcases h : (List.range (limit + 1)).find? _ with _ | t
  · simp
  · have := List.mem_of_find?_eq_some h
    simp at this ⊢; omega
theorem trialsV_le (n N b u : ℕ) : trialsV n N b u ≤ 8 * N * (b + u + 10) := trialsZ_le _ _ _ _ _
theorem len_req : (encRequest G b u).length ≤ (encGram G).length + 2 * b + 2 * u + 2 := by
  have h1 := len_encNat_le b; have h2 := len_encNat_le u
  simp [encRequest, encGram]; omega
theorem encMat_padGram : encMat (padGram G N) = encInts (padL n N (matEntries G)) := by
  have h := reqL_padL G N
  simp only [reqL, encRequest, List.append_assoc] at h
  exact (List.append_cancel_left (List.append_cancel_left (List.append_cancel_left h))).symm
theorem len_matK : (encMat (padGram G N)).length ≤ N * N * ((encMat G).length + 4) := by
  rw [encMat_padGram]; exact len_encInts_padL _ _ _
theorem len_pR : (pR G N).length ≤ 18 * N + 3 + N * N * ((encMat G).length + 4) := by
  rw [pR_eq]
  have h1 := len_encNat_le N; have h2 := len_encNat_le (8 * N); have h3 := len_matK (G := G) (N := N)
  simp [encRequest, encNat] at *; omega
theorem FRv_eq : FRv R G N = R.clock.eval ((encNat N).length + (encMat (padGram G N)).length + N + 8 * N + 1) := by
  simp [FRv, randomFuel, encGram]
end Inst
section PrefixElok
variable {R : RandomizerCode} {D : DimensionCode} {A : Oracle} {n : ℕ} {G : ZMat n} {b u : ℕ}
theorem prefix_elok {Γ : ℕ → ℝ} (hD : DimensionImplementation Γ D) (hn : 0 < n) {S F e' : ℕ}
    (hnN : n ≤ D.dimension n)
    (hS : 16 * ((encRequest G b u).length + D.dimension n + b + u + (pR G (D.dimension n)).length)
      + 100 ≤ S)
    (hFD : D.clock.eval (n + 1) ≤ F) (hFR : FRv R G (D.dimension n) ≤ F)
    (hloop : trialsV n (D.dimension n) b u ≠ 0 →
      ∀ o ∈ (lawOf R.code (fR R (pR G (D.dimension n))) (pR G (D.dimension n))).support,
      ∃ w, o = some w ∧ ElOK ctrlV R.code D.code (fR R) (fD D) A S F e'
        (frame (encBlobs (st5 G b u (D.dimension n) 0)) ++ w)) :
    ElOK ctrlV R.code D.code (fR R) (fD D) A S F (e' + 5) (false :: encRequest G b u) := by
  have hN := len_encNat_le (D.dimension n); have hn' := len_encNat_le n
  have hbN := bits_len_le (D.dimension n); have hbb := bits_len_le b; have hbu := bits_len_le u
  rw [x0_eq]
  refine elok_callD (c0 G b u)
    (by simp only [List.length_append, len_frame, len_encBlobs, List.map_nil, List.sum_nil]; omega)
    (by simp only [len_emit, len_encBlobs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          len_unaryB]; omega)
    (by rw [fD_spec]; exact hFD) ?_
  rw [fD_spec, lawOf_D Γ D hD n hn]
  intro o ho
  rw [PMF.support_pure, Set.mem_singleton_iff] at ho
  subst ho
  refine ⟨_, rfl, ?_⟩
  refine elok_unary (c1 G b u _)
    (by simp only [List.length_append, len_frame, len_encBlobs, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, len_unaryB]; omega)
    (by simp only [len_emit, len_encBlobs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          len_unaryB]; omega)
    (by rw [binVal_bits]; omega) ?_
  rw [rep_bits]
  refine elok_unary (c2 G b u _)
    (by simp only [List.length_append, len_frame, len_encBlobs, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, len_unaryB]; omega)
    (by simp only [len_emit, len_encBlobs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          len_unaryB]; omega)
    (by rw [binVal_bits]; omega) ?_
  rw [rep_bits]
  refine elok_unary (c3 G b u _)
    (by simp only [List.length_append, len_frame, len_encBlobs, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, len_unaryB]; omega)
    (by simp only [len_emit, len_encBlobs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          len_unaryB]; omega)
    (by rw [binVal_bits]; omega) ?_
  rw [rep_bits]
  have hx4 : (frame (encBlobs [unaryB 4, encRequest G b u, unaryB (D.dimension n), unaryB b]) ++
      unaryB u).length ≤ S := by
    simp only [List.length_append, len_frame, len_encBlobs, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, len_unaryB]; omega
  have h4 := c4 G b u (D.dimension n)
  split_ifs at h4 with hL
  · exact elok_halt h4 hx4 (by simp [haltWith, len_emit, encBlobs]; omega)
  · exact elok_callR h4 hx4 (by rw [len_emit, len5]; omega) (by rw [fR_pR]; exact hFR) (hloop hL)
end PrefixElok
open Polynomial in
def PK : Polynomial ℕ := 2 * X + 1 + X * X * (X + 4) + 9 * X + 1
open Polynomial in
def PL : Polynomial ℕ := 8 * X * (X + 10)
open Polynomial in
def PPR : Polynomial ℕ := 18 * X + 3 + X * X * (X + 4)
def PFR (c : Polynomial ℕ) : Polynomial ℕ := c.comp PK
open Polynomial in
def PQA (c PA : Polynomial ℕ) : Polynomial ℕ := PA.comp (X + PFR c)
open Polynomial in
def PUA (PA : Polynomial ℕ) : Polynomial ℕ := PA.comp (2 * X)
open Polynomial in
def cSv (c PA : Polynomial ℕ) : Polynomial ℕ :=
  16 * ((3 * X + 2) + X + X + X + PL + PFR c + PQA c PA + PUA PA + PPR) + 100
open Polynomial in
def cFv (c d : Polynomial ℕ) : Polynomial ℕ := PFR c + d.comp (X + 1)
def cEv : Polynomial ℕ := 2 * PL + 5
open Polynomial in
def cQv (c PA : Polynomial ℕ) : Polynomial ℕ := PL * ((2 * X + 1 + PFR c + 1) ^ 3 + PQA c PA)
section PolyEval
open Polynomial
variable (c d PA : Polynomial ℕ) (s : ℕ)
theorem PK_eval : PK.eval s = 2 * s + 1 + s * s * (s + 4) + 9 * s + 1 := by
  simp only [PK, eval_add, eval_mul, eval_X, eval_ofNat, eval_one]
theorem PL_eval : PL.eval s = 8 * s * (s + 10) := by
  simp only [PL, eval_add, eval_mul, eval_X, eval_ofNat, eval_one]
theorem PPR_eval : PPR.eval s = 18 * s + 3 + s * s * (s + 4) := by
  simp only [PPR, eval_add, eval_mul, eval_X, eval_ofNat, eval_one]
theorem PFR_eval : (PFR c).eval s = c.eval (PK.eval s) := by simp only [PFR, eval_comp]
theorem PQA_eval : (PQA c PA).eval s = PA.eval (s + (PFR c).eval s) := by
  simp only [PQA, eval_comp, eval_add, eval_X]
theorem PUA_eval : (PUA PA).eval s = PA.eval (2 * s) := by
  simp only [PUA, eval_comp, eval_mul, eval_X, eval_ofNat]
theorem cSv_eval : (cSv c PA).eval s = 16 * ((3 * s + 2) + s + s + s + PL.eval s + (PFR c).eval s +
    (PQA c PA).eval s + (PUA PA).eval s + PPR.eval s) + 100 := by
  simp only [cSv, eval_add, eval_mul, eval_X, eval_ofNat, eval_one]
theorem cFv_eval : (cFv c d).eval s = (PFR c).eval s + d.eval (s + 1) := by
  simp only [cFv, eval_add, eval_comp, eval_X, eval_one]
theorem cEv_eval : cEv.eval s = 2 * PL.eval s + 5 := by
  simp only [cEv, eval_add, eval_mul, eval_ofNat]
theorem cQv_eval : (cQv c PA).eval s = PL.eval s * ((2 * s + 1 + (PFR c).eval s + 1) ^ 3 +
    (PQA c PA).eval s) := by
  simp only [cQv, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
end PolyEval
end LV
open LV in
theorem ctrlV_law (Γ : ℕ → ℝ) (hΓ : ∀ d : ℕ, 0 < d → 1 ≤ Γ d) (R : RandomizerCode)
    (hR : FiniteImplementation R) (D : DimensionCode) (hD : DimensionImplementation Γ D) :
    ∃ cE cS cF cQ : Polynomial ℕ, ∀ (n : ℕ) (G : ZMat n), ValidGram G → ∀ A : Oracle,
      CorrectOracle Γ A → ∀ b u : ℕ,
      let N := D.dimension n
      let s := sizeParameter G N b u
      let x0 := false :: encRequest G b u
      ElOK ctrlV R.code D.code (fR R) (fD D) A (cS.eval s) (cF.eval s) (cE.eval s) x0 ∧
      (absRun ctrlV R.code D.code (fR R) (fD D) A (cE.eval s) x0 [] 0).map (outDec (decVec n)) =
        exactVectorLaw R A G N b u ∧
      ∀ o ∈ (absRun ctrlV R.code D.code (fR R) (fD D) A (cE.eval s) x0 [] 0).support,
        ∃ out req qc, o = some (out, req, qc) ∧ qc ≤ cQ.eval s ∧
          req.length ≤ vectorTrials n N b u ∧ ∀ H ∈ req, H.1 = N ∧ ValidGram H.2 := by
  obtain ⟨PA, hPA⟩ := answer_size
  refine ⟨cEv, cSv R.clock PA, cFv R.clock D.clock, cQv R.clock PA, ?_⟩
  intro n G hG A hA b u
  dsimp only
  have hn : 0 < n := hG.1
  obtain ⟨hnN, hΓ1, hΓq, -⟩ := hD.2.2.2 n hn
  have hN : 0 < D.dimension n := by omega
  have hK := padGram_valid G hG hnN hN
  have hh := halts_of hR hK hN
  have hsupp := supp_of hR hK hN
  have hAns := ans_of (R := R) (G := G) hA (gamma_sq_le hn hN hΓ1 hΓq) hPA
  have hUnit := unit_of hG hPA
  have hspec := trialsV_spec hn hnN b u
  generalize hNdef : D.dimension n = N at *
  generalize hsdef : sizeParameter G N b u = s
  have hsize : (encGram G).length + N + b + u + 1 = s := hsdef
  have hgm : (encGram G).length = (encNat n).length + (encMat G).length := by
    simp [encGram]
  have hRQ : (encRequest G b u).length ≤ 3 * s + 2 := by have := len_req (G := G) (b := b) (u := u); omega
  have hmul : N * N * ((encMat G).length + 4) ≤ s * s * (s + 4) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hLb : trialsV n N b u ≤ PL.eval s := by
    rw [PL_eval]
    exact le_trans (trialsV_le n N b u) (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) (by omega))
  have hpR : (pR G N).length ≤ PPR.eval s := by
    rw [PPR_eval]; have := len_pR (G := G) (N := N); omega
  have hFR : FRv R G N ≤ (PFR R.clock).eval s := by
    rw [FRv_eq, PFR_eval]; apply peval_mono; rw [PK_eval]
    have := len_encNat_le N; have := len_matK (G := G) (N := N); omega
  have hQA : PA.eval (N + FRv R G N) ≤ (PQA R.clock PA).eval s := by
    rw [PQA_eval]; apply peval_mono; omega
  have hUA : PA.eval (n + (encMat G).length) ≤ (PUA PA).eval s := by
    rw [PUA_eval]; apply peval_mono; omega
  have hS : 16 * ((encRequest G b u).length + N + b + u + trialsV n N b u + FRv R G N +
      PA.eval (N + FRv R G N) + PA.eval (n + (encMat G).length) + (pR G N).length) + 100 ≤
      (cSv R.clock PA).eval s := by
    rw [cSv_eval]; omega
  have hFF : FRv R G N ≤ (cFv R.clock D.clock).eval s := by rw [cFv_eval]; omega
  have hFD : D.clock.eval (n + 1) ≤ (cFv R.clock D.clock).eval s := by
    rw [cFv_eval]; have := peval_mono D.clock (show n + 1 ≤ s + 1 by omega); omega
  have hrun := prefix_run (R := R) (A := A) (G := G) (b := b) (u := u) hD hn (2 * PL.eval s)
  rw [hNdef] at hrun
  unfold runV at hrun
  rw [cEv_eval, hrun]
  refine ⟨?_, ?_, ?_⟩
  · have := prefix_elok (R := R) (A := A) (G := G) (b := b) (u := u) (S := (cSv R.clock PA).eval s)
      (F := (cFv R.clock D.clock).eval s) (e' := 2 * PL.eval s) hD hn (by omega) (by rw [hNdef]; omega)
      hFD (by rw [hNdef]; exact hFF) (by
        rw [hNdef]; intro hL0
        exact loop_elok hh (fun H U h => (hsupp H U h).1) hAns hUnit hFF hS (trialsV n N b u) 0 (2 * PL.eval s) (by omega)
          (by omega) (by omega))
    exact this
  · split_ifs with hL0
    · rw [PMF.pure_map]; simp only [outDec, decVec_nil hn]
      rw [exactVectorLaw, ← hspec, hL0]; rfl
    · rw [loop_law hn hh (trialsV n N b u) 0 (2 * PL.eval s) [] 0 (by omega) (by omega) (by omega), exactVectorLaw, hspec]
  · split_ifs with hL0
    · intro o ho
      rw [PMF.support_pure, Set.mem_singleton_iff] at ho
      subst ho
      exact ⟨[], [], 0, rfl, Nat.zero_le _, Nat.zero_le _, by simp⟩
    · intro o ho
      obtain ⟨out, req', qc', rfl, h1, h2, h3⟩ :=
        loop_supp hh hsupp hAns (trialsV n N b u) 0 (2 * PL.eval s) [] 0 (by omega) (by omega) (by omega) o ho
      refine ⟨out, req', qc', rfl, ?_, ?_, ?_⟩
      · rw [cQv_eval]
        refine le_trans h1 ?_
        rw [Nat.zero_add]
        refine Nat.mul_le_mul hLb (Nat.add_le_add (Nat.pow_le_pow_left ?_ 3) hQA)
        have := len_encNat_le N; omega
      · rw [← hspec]; simpa using h2
      · intro H hH
        rcases h3 H hH with h | h
        · simp at h
        · exact h
end
end ZLIPPadding.Padding.ZL
end
section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL
namespace LBS
open ZLIPPadding.Padding
noncomputable section
open Classical
theorem frame_eq (w : Bits) : frame w = Turing.MultiTapeTM.frame w := rfl
theorem unframe_frame_app (w p : Bits) : unframe (frame w ++ p) = some (w, p) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [frame, unframe] at ih ⊢; simp [ih]
theorem parseOut_emit (ev : Ev) (st : List Bits) (p : Bits) :
    parseOut (emit ev st p) = (ev, encBlobs st, p) := by
  cases ev <;> simp [emit, tagOf, parseOut, unframe_frame_app, evOf]
theorem decBlobs_encBlobs (l : List Bits) : decBlobs (encBlobs l) = l := by
  induction l with
  | nil => simp [decBlobs, encBlobs]
  | cons a l ih =>
    simp only [decBlobs, encBlobs, List.flatMap_cons] at ih ⊢
    rw [frame_eq, Turing.MultiTapeTM.frames_frame_append, ih]
theorem mkCtrl_eq (f : List Bits → Bits → Bits) (st : List Bits) (res : Bits) :
    mkCtrl f (frame (encBlobs st) ++ res) = f st res := by
  simp only [mkCtrl, frame_eq, Turing.MultiTapeTM.unframe_frame_append,
    Turing.MultiTapeTM.dropFrame_frame_append]
  have : Turing.MultiTapeTM.unframe (frame (encBlobs st) ++ res) = encBlobs st := by
    rw [frame_eq]; exact Turing.MultiTapeTM.unframe_frame_append _ _
  have h2 : Turing.MultiTapeTM.dropFrame (frame (encBlobs st) ++ res) = res := by
    rw [frame_eq]; exact Turing.MultiTapeTM.dropFrame_frame_append _ _
  rw [decBlobs_encBlobs]
theorem x0_eq (w : Bits) : false :: w = frame (encBlobs []) ++ w := rfl
section run
variable (ctrl : Bits → Bits) (R D : Program) (fR fD : Bits → ℕ) (A : Oracle)
def outRun (e : ℕ) (x : Bits) : PMF (Option Bits) :=
  (absRun ctrl R D fR fD A e x [] 0).map (Option.map Prod.fst)
def stepRun (cont : Bits → PMF (Option Bits)) (y : Bits) : PMF (Option Bits) :=
  match parseOut y with
  | (.halt, _, p) => PMF.pure (some p)
  | (.bad, _, _) => PMF.pure (some [])
  | (.query, st, p) =>
      match decGram p with
      | none => cont (frame st)
      | some H => (A H.1 H.2).bind fun q => cont (frame st ++ encVec q)
  | (.callR, st, p) => (lawOf R (fR p) p).bind fun o =>
      match o with
      | none => PMF.pure none
      | some w => cont (frame st ++ w)
  | (.callD, st, p) => (lawOf D (fD p) p).bind fun o =>
      match o with
      | none => PMF.pure none
      | some w => cont (frame st ++ w)
  | (.coin, st, _) => (PMF.bernoulli (1/2) (by norm_num)).bind fun b => cont (frame st ++ [b])
  | (.unary, st, p) => cont (frame st ++ List.replicate (binVal p) true)
theorem absRun_succ_fst (e : ℕ)
    (ih : ∀ x req qc, (absRun ctrl R D fR fD A e x req qc).map (Option.map Prod.fst) =
      outRun ctrl R D fR fD A e x) (x : Bits) (req : Req) (qc : ℕ) :
    (absRun ctrl R D fR fD A (e + 1) x req qc).map (Option.map Prod.fst) =
      stepRun R D fR fD A (outRun ctrl R D fR fD A e) (ctrl x) := by
  rcases h : parseOut (ctrl x) with ⟨ev, st, p⟩
  cases ev
  · simp only [absRun, stepRun, h, PMF.pure_map, Option.map_some]
  · simp only [absRun, stepRun, h]
    cases decGram p with
    | none => simp only; rw [ih]
    | some H => simp only; rw [PMF.map_bind]; congr 1; funext q; rw [ih]
  · simp only [absRun, stepRun, h]
    rw [PMF.map_bind]; congr 1; funext o; cases o
    · simp [PMF.pure_map]
    · simp only; rw [ih]
  · simp only [absRun, stepRun, h]
    rw [PMF.map_bind]; congr 1; funext o; cases o
    · simp [PMF.pure_map]
    · simp only; rw [ih]
  · simp only [absRun, stepRun, h]
    rw [PMF.map_bind]; congr 1; funext q; rw [ih]
  · simp only [absRun, stepRun, h]; rw [ih]
  · simp only [absRun, stepRun, h, PMF.pure_map, Option.map_some]
theorem absRun_map_fst (e : ℕ) : ∀ (x : Bits) (req : Req) (qc : ℕ),
    (absRun ctrl R D fR fD A e x req qc).map (Option.map Prod.fst) = outRun ctrl R D fR fD A e x := by
  induction e with
  | zero => intro x req qc; simp [outRun, absRun]
  | succ e ih =>
    intro x req qc
    rw [absRun_succ_fst ctrl R D fR fD A e ih, outRun, absRun_succ_fst ctrl R D fR fD A e ih]
theorem outRun_succ (e : ℕ) (x : Bits) :
    outRun ctrl R D fR fD A (e + 1) x = stepRun R D fR fD A (outRun ctrl R D fR fD A e) (ctrl x) := by
  rw [outRun, absRun_succ_fst ctrl R D fR fD A e (absRun_map_fst ctrl R D fR fD A e)]
theorem outRun_zero (x : Bits) : outRun ctrl R D fR fD A 0 x = PMF.pure none := by
  rw [outRun, absRun, PMF.pure_map]; rfl
end run
end
end LBS
end ZLIPPadding.Padding.ZL
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL
namespace LBS
open ZLIPPadding.Padding
noncomputable section
open Classical
theorem readNat_some_eq {w r : Bits} {k : ℕ} (h : readNat w = some (k, r)) : w = encNat k ++ r := by
  unfold readNat at h
  simp only at h
  split_ifs at h with h1 h2 <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  rw [h2, List.take_append_drop]
theorem readInt_some_eq {w r : Bits} {z : ℤ} (h : readInt w = some (z, r)) : w = encInt z ++ r := by
  cases w with
  | nil => simp [readInt] at h
  | cons s w =>
    simp only [readInt] at h
    rcases hn : readNat w with _ | ⟨a, r'⟩
    · simp [hn] at h
    · simp only [hn, Option.bind_eq_bind, Option.bind_some] at h
      have hw := readNat_some_eq hn
      subst hw
      cases s
      · simp at h; obtain ⟨rfl, rfl⟩ := h; simp [encInt]
      · by_cases ha : a = 0
        · simp [ha] at h
        · have ha' : 0 < a := Nat.pos_of_ne_zero ha
          simp [ha] at h; obtain ⟨rfl, rfl⟩ := h; simp [encInt, ha']
theorem readIntsAux_some_eq : ∀ (k : ℕ) (w : Bits) (zs : List ℤ),
    readIntsAux k w = some zs → encInts zs = w := by
  intro k
  induction k with
  | zero =>
    intro w zs h
    simp only [readIntsAux] at h
    by_cases h1 : w = [] <;> simp [h1] at h
    subst h; simp [encInts, h1]
  | succ k ih =>
    intro w zs h
    simp only [readIntsAux] at h
    by_cases h1 : w = []
    · simp [h1] at h; subst h; simp [encInts, h1]
    · simp only [h1, if_false] at h
      rcases hr : readInt w with _ | ⟨z, r⟩
      · simp [hr] at h
      · simp only [hr, Option.bind_eq_bind, Option.bind_some] at h
        rcases hz : readIntsAux k r with _ | zs'
        · simp [hz] at h
        · simp only [hz, Option.bind_some, Option.pure_def, Option.some.injEq] at h
          subst h
          rw [readInt_some_eq hr, ← ih r zs' hz]
          simp [encInts]
theorem readInts_some_eq {w : Bits} {zs : List ℤ} (h : readInts w = some zs) : encInts zs = w :=
  readIntsAux_some_eq _ _ _ h
theorem encInts_append (a c : List ℤ) : encInts (a ++ c) = encInts a ++ encInts c := by
  simp [encInts]
theorem encInts_cons (z : ℤ) (c : List ℤ) : encInts (z :: c) = encInt z ++ encInts c := by
  simp [encInts]
theorem length_encNat (k : ℕ) : (encNat k).length = 2 * k.bits.length + 1 := by
  simp [encNat]; omega
theorem bits_length_le (k : ℕ) : k.bits.length ≤ k := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.2 (Nat.lt_two_pow_self)
theorem length_encNat_le (k : ℕ) : (encNat k).length ≤ 2 * k + 1 := by
  rw [length_encNat]; have := bits_length_le k; omega
theorem length_encInt (z : ℤ) : (encInt z).length = 2 * z.natAbs.bits.length + 2 := by
  simp [encInt, length_encNat]
theorem natAbs_lt_of_encInt {z : ℤ} {L : ℕ} (h : (encInt z).length ≤ L) : z.natAbs < 2 ^ L := by
  rw [length_encInt] at h
  have h1 : z.natAbs < 2 ^ z.natAbs.size := Nat.lt_size_self _
  rw [← Nat.size_eq_bits_len] at h1
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
theorem encInt_le_of_lt {z : ℤ} {L : ℕ} (h : z.natAbs < 2 ^ L) : (encInt z).length ≤ 2 * L + 2 := by
  rw [length_encInt, Nat.size_eq_bits_len]
  have := Nat.size_le.2 h
  omega
theorem two_le_encInt (z : ℤ) : 2 ≤ (encInt z).length := by rw [length_encInt]; omega
theorem length_encInts (zs : List ℤ) : (encInts zs).length = (zs.map fun z => (encInt z).length).sum := by
  induction zs with
  | nil => simp [encInts]
  | cons z zs ih => rw [encInts_cons, List.length_append, ih]; simp
theorem encInts_le {zs : List ℤ} {B : ℕ} (h : ∀ z ∈ zs, (encInt z).length ≤ B) :
    (encInts zs).length ≤ zs.length * B := by
  rw [length_encInts]
  have := List.sum_le_card_nsmul (zs.map fun z => (encInt z).length) B (by simpa using h)
  simpa using this
theorem encInt_le_encInts {zs : List ℤ} {z : ℤ} (h : z ∈ zs) : (encInt z).length ≤ (encInts zs).length := by
  rw [length_encInts]
  exact List.single_le_sum (by simp) _ (List.mem_map.2 ⟨z, h, rfl⟩)
theorem length_le_encInts (zs : List ℤ) : 2 * zs.length ≤ (encInts zs).length := by
  induction zs with
  | nil => simp [encInts]
  | cons z zs ih => rw [encInts_cons, List.length_append]; have := two_le_encInt z; simp; omega
theorem encInt_getD_le (zs : List ℤ) (i : ℕ) :
    (encInt (zs.getD i 0)).length ≤ max 2 (encInts zs).length := by
  rcases Nat.lt_or_ge i zs.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact le_trans (encInt_le_encInts (List.getElem_mem h)) (le_max_right _ _)
  · rw [List.getD_eq_default _ _ h]; simp [encInt, encNat]
theorem natAbs_getD_lt (zs : List ℤ) (i : ℕ) : (zs.getD i 0).natAbs < 2 ^ (encInts zs).length := by
  rcases Nat.lt_or_ge i zs.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact natAbs_lt_of_encInt (encInt_le_encInts (List.getElem_mem h))
  · rw [List.getD_eq_default _ _ h]; simp
theorem decRandomL_eq {N : ℕ} {w : Bits} {Hl Ul : List ℤ} (h : decRandomL N w = some (Hl, Ul)) :
    encInts Hl ++ encInts Ul = w ∧ Hl.length = N * N ∧ Ul.length = N * N := by
  unfold decRandomL at h
  rcases hr : readInts w with _ | z
  · simp [hr] at h
  · simp only [hr] at h
    split_ifs at h with h1
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, ?_, ?_⟩
      · rw [← encInts_append, List.take_append_drop, readInts_some_eq hr]
      · rw [List.length_take, h1]; exact Nat.min_eq_left (by nlinarith)
      · rw [List.length_drop, h1]; exact Nat.sub_eq_of_eq_add (by ring)
theorem decVecL_eq {N : ℕ} {w : Bits} {q : List ℤ} (h : decVecL N w = some q) :
    encInts q = w ∧ q.length = N := by
  unfold decVecL at h
  rcases hr : readInts w with _ | z
  · simp [hr] at h
  · simp only [hr] at h
    by_cases h1 : z.length = N <;> simp [h1] at h
    subst h; exact ⟨readInts_some_eq hr, h1⟩
theorem encBlobs_append (l l' : List Bits) : encBlobs (l ++ l') = encBlobs l ++ encBlobs l' := by
  simp [encBlobs]
theorem encBlobs_single (w : Bits) : encBlobs [w] = frame w := by simp [encBlobs]
theorem length_frame (w : Bits) : (frame w).length = 2 * w.length + 1 := by
  rw [frame_eq]; exact Turing.MultiTapeTM.length_frame w
theorem length_encBlobs (l : List Bits) : (encBlobs l).length = (l.map fun w => 2 * w.length + 1).sum := by
  induction l with
  | nil => simp [encBlobs]
  | cons a l ih =>
    simp only [encBlobs, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih, length_frame]; simp
theorem length_encBlobs_le {l : List Bits} {B : ℕ} (h : ∀ w ∈ l, w.length ≤ B) :
    (encBlobs l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encBlobs]
  have := List.sum_le_card_nsmul (l.map fun w => 2 * w.length + 1) (2 * B + 1)
    (by simp only [List.mem_map]; rintro _ ⟨w, hw, rfl⟩; have := h w hw; omega)
  simpa using this
theorem gB_setBS (st : List Bits) (ph : ℕ) (upd : List (ℕ × Bits)) (i : ℕ) (hi : i < 11) :
    gB (setBS st ph upd) i =
      if i = 0 then unaryB ph else ((upd.find? fun e => e.1 = i).map Prod.snd).getD (gB st i) := by
  simp [gB, setBS, List.getD_eq_getElem?_getD, hi]
theorem gB_setBS_ge (st : List Bits) (ph : ℕ) (upd : List (ℕ × Bits)) (i : ℕ) (hi : 11 ≤ i) :
    gB (setBS st ph upd) i = [] := by
  simp [gB, setBS, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none (by simp; omega)]; rfl
theorem length_setBS (st : List Bits) (ph : ℕ) (upd : List (ℕ × Bits)) : (setBS st ph upd).length = 11 := by
  simp [setBS]
theorem gB_mem_or {l : List Bits} {i : ℕ} : gB l i = [] ∨ gB l i ∈ l := by
  unfold gB
  rcases Nat.lt_or_ge i l.length with h | h
  · right; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
  · left; rw [List.getD_eq_default _ _ h]
theorem decOptL_encOptL (o : Option (List ℤ)) : decOptL (encOptL o) = o := by
  cases o with
  | none => rfl
  | some v => simp [encOptL, decOptL, readInts_encInts]
theorem decBlobs_results (rs : List (Option (List ℤ))) :
    (decBlobs (encBlobs (rs.map encOptL))).map decOptL = rs := by
  rw [decBlobs_encBlobs, List.map_map]
  conv_rhs => rw [← List.map_id rs]
  exact List.map_congr_left fun o _ => decOptL_encOptL o
theorem results_snoc (rs : List (Option (List ℤ))) (o : Option (List ℤ)) :
    encBlobs (rs.map encOptL) ++ frame (encOptL o) = encBlobs ((rs ++ [o]).map encOptL) := by
  rw [List.map_append, encBlobs_append]; simp [encBlobs]
theorem flat_get {n : ℕ} : ∀ (m : ℕ) (f : Fin m → Fin n → ℤ) (i : Fin m) (j : Fin n),
    (List.ofFn fun i => List.ofFn (f i)).flatten[n * i.val + j.val]? = some (f i j) := by
  intro m
  induction m with
  | zero => intro f i; exact i.elim0
  | succ m ih =>
    intro f i j
    rw [List.ofFn_succ, List.flatten_cons]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · rw [List.getElem?_append_left (by simp)]; simp
    · have h1 : (List.ofFn (f 0)).length ≤ n * (i'.succ).val + j.val := by
        simp [Fin.val_succ]; nlinarith
      rw [List.getElem?_append_right h1]
      have : n * i'.succ.val + j.val - (List.ofFn (f 0)).length = n * i'.val + j.val := by
        simp only [Fin.val_succ, List.length_ofFn]; exact Nat.sub_eq_of_eq_add (by ring)
      rw [this]; exact ih (fun i => f i.succ) i' j
theorem matFromList_matEntries {n : ℕ} (A : ZMat n) : matFromList n (matEntries A) = A := by
  ext i j
  simp only [matFromList, matEntries]
  rw [flat_get n (fun i j => A i j) i j]; rfl
theorem length_matEntries {n : ℕ} (A : ZMat n) : (matEntries A).length = n * n := by
  simp [matEntries, List.length_flatten, Function.comp_def, List.ofFn_const, List.sum_replicate]
theorem decMat_encMat {n : ℕ} (A : ZMat n) : decMat n (encInts (matEntries A)) = some A := by
  simp [decMat, readInts_encInts, length_matEntries, matFromList_matEntries]
theorem vecFromList_ofFn {n : ℕ} (v : ZVec n) : vecFromList n (List.ofFn v) = v := by
  funext i; simp [vecFromList, List.getD_eq_getElem?_getD]
theorem vecFromList_vecEntries {n : ℕ} (v : ZVec n) : vecFromList n (vecEntries v) = v :=
  vecFromList_ofFn v
theorem decVec_encInts {n : ℕ} (v : ZVec n) : decVec n (encInts (vecEntries v)) = some v := by
  simp [decVec, readInts_encInts, vecEntries, vecFromList_ofFn]
theorem readInts_nil : readInts [] = some [] := by simp [readInts, readIntsAux]
theorem decMat_nil {n : ℕ} (hn : 0 < n) : decMat n [] = none := by
  simp [decMat, readInts_nil]; nlinarith
theorem decVec_nil {n : ℕ} (hn : 0 < n) : decVec n [] = none := by
  simp [decVec, readInts_nil]; omega
theorem binVal_append_single (cs : Bits) (c : Bool) :
    binVal (cs ++ [c]) = binVal cs + 2 ^ cs.length * (if c then 1 else 0) := by
  induction cs with
  | nil => simp [binVal]
  | cons a cs ih =>
    simp only [binVal, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih]; split_ifs <;> simp [pow_succ] <;> ring
theorem binVal_nil : binVal [] = 0 := rfl
theorem binVal_bits (k : ℕ) : binVal k.bits = k := by
  induction k using Nat.binaryRec with
  | zero => simp [binVal]
  | bit c k ih =>
    rcases Nat.eq_zero_or_pos (Nat.bit c k) with h | h
    · rw [h]; simp [binVal]
    · rw [Nat.bits_append_bit _ _ (fun hk => by subst hk; cases c <;> simp_all)]
      simp only [binVal, List.foldr_cons] at ih ⊢
      rw [ih]; cases c <;> simp [Nat.bit] <;> ring
theorem binVal_lt (cs : Bits) : binVal cs < 2 ^ cs.length := by
  induction cs with
  | nil => simp [binVal]
  | cons a cs ih => simp only [binVal, List.foldr_cons, List.length_cons] at ih ⊢; rw [pow_succ]; split <;> omega
end
end LBS
end ZLIPPadding.Padding.ZL
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL
namespace LBS
open ZLIPPadding.Padding
noncomputable section
open Classical
section gen
variable (ctrl : Bits → Bits) (R D : Program) (fR fD : Bits → ℕ) (A : Oracle)
def YL (T : ℕ) (y : Bits) (L : PMF (Option Bits)) : Prop :=
  ∀ e, T ≤ e → stepRun R D fR fD A (outRun ctrl R D fR fD A e) y = L
variable {ctrl R D fR fD A}
theorem YL.mono {T T' : ℕ} {y : Bits} {L : PMF (Option Bits)} (h : YL ctrl R D fR fD A T y L)
    (hT : T ≤ T') : YL ctrl R D fR fD A T' y L := fun e he => h e (le_trans hT he)
theorem YL_halt (T : ℕ) (st : List Bits) (p : Bits) :
    YL ctrl R D fR fD A T (emit .halt st p) (PMF.pure (some p)) := by
  intro e _; simp [stepRun, parseOut_emit]
theorem outRun_of_YL {T : ℕ} {x y : Bits} {L : PMF (Option Bits)} (hx : ctrl x = y)
    (h : YL ctrl R D fR fD A T y L) : ∀ e, T + 1 ≤ e → outRun ctrl R D fR fD A e x = L := by
  intro e he
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [outRun_succ, hx]; exact h e' (by omega)
theorem YL_callR {T : ℕ} {st : List Bits} {p : Bits} {K : Option Bits → PMF (Option Bits)}
    (h : ∀ o ∈ (lawOf R (fR p) p).support, ∃ w, o = some w ∧
      YL ctrl R D fR fD A T (ctrl (frame (encBlobs st) ++ w)) (K o)) :
    YL ctrl R D fR fD A (T + 1) (emit .callR st p) ((lawOf R (fR p) p).bind K) := by
  intro e he
  simp only [stepRun, parseOut_emit]
  apply pmf_bind_congr
  intro o ho
  obtain ⟨w, rfl, hw⟩ := h o ho
  exact outRun_of_YL rfl hw e he
theorem YL_callD {T : ℕ} {st : List Bits} {p : Bits} {K : Option Bits → PMF (Option Bits)}
    (h : ∀ o ∈ (lawOf D (fD p) p).support, ∃ w, o = some w ∧
      YL ctrl R D fR fD A T (ctrl (frame (encBlobs st) ++ w)) (K o)) :
    YL ctrl R D fR fD A (T + 1) (emit .callD st p) ((lawOf D (fD p) p).bind K) := by
  intro e he
  simp only [stepRun, parseOut_emit]
  apply pmf_bind_congr
  intro o ho
  obtain ⟨w, rfl, hw⟩ := h o ho
  exact outRun_of_YL rfl hw e he
theorem YL_query {T : ℕ} {st : List Bits} {p : Bits} {H : Σ n : ℕ, ZMat n}
    (hH : decGram p = some H) {K : ZVec H.1 → PMF (Option Bits)}
    (h : ∀ q ∈ (A H.1 H.2).support,
      YL ctrl R D fR fD A T (ctrl (frame (encBlobs st) ++ encVec q)) (K q)) :
    YL ctrl R D fR fD A (T + 1) (emit .query st p) ((A H.1 H.2).bind K) := by
  intro e he
  simp only [stepRun, parseOut_emit, hH]
  apply pmf_bind_congr
  intro q hq
  exact outRun_of_YL rfl (h q hq) e he
theorem YL_coin {T : ℕ} {st : List Bits} {p : Bits} {K : Bool → PMF (Option Bits)}
    (h : ∀ c, YL ctrl R D fR fD A T (ctrl (frame (encBlobs st) ++ [c])) (K c)) :
    YL ctrl R D fR fD A (T + 1) (emit .coin st p)
      ((PMF.bernoulli (1/2) (by norm_num)).bind K) := by
  intro e he
  simp only [stepRun, parseOut_emit]
  congr 1; funext c
  exact outRun_of_YL rfl (h c) e he
theorem YL_unary {T : ℕ} {st : List Bits} {p : Bits} {L : PMF (Option Bits)}
    (h : YL ctrl R D fR fD A T (ctrl (frame (encBlobs st) ++ List.replicate (binVal p) true)) L) :
    YL ctrl R D fR fD A (T + 1) (emit .unary st p) L := by
  intro e he
  simp only [stepRun, parseOut_emit]
  exact outRun_of_YL rfl h e he
variable (ctrl R D fR fD A)
def GoodY (S F Q N : ℕ) (cont : Bits → Prop) (y : Bits) : Prop :=
  y.length ≤ S ∧
    match parseOut y with
    | (.halt, _, _) => True
    | (.bad, _, _) => True
    | (.query, st, p) => ∃ H, decGram p = some H ∧ H.1 = N ∧ ValidGram H.2 ∧
        ∀ q, A H.1 H.2 q ≠ 0 → (p.length + 1) ^ 3 + (encVec q).length ≤ Q ∧ cont (frame st ++ encVec q)
    | (.callR, st, p) => fR p ≤ F ∧ ∀ o ∈ (lawOf R (fR p) p).support, ∃ w, o = some w ∧ cont (frame st ++ w)
    | (.callD, st, p) => fD p ≤ F ∧ ∀ o ∈ (lawOf D (fD p) p).support, ∃ w, o = some w ∧ cont (frame st ++ w)
    | (.coin, st, _) => ∀ c, cont (frame st ++ [c])
    | (.unary, st, p) => binVal p ≤ S ∧ cont (frame st ++ List.replicate (binVal p) true)
def Good (S F Q N : ℕ) : ℕ → Bits → Prop
  | 0, _ => False
  | e + 1, x => x.length ≤ S ∧ GoodY R D fR fD A S F Q N (Good S F Q N e) (ctrl x)
def GY (S F Q N T : ℕ) (y : Bits) : Prop :=
  ∀ e, T ≤ e → GoodY R D fR fD A S F Q N (Good ctrl R D fR fD A S F Q N e) y
variable {ctrl R D fR fD A}
variable {S F Q N : ℕ}
theorem GY.mono {T T' : ℕ} {y : Bits} (h : GY ctrl R D fR fD A S F Q N T y) (hT : T ≤ T') :
    GY ctrl R D fR fD A S F Q N T' y := fun e he => h e (le_trans hT he)
theorem Good_of_GY {T : ℕ} {x y : Bits} (hx : ctrl x = y) (hxs : x.length ≤ S)
    (h : GY ctrl R D fR fD A S F Q N T y) : ∀ e, T + 1 ≤ e → Good ctrl R D fR fD A S F Q N e x := by
  intro e he
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  refine ⟨hxs, ?_⟩
  rw [hx]; exact h e' (by omega)
theorem GY_halt (T : ℕ) (st : List Bits) (p : Bits) (hs : (emit .halt st p).length ≤ S) :
    GY ctrl R D fR fD A S F Q N T (emit .halt st p) := by
  intro e _; refine ⟨hs, ?_⟩; simp [parseOut_emit]
theorem GY_callR {T : ℕ} {st : List Bits} {p : Bits} (hs : (emit .callR st p).length ≤ S)
    (hF : fR p ≤ F)
    (h : ∀ o ∈ (lawOf R (fR p) p).support, ∃ w, o = some w ∧
      (frame (encBlobs st) ++ w).length ≤ S ∧
      GY ctrl R D fR fD A S F Q N T (ctrl (frame (encBlobs st) ++ w))) :
    GY ctrl R D fR fD A S F Q N (T + 1) (emit .callR st p) := by
  intro e he
  refine ⟨hs, ?_⟩
  simp only [parseOut_emit]
  refine ⟨hF, fun o ho => ?_⟩
  obtain ⟨w, rfl, hw1, hw2⟩ := h o ho
  exact ⟨w, rfl, Good_of_GY rfl hw1 hw2 e he⟩
theorem GY_callD {T : ℕ} {st : List Bits} {p : Bits} (hs : (emit .callD st p).length ≤ S)
    (hF : fD p ≤ F)
    (h : ∀ o ∈ (lawOf D (fD p) p).support, ∃ w, o = some w ∧
      (frame (encBlobs st) ++ w).length ≤ S ∧
      GY ctrl R D fR fD A S F Q N T (ctrl (frame (encBlobs st) ++ w))) :
    GY ctrl R D fR fD A S F Q N (T + 1) (emit .callD st p) := by
  intro e he
  refine ⟨hs, ?_⟩
  simp only [parseOut_emit]
  refine ⟨hF, fun o ho => ?_⟩
  obtain ⟨w, rfl, hw1, hw2⟩ := h o ho
  exact ⟨w, rfl, Good_of_GY rfl hw1 hw2 e he⟩
theorem GY_query {T : ℕ} {st : List Bits} {p : Bits} (hs : (emit .query st p).length ≤ S)
    {H : Σ n : ℕ, ZMat n} (hH : decGram p = some H) (hN : H.1 = N) (hV : ValidGram H.2)
    (h : ∀ q, A H.1 H.2 q ≠ 0 → (p.length + 1) ^ 3 + (encVec q).length ≤ Q ∧
      (frame (encBlobs st) ++ encVec q).length ≤ S ∧
      GY ctrl R D fR fD A S F Q N T (ctrl (frame (encBlobs st) ++ encVec q))) :
    GY ctrl R D fR fD A S F Q N (T + 1) (emit .query st p) := by
  intro e he
  refine ⟨hs, ?_⟩
  simp only [parseOut_emit]
  refine ⟨H, hH, hN, hV, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h q hq
  exact ⟨h1, Good_of_GY rfl h2 h3 e he⟩
theorem GY_coin {T : ℕ} {st : List Bits} {p : Bits} (hs : (emit .coin st p).length ≤ S)
    (h : ∀ c, (frame (encBlobs st) ++ [c]).length ≤ S ∧
      GY ctrl R D fR fD A S F Q N T (ctrl (frame (encBlobs st) ++ [c]))) :
    GY ctrl R D fR fD A S F Q N (T + 1) (emit .coin st p) := by
  intro e he
  refine ⟨hs, ?_⟩
  simp only [parseOut_emit]
  intro c
  exact Good_of_GY rfl (h c).1 (h c).2 e he
theorem GY_unary {T : ℕ} {st : List Bits} {p : Bits} (hs : (emit .unary st p).length ≤ S)
    (hb : binVal p ≤ S)
    (h1 : (frame (encBlobs st) ++ List.replicate (binVal p) true).length ≤ S)
    (h : GY ctrl R D fR fD A S F Q N T (ctrl (frame (encBlobs st) ++ List.replicate (binVal p) true))) :
    GY ctrl R D fR fD A S F Q N (T + 1) (emit .unary st p) := by
  intro e he
  refine ⟨hs, ?_⟩
  simp only [parseOut_emit]
  exact ⟨hb, Good_of_GY rfl h1 h e he⟩
theorem elOK_of_Good : ∀ (e : ℕ) (x : Bits), Good ctrl R D fR fD A S F Q N e x →
    ElOK ctrl R D fR fD A S F e x := by
  intro e
  induction e with
  | zero => intro x h; exact h.elim
  | succ e ih =>
    intro x ⟨hx, hy, h⟩
    refine ⟨hx, hy, ?_⟩
    rcases hp : parseOut (ctrl x) with ⟨ev, st, p⟩
    rw [hp] at h
    cases ev
    · trivial
    · dsimp only at h ⊢
      obtain ⟨H, hH, -, -, hq⟩ := h
      refine ⟨fun h0 => ?_, fun H' hH' q hq' => ?_⟩
      · rw [hH] at h0; cases h0
      · rw [hH] at hH'; obtain rfl := Option.some.inj hH'; exact ih _ (hq q hq').2
    · obtain ⟨hF, ho⟩ := h
      exact ⟨hF, fun o hmem => by obtain ⟨w, rfl, hw⟩ := ho o hmem; exact ⟨w, rfl, ih _ hw⟩⟩
    · obtain ⟨hF, ho⟩ := h
      exact ⟨hF, fun o hmem => by obtain ⟨w, rfl, hw⟩ := ho o hmem; exact ⟨w, rfl, ih _ hw⟩⟩
    · exact fun c => ih _ (h c)
    · exact ⟨h.1, ih _ h.2⟩
    · trivial
theorem support_of_Good : ∀ (e : ℕ) (x : Bits) (req : Req) (qc : ℕ),
    Good ctrl R D fR fD A S F Q N e x → (∀ H ∈ req, H.1 = N ∧ ValidGram H.2) →
    ∀ o ∈ (absRun ctrl R D fR fD A e x req qc).support, ∃ out req' qc', o = some (out, req', qc') ∧
      qc' ≤ qc + e * Q ∧ ∀ H ∈ req', H.1 = N ∧ ValidGram H.2 := by
  intro e
  induction e with
  | zero => intro x req qc h; exact h.elim
  | succ e ih =>
    intro x req qc ⟨hx, hy, h⟩ hreq o ho
    rcases hp : parseOut (ctrl x) with ⟨ev, st, p⟩
    rw [hp] at h
    cases ev
    · simp only [absRun, hp, PMF.support_pure, Set.mem_singleton_iff] at ho
      exact ⟨_, _, _, ho, by nlinarith, hreq⟩
    · obtain ⟨H, hH, hN, hV, hq⟩ := h
      simp only [absRun, hp, hH, PMF.mem_support_bind_iff] at ho
      obtain ⟨q, hq1, ho⟩ := ho
      have hq1' : A H.1 H.2 q ≠ 0 := (PMF.mem_support_iff _ _).1 hq1
      obtain ⟨out, req', qc', rfl, hqc, hr⟩ := ih _ _ _ (hq q hq1').2
        (by intro H' hH'; simp at hH'; rcases hH' with rfl | hH'; exact ⟨hN, hV⟩; exact hreq H' hH') _ ho
      refine ⟨out, req', qc', rfl, ?_, hr⟩
      have := (hq q hq1').1
      nlinarith
    · obtain ⟨hF, hw⟩ := h
      simp only [absRun, hp, PMF.mem_support_bind_iff] at ho
      obtain ⟨o', ho', ho⟩ := ho
      obtain ⟨w, rfl, hgood⟩ := hw o' ho'
      obtain ⟨out, req', qc', rfl, hqc, hr⟩ := ih _ _ _ hgood hreq _ ho
      exact ⟨out, req', qc', rfl, by nlinarith, hr⟩
    · obtain ⟨hF, hw⟩ := h
      simp only [absRun, hp, PMF.mem_support_bind_iff] at ho
      obtain ⟨o', ho', ho⟩ := ho
      obtain ⟨w, rfl, hgood⟩ := hw o' ho'
      obtain ⟨out, req', qc', rfl, hqc, hr⟩ := ih _ _ _ hgood hreq _ ho
      exact ⟨out, req', qc', rfl, by nlinarith, hr⟩
    · simp only [absRun, hp, PMF.mem_support_bind_iff] at ho
      obtain ⟨c, -, ho⟩ := ho
      obtain ⟨out, req', qc', rfl, hqc, hr⟩ := ih _ _ _ (h c) hreq _ ho
      exact ⟨out, req', qc', rfl, by nlinarith, hr⟩
    · simp only [absRun, hp] at ho
      obtain ⟨out, req', qc', rfl, hqc, hr⟩ := ih _ _ _ h.2 hreq _ ho
      exact ⟨out, req', qc', rfl, by nlinarith, hr⟩
    · simp only [absRun, hp, PMF.support_pure, Set.mem_singleton_iff] at ho
      exact ⟨_, _, _, ho, by nlinarith, hreq⟩
end gen
end
end LBS
end ZLIPPadding.Padding.ZL
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL
namespace LBS
open ZLIPPadding.Padding
noncomputable section
open Classical
def ctrlBS (sm : Bool) : Bits → Bits := mkCtrl (stepBS sm)
theorem ctrlB_eq : ctrlB = ctrlBS false := rfl
theorem ctrlS_eq : ctrlS = ctrlBS true := rfl
theorem ctrlBS_app (sm : Bool) (st : List Bits) (w : Bits) :
    ctrlBS sm (frame (encBlobs st) ++ w) = stepBS sm st w := mkCtrl_eq _ _ _
theorem length_unaryB (k : ℕ) : (unaryB k).length = k := by simp [unaryB]
section steps
variable {n : ℕ} (G : ZMat n) (N b u : ℕ)
def BaseSt (st : List Bits) : Prop :=
  gB st 1 = encRequest G b u ∧ gB st 2 = unaryB N ∧ gB st 3 = unaryB b ∧ gB st 4 = unaryB u
variable {G N b u}
theorem BaseSt.parse {st : List Bits} (h : BaseSt G N b u st) :
    parseReq (gB st 1) = some (n, b, u, matEntries G) := by
  rw [h.1, parseReq_encRequest]
theorem BaseSt.lenN {st : List Bits} (h : BaseSt G N b u st) : (gB st 2).length = N := by
  rw [h.2.1, length_unaryB]
theorem BaseSt.lenb {st : List Bits} (h : BaseSt G N b u st) : (gB st 3).length = b := by
  rw [h.2.2.1, length_unaryB]
theorem BaseSt.lenu {st : List Bits} (h : BaseSt G N b u st) : (gB st 4).length = u := by
  rw [h.2.2.2, length_unaryB]
theorem gB_setBS_keep (st : List Bits) (ph : ℕ) (upd : List (ℕ × Bits)) (i : ℕ) (hi0 : i ≠ 0)
    (hi : i < 11) (hu : ∀ e ∈ upd, e.1 ≠ i) : gB (setBS st ph upd) i = gB st i := by
  rw [gB_setBS _ _ _ _ hi, if_neg hi0]
  have : upd.find? (fun e => decide (e.1 = i)) = none := by
    rw [List.find?_eq_none]; intro e he; simpa using hu e he
  rw [this]; rfl
theorem BaseSt_setBS {st : List Bits} (h : BaseSt G N b u st) (ph : ℕ) (upd : List (ℕ × Bits))
    (hu : ∀ e ∈ upd, 5 ≤ e.1) : BaseSt G N b u (setBS st ph upd) := by
  have k : ∀ i, 0 < i → i < 5 → gB (setBS st ph upd) i = gB st i := fun i h0 h5 =>
    gB_setBS_keep st ph upd i (by omega) (by omega) (fun e he => by have := hu e he; omega)
  exact ⟨by rw [k 1 (by omega) (by omega)]; exact h.1, by rw [k 2 (by omega) (by omega)]; exact h.2.1,
    by rw [k 3 (by omega) (by omega)]; exact h.2.2.1, by rw [k 4 (by omega) (by omega)]; exact h.2.2.2⟩
theorem gB_setBS_phase (st : List Bits) (ph : ℕ) (upd : List (ℕ × Bits)) :
    gB (setBS st ph upd) 0 = unaryB ph := by
  rw [gB_setBS _ _ _ _ (by omega), if_pos rfl]
theorem gB_setBS_head (st : List Bits) (ph : ℕ) (i : ℕ) (v : Bits) (rest : List (ℕ × Bits))
    (hi0 : i ≠ 0) (hi : i < 11) : gB (setBS st ph ((i, v) :: rest)) i = v := by
  rw [gB_setBS _ _ _ _ hi, if_neg hi0]; simp
theorem gB_setBS_second (st : List Bits) (ph : ℕ) (i j : ℕ) (v w : Bits)
    (hj0 : j ≠ 0) (hj : j < 11) (hij : i ≠ j) : gB (setBS st ph [(i, v), (j, w)]) j = w := by
  rw [gB_setBS _ _ _ _ hj, if_neg hj0]; simp [hij]
variable (sm : Bool)
theorem stepBS_phase (st : List Bits) (res : Bits) (k : ℕ) (h : gB st 0 = unaryB k) :
    stepBS sm st res = stepBS sm [unaryB k] res ∨ True := Or.inr trivial
theorem step0 (w : Bits) (hw : parseReq w = some (n, b, u, matEntries G)) :
    stepBS sm [] w = emit .callD [unaryB 1, w] (encNat n) := by
  simp only [stepBS, gB, List.getD_nil, List.length_nil, hw]
theorem step1 (st : List Bits) (h0 : gB st 0 = unaryB 1) (M : ℕ) :
    stepBS sm st (encNat M) = emit .unary [unaryB 2, gB st 1] M.bits := by
  have h1 : (gB st 0).length = 1 := by rw [h0, length_unaryB]
  have h2 : readNat (encNat M) = some (M, []) := by
    have := readNat_encNat_append M []; rwa [List.append_nil] at this
  unfold stepBS; rw [h1]; simp only [h2]
theorem step2 (st : List Bits) (h0 : gB st 0 = unaryB 2) (h1 : gB st 1 = encRequest G b u)
    (res : Bits) : stepBS sm st res = emit .unary [unaryB 3, gB st 1, res] b.bits := by
  have hl : (gB st 0).length = 2 := by rw [h0, length_unaryB]
  unfold stepBS; rw [hl]; simp only [h1, parseReq_encRequest]
theorem step3 (st : List Bits) (h0 : gB st 0 = unaryB 3) (h1 : gB st 1 = encRequest G b u)
    (res : Bits) : stepBS sm st res = emit .unary [unaryB 4, gB st 1, gB st 2, res] u.bits := by
  have hl : (gB st 0).length = 3 := by rw [h0, length_unaryB]
  unfold stepBS; rw [hl]; simp only [h1, parseReq_encRequest]
theorem step4 (st : List Bits) (h0 : gB st 0 = unaryB 4) (res : Bits) :
    stepBS sm st res = startRound sm [unaryB 4, gB st 1, gB st 2, gB st 3, res, [], []] 0 := by
  have hl : (gB st 0).length = 4 := by rw [h0, length_unaryB]
  unfold stepBS; rw [hl]; rfl
theorem startRound_lt {st : List Bits} (h : BaseSt G N b u st) {j : ℕ} (hj : j < basisRounds n b u) :
    startRound sm st j = emit .callR (setBS st 5 [(5, unaryB j)]) (encRequest G (32 * n) 0) := by
  unfold startRound
  rw [h.parse]; simp only [h.lenb, h.lenu, reqL_self]
  rw [if_neg (by omega)]
theorem startRound_ge {st : List Bits} (h : BaseSt G N b u st) {j : ℕ} (hj : basisRounds n b u ≤ j) :
    startRound sm st j = finishBS sm (setBS st 5 [(5, unaryB j)]) := by
  unfold startRound
  rw [h.parse]; simp only [h.lenb, h.lenu]
  rw [if_pos hj]
theorem step5 (st : List Bits) (h0 : gB st 0 = unaryB 5) (h : BaseSt G N b u st) (w : Bits) :
    stepBS sm st w = match decRandomL n w with
      | none => recordRound sm st none
      | some (H'l, U'l) => startInner sm (setBS st 6 [(7, encInts H'l), (8, encInts U'l)]) 0 := by
  have hl : (gB st 0).length = 5 := by rw [h0, length_unaryB]
  unfold stepBS; rw [hl]; simp only [h.parse]; rfl
theorem recordRound_eq (st : List Bits) (o : Option (List ℤ)) :
    recordRound sm st o =
      startRound sm (setBS st 5 [(6, gB st 6 ++ frame (encOptL o))]) ((gB st 5).length + 1) := rfl
theorem startInner_ge {st : List Bits} (h : BaseSt G N b u st) {t : ℕ}
    (ht : trialsB n N b u ≤ t) : startInner sm st t = recordRound sm st none := by
  unfold startInner
  rw [h.parse]; simp only [h.lenb, h.lenu, h.lenN]; rw [if_pos ht]
theorem startInner_lt {st : List Bits} (h : BaseSt G N b u st) {H' : ZMat n}
    (h7 : gB st 7 = encInts (matEntries H')) {t : ℕ} (ht : t < trialsB n N b u) :
    startInner sm st t =
      emit .callR (setBS st 6 [(9, unaryB t)]) (encRequest (padGram H' N) (8 * N) 0) := by
  unfold startInner
  rw [h.parse]; simp only [h.lenb, h.lenu, h.lenN]; rw [if_neg (by omega)]
  simp only [h7, readInts_encInts, reqL_padL]
theorem step6 (st : List Bits) (h0 : gB st 0 = unaryB 6) (h : BaseSt G N b u st) (w : Bits) :
    stepBS sm st w = match decRandomL N w with
      | none => startInner sm st ((gB st 9).length + 1)
      | some (Hl, Ul) => emit .query (setBS st 7 [(10, encInts Ul)]) (encNat N ++ encInts Hl) := by
  have hl : (gB st 0).length = 6 := by rw [h0, length_unaryB]
  unfold stepBS; rw [hl]; simp only [h.lenN]; rfl
theorem step7 (st : List Bits) (h0 : gB st 0 = unaryB 7) (h : BaseSt G N b u st)
    {H' U' : ZMat n} {U : ZMat N} (h7 : gB st 7 = encInts (matEntries H'))
    (h8 : gB st 8 = encInts (matEntries U')) (h10 : gB st 10 = encInts (matEntries U)) (q : ZVec N) :
    stepBS sm st (encVec q) = match screen H' (project (U.mulVec q)) with
      | some a => recordRound sm st (some (vecEntries (U'.mulVec a)))
      | none => startInner sm st ((gB st 9).length + 1) := by
  have hl : (gB st 0).length = 7 := by rw [h0, length_unaryB]
  unfold stepBS; rw [hl]
  simp only [h.parse, h.lenN, decVecL_encVec, h7, h8, h10, readInts_encInts, mulVecL_spec,
    projectL_spec, screenL_spec]
  cases screen H' (project (U.mulVec q)) with
  | none => rfl
  | some a => simp only [Option.map_some, mulVecL_spec]
end steps
end
end LBS
end ZLIPPadding.Padding.ZL
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL
namespace LBS
open ZLIPPadding.Padding
noncomputable section
open Classical
section yg
variable (ctrl : Bits → Bits) (R D : Program) (fR fD : Bits → ℕ) (A : Oracle) (S F Q N : ℕ)
def YG (T : ℕ) (y : Bits) (L : PMF (Option Bits)) : Prop :=
  YL ctrl R D fR fD A T y L ∧ GY ctrl R D fR fD A S F Q N T y
variable {ctrl R D fR fD A S F Q N}
theorem YG.mono {T T' : ℕ} {y : Bits} {L : PMF (Option Bits)} (h : YG ctrl R D fR fD A S F Q N T y L)
    (hT : T ≤ T') : YG ctrl R D fR fD A S F Q N T' y L := ⟨h.1.mono hT, h.2.mono hT⟩
theorem YG.congr {T : ℕ} {y : Bits} {L L' : PMF (Option Bits)} (h : YG ctrl R D fR fD A S F Q N T y L)
    (hL : L = L') : YG ctrl R D fR fD A S F Q N T y L' := hL ▸ h
theorem YG.congr_y {T : ℕ} {y y' : Bits} {L : PMF (Option Bits)} (h : YG ctrl R D fR fD A S F Q N T y L)
    (hy : y' = y) : YG ctrl R D fR fD A S F Q N T y' L := hy ▸ h
theorem YG_halt (T : ℕ) (st : List Bits) (p : Bits) (hs : (emit .halt st p).length ≤ S) :
    YG ctrl R D fR fD A S F Q N T (emit .halt st p) (PMF.pure (some p)) :=
  ⟨YL_halt T st p, GY_halt T st p hs⟩
theorem YG_callR {T : ℕ} {st : List Bits} {p : Bits} {K : Option Bits → PMF (Option Bits)}
    (hs : (emit .callR st p).length ≤ S) (hF : fR p ≤ F)
    (h : ∀ o ∈ (lawOf R (fR p) p).support, ∃ w, o = some w ∧
      (frame (encBlobs st) ++ w).length ≤ S ∧
      YG ctrl R D fR fD A S F Q N T (ctrl (frame (encBlobs st) ++ w)) (K o)) :
    YG ctrl R D fR fD A S F Q N (T + 1) (emit .callR st p) ((lawOf R (fR p) p).bind K) := by
  refine ⟨YL_callR fun o ho => ?_, GY_callR hs hF fun o ho => ?_⟩
  · obtain ⟨w, rfl, -, h2⟩ := h o ho; exact ⟨w, rfl, h2.1⟩
  · obtain ⟨w, rfl, h1, h2⟩ := h o ho; exact ⟨w, rfl, h1, h2.2⟩
theorem YG_callD {T : ℕ} {st : List Bits} {p : Bits} {K : Option Bits → PMF (Option Bits)}
    (hs : (emit .callD st p).length ≤ S) (hF : fD p ≤ F)
    (h : ∀ o ∈ (lawOf D (fD p) p).support, ∃ w, o = some w ∧
      (frame (encBlobs st) ++ w).length ≤ S ∧
      YG ctrl R D fR fD A S F Q N T (ctrl (frame (encBlobs st) ++ w)) (K o)) :
    YG ctrl R D fR fD A S F Q N (T + 1) (emit .callD st p) ((lawOf D (fD p) p).bind K) := by
  refine ⟨YL_callD fun o ho => ?_, GY_callD hs hF fun o ho => ?_⟩
  · obtain ⟨w, rfl, -, h2⟩ := h o ho; exact ⟨w, rfl, h2.1⟩
  · obtain ⟨w, rfl, h1, h2⟩ := h o ho; exact ⟨w, rfl, h1, h2.2⟩
theorem YG_query {T : ℕ} {st : List Bits} {p : Bits} {H : Σ n : ℕ, ZMat n}
    (hs : (emit .query st p).length ≤ S) (hH : decGram p = some H) (hN : H.1 = N) (hV : ValidGram H.2)
    {K : ZVec H.1 → PMF (Option Bits)}
    (h : ∀ q, A H.1 H.2 q ≠ 0 → (p.length + 1) ^ 3 + (encVec q).length ≤ Q ∧
      (frame (encBlobs st) ++ encVec q).length ≤ S ∧
      YG ctrl R D fR fD A S F Q N T (ctrl (frame (encBlobs st) ++ encVec q)) (K q)) :
    YG ctrl R D fR fD A S F Q N (T + 1) (emit .query st p) ((A H.1 H.2).bind K) := by
  refine ⟨YL_query hH fun q hq => ?_, GY_query hs hH hN hV fun q hq => ?_⟩
  · exact (h q ((PMF.mem_support_iff _ _).1 hq)).2.2.1
  · obtain ⟨h1, h2, h3⟩ := h q hq; exact ⟨h1, h2, h3.2⟩
theorem YG_coin {T : ℕ} {st : List Bits} {p : Bits} {K : Bool → PMF (Option Bits)}
    (hs : (emit .coin st p).length ≤ S)
    (h : ∀ c, (frame (encBlobs st) ++ [c]).length ≤ S ∧
      YG ctrl R D fR fD A S F Q N T (ctrl (frame (encBlobs st) ++ [c])) (K c)) :
    YG ctrl R D fR fD A S F Q N (T + 1) (emit .coin st p)
      ((PMF.bernoulli (1/2) (by norm_num)).bind K) :=
  ⟨YL_coin fun c => (h c).2.1, GY_coin hs fun c => ⟨(h c).1, (h c).2.2⟩⟩
theorem YG_unary {T : ℕ} {st : List Bits} {p : Bits} {L : PMF (Option Bits)}
    (hs : (emit .unary st p).length ≤ S) (hb : binVal p ≤ S)
    (h1 : (frame (encBlobs st) ++ List.replicate (binVal p) true).length ≤ S)
    (h : YG ctrl R D fR fD A S F Q N T (ctrl (frame (encBlobs st) ++ List.replicate (binVal p) true)) L) :
    YG ctrl R D fR fD A S F Q N (T + 1) (emit .unary st p) L :=
  ⟨YL_unary h.1, GY_unary hs hb h1 h.2⟩
end yg
def StOK (W : ℕ) (st : List Bits) : Prop := st.length ≤ 14 ∧ ∀ w ∈ st, w.length ≤ W
theorem StOK.gB {W : ℕ} {st : List Bits} (h : StOK W st) (i : ℕ) : (ZL.gB st i).length ≤ W := by
  rcases gB_mem_or (l := st) (i := i) with h0 | h0
  · rw [h0]; simp
  · exact h.2 _ h0
theorem StOK_setBS {W : ℕ} {st : List Bits} (h : StOK W st) {ph : ℕ} (hph : ph ≤ W)
    {upd : List (ℕ × Bits)} (hu : ∀ e ∈ upd, e.2.length ≤ W) : StOK W (setBS st ph upd) := by
  refine ⟨by rw [length_setBS]; omega, ?_⟩
  intro w hw
  simp only [setBS, List.mem_map, List.mem_range] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  split_ifs
  · rw [length_unaryB]; exact hph
  · rcases hf : upd.find? (fun e => decide (e.1 = i)) with _ | e
    · rw [hf]; exact h.gB i
    · rw [hf]; exact hu e (List.mem_of_find?_eq_some hf)
theorem StOK_lit {W : ℕ} {st : List Bits} (hl : st.length ≤ 14) (h : ∀ w ∈ st, w.length ≤ W) :
    StOK W st := ⟨hl, h⟩
theorem frame_encBlobs_le {W : ℕ} {st : List Bits} (h : StOK W st) :
    (frame (encBlobs st)).length ≤ 56 * W + 29 := by
  rw [length_frame]
  have := length_encBlobs_le h.2
  have h14 := h.1
  have : st.length * (2 * W + 1) ≤ 14 * (2 * W + 1) := Nat.mul_le_mul_right _ h14
  omega
theorem length_tagOf (ev : Ev) : (tagOf ev).length = 3 := by cases ev <;> rfl
theorem emit_le {W S : ℕ} {st : List Bits} (h : StOK W st) {p : Bits} (hp : p.length ≤ W)
    (hS : 60 * W + 40 ≤ S) (ev : Ev) : (emit ev st p).length ≤ S := by
  have := frame_encBlobs_le h
  simp only [emit, List.length_append, length_tagOf]; omega
theorem app_le {W S : ℕ} {st : List Bits} (h : StOK W st) {w : Bits} (hw : w.length ≤ W)
    (hS : 60 * W + 40 ≤ S) : (frame (encBlobs st) ++ w).length ≤ S := by
  have := frame_encBlobs_le h
  simp only [List.length_append]; omega
end
end LBS
end ZLIPPadding.Padding.ZL
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL
namespace LBS
open ZLIPPadding.Padding
noncomputable section
open Classical
abbrev YGB (sm : Bool) (R : RandomizerCode) (D : DimensionCode) (A : Oracle) (S F Q N : ℕ) :=
  YG (ctrlBS sm) R.code D.code (fR R) (fD D) A S F Q N
def idxL (n : ℕ) : PMF (Option ℕ) :=
  (uniformBits ((2 * n - 1).log2 + 1)).map fun j => if j < 2 * n then some j else none
def outAtt (n : ℕ) (Al : List ℤ) : Option ℕ → Option Bits
  | none => some []
  | some j => some (encInts (basisUnitL n Al j))
def AttL (n b : ℕ) (Al : List ℤ) (k : ℕ) : PMF (Option Bits) :=
  (firstSuccess (idxL n) (b - 3 - k)).map (outAtt n Al)
def Gk (n b : ℕ) (Al : List ℤ) (k j : ℕ) : PMF (Option Bits) :=
  if j < 2 * n then PMF.pure (some (encInts (basisUnitL n Al j))) else AttL n b Al (k + 1)
theorem AttL_ge {n b : ℕ} {Al : List ℤ} {k : ℕ} (hk : b - 3 ≤ k) : AttL n b Al k = PMF.pure (some []) := by
  rw [AttL, show b - 3 - k = 0 by omega, firstSuccess, PMF.pure_map]; rfl
theorem AttL_lt {n b : ℕ} {Al : List ℤ} {k : ℕ} (hk : k < b - 3) :
    AttL n b Al k = (uniformBits ((2 * n - 1).log2 + 1)).bind (Gk n b Al k) := by
  rw [AttL, show b - 3 - k = (b - 3 - (k + 1)) + 1 by omega, firstSuccess, idxL, PMF.bind_map,
    PMF.map_bind]
  congr 1; funext j
  simp only [Function.comp_apply, Gk]
  split_ifs with h
  · simp [PMF.pure_map, outAtt]
  · rfl
theorem uniformBits_succ (m : ℕ) : uniformBits (m + 1) = (PMF.bernoulli (1/2) (by norm_num)).bind
    fun bit => (uniformBits m).map fun t => 2 * t + if bit then 1 else 0 := rfl
section att
variable {n : ℕ} {G : ZMat n} {N b u : ℕ} (R : RandomizerCode) (D : DimensionCode) (A : Oracle)
  {S F Q W : ℕ} (Al : List ℤ)
def CoinSt (k : ℕ) (cs : Bits) (st : List Bits) : Prop :=
  BaseSt G N b u st ∧ gB st 0 = unaryB 8 ∧ gB st 11 = encInts Al ∧ gB st 12 = unaryB k ∧
    gB st 13 = cs ∧ st.length = 14 ∧ StOK W st
variable {R D A Al}
theorem startAttempt_ge (sm : Bool) {st : List Bits} (h : BaseSt G N b u st) {k : ℕ} (hk : b - 3 ≤ k) :
    startAttempt sm st Al k = haltWith [] := by
  unfold startAttempt; rw [h.parse]; simp only [h.lenb]; rw [if_pos hk]
theorem startAttempt_lt {st : List Bits} (h : BaseSt G N b u st) {k : ℕ} (hk : k < b - 3) :
    startAttempt true st Al k = emit .coin (setBS st 8 [] ++ [encInts Al, unaryB k, []]) [] := by
  unfold startAttempt; rw [h.parse]; simp only [h.lenb]; rw [if_neg (by omega)]; exact if_pos trivial
theorem step8 (sm : Bool) {st : List Bits} {k : ℕ} {cs : Bits}
    (h : CoinSt (G := G) (N := N) (b := b) (u := u) (W := W) Al k cs st) (c : Bool) :
    stepBS sm st [c] =
      if (cs ++ [c]).length < (2 * n - 1).log2 + 1 then emit .coin (st.take 13 ++ [cs ++ [c]]) []
      else if binVal (cs ++ [c]) < 2 * n then haltWith (encInts (basisUnitL n Al (binVal (cs ++ [c]))))
      else startAttempt sm st Al (k + 1) := by
  obtain ⟨hB, h0, h11, h12, h13, hl, -⟩ := h
  have hl8 : (gB st 0).length = 8 := by rw [h0, length_unaryB]
  unfold stepBS; rw [hl8]
  simp only [hB.parse, h11, readInts_encInts, h12, h13, length_unaryB]
theorem gB_take_app (st : List Bits) (c : Bits) (hl : st.length = 14) (i : ℕ) (hi : i < 13) :
    gB (st.take 13 ++ [c]) i = gB st i := by
  unfold gB
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left
    (by simp; omega), List.getElem?_take_of_lt hi]
theorem gB_take_app13 (st : List Bits) (c : Bits) (hl : st.length = 14) :
    gB (st.take 13 ++ [c]) 13 = c := by
  unfold gB
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hl])]
  simp [hl]
theorem CoinSt_next {st : List Bits} {k : ℕ} {cs c : Bits}
    (h : CoinSt (G := G) (N := N) (b := b) (u := u) (W := W) Al k cs st) (hc : c.length ≤ W) :
    CoinSt (G := G) (N := N) (b := b) (u := u) (W := W) Al k c (st.take 13 ++ [c]) := by
  obtain ⟨hB, h0, h11, h12, h13, hl, hok⟩ := h
  have k' := gB_take_app st c hl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, gB_take_app13 st c hl, by simp; omega, ?_⟩
  · rw [k' 1 (by omega)]; exact hB.1
  · rw [k' 2 (by omega)]; exact hB.2.1
  · rw [k' 3 (by omega)]; exact hB.2.2.1
  · rw [k' 4 (by omega)]; exact hB.2.2.2
  · rw [k' 0 (by omega)]; exact h0
  · rw [k' 11 (by omega)]; exact h11
  · rw [k' 12 (by omega)]; exact h12
  · refine ⟨by simp only [List.length_append, List.length_take, List.length_singleton]; omega,
      fun w hw => ?_⟩
    rcases List.mem_append.1 hw with hw | hw
    · exact hok.2 w (List.mem_of_mem_take hw)
    · simp at hw; rw [hw]; exact hc
theorem coin_loop (hS : 60 * W + 40 ≤ S) (hL : (2 * n - 1).log2 + 1 ≤ W)
    (hBU : ∀ j, (encInts (basisUnitL n Al j)).length ≤ W) {k : ℕ} {Ta : ℕ}
    (hnext : ∀ st, BaseSt G N b u st → StOK W st →
      YGB true R D A S F Q N Ta (startAttempt true st Al (k + 1)) (AttL n b Al (k + 1))) :
    ∀ m (cs : Bits) (st : List Bits), cs.length + m = (2 * n - 1).log2 + 1 → 0 < m →
      CoinSt (G := G) (N := N) (b := b) (u := u) (W := W) Al k cs st →
      YGB true R D A S F Q N (m + Ta) (emit .coin st [])
        ((uniformBits m).bind fun t => Gk n b Al k (binVal cs + 2 ^ cs.length * t)) := by
  intro m
  induction m with
  | zero => intro cs st _ h; omega
  | succ m ih =>
    intro cs st hm _ hst
    have hok := hst.2.2.2.2.2.2
    rw [show m + 1 + Ta = (m + Ta) + 1 by omega, uniformBits_succ, PMF.bind_bind]
    apply YG_coin (emit_le hok (by simp) hS _)
    intro c
    refine ⟨app_le hok (by simp; omega) hS, ?_⟩
    have hlen : (cs ++ [c]).length = cs.length + 1 := by simp
    have hval : ∀ t, binVal cs + 2 ^ cs.length * (2 * t + if c then 1 else 0) =
        binVal (cs ++ [c]) + 2 ^ (cs ++ [c]).length * t := by
      intro t; rw [binVal_append_single, hlen, pow_succ]; ring
    have hlaw : ((uniformBits m).map fun t => 2 * t + if c then 1 else 0).bind
        (fun t => Gk n b Al k (binVal cs + 2 ^ cs.length * t)) =
        (uniformBits m).bind fun t => Gk n b Al k (binVal (cs ++ [c]) + 2 ^ (cs ++ [c]).length * t) := by
      rw [PMF.bind_map]; congr 1; funext t; simp only [Function.comp_apply]; rw [hval]
    apply YG.congr _ hlaw.symm
    apply YG.congr_y _ (by rw [ctrlBS_app, step8 true hst c])
    by_cases hm0 : 0 < m
    · rw [if_pos (by rw [hlen]; omega)]
      exact ih (cs ++ [c]) _ (by rw [hlen]; omega) hm0 (CoinSt_next hst (by rw [hlen]; omega))
    · have hm0' : m = 0 := by omega
      subst hm0'
      rw [if_neg (by rw [hlen]; omega)]
      simp only [uniformBits, PMF.pure_bind, mul_zero, add_zero]
      by_cases hj : binVal (cs ++ [c]) < 2 * n
      · rw [if_pos hj, Gk, if_pos hj]
        exact (YG_halt 0 [] _ (emit_le (StOK_lit (by simp) (by simp)) (hBU _) hS _)).mono (by omega)
      · rw [if_neg hj, Gk, if_neg hj]
        exact (hnext st hst.1 hok).mono (by omega)
theorem att_loop (hS : 60 * W + 40 ≤ S) (hL : (2 * n - 1).log2 + 1 ≤ W)
    (hBU : ∀ j, (encInts (basisUnitL n Al j)).length ≤ W) (hAl : (encInts Al).length ≤ W)
    (hW8 : 8 ≤ W) (hWb : b ≤ W) :
    ∀ m k, b - 3 - k = m → ∀ st, BaseSt G N b u st → StOK W st →
      YGB true R D A S F Q N (m * ((2 * n - 1).log2 + 2)) (startAttempt true st Al k) (AttL n b Al k) := by
  intro m
  induction m with
  | zero =>
    intro k hk st hB hok
    rw [startAttempt_ge true hB (by omega), AttL_ge (by omega)]
    exact YG_halt _ [] [] (emit_le (StOK_lit (by simp) (by simp)) (by simp) hS _)
  | succ m ih =>
    intro k hk st hB hok
    rw [startAttempt_lt hB (by omega), AttL_lt (by omega)]
    have hnext := ih (k + 1) (by omega)
    have hst : CoinSt (G := G) (N := N) (b := b) (u := u) (W := W) Al k []
        (setBS st 8 [] ++ [encInts Al, unaryB k, []]) := by
      have hl11 := length_setBS st 8 []
      have hB' := BaseSt_setBS hB 8 [] (by simp)
      have kk : ∀ i, i < 11 → gB (setBS st 8 [] ++ [encInts Al, unaryB k, []]) i = gB (setBS st 8 []) i := by
        intro i hi; unfold gB
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      have kk2 : ∀ i, 11 ≤ i → gB (setBS st 8 [] ++ [encInts Al, unaryB k, []]) i =
          [encInts Al, unaryB k, []].getD (i - 11) [] := by
        intro i hi; unfold gB
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
          hl11]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, by simp [hl11], ?_⟩
      · rw [kk 1 (by omega)]; exact hB'.1
      · rw [kk 2 (by omega)]; exact hB'.2.1
      · rw [kk 3 (by omega)]; exact hB'.2.2.1
      · rw [kk 4 (by omega)]; exact hB'.2.2.2
      · rw [kk 0 (by omega), gB_setBS_phase]
      · rw [kk2 11 (by omega)]; rfl
      · rw [kk2 12 (by omega)]; rfl
      · rw [kk2 13 (by omega)]; rfl
      · have h1 := StOK_setBS hok (ph := 8) (upd := []) hW8 (by simp)
        refine ⟨by simp [hl11], fun w hw => ?_⟩
        rcases List.mem_append.1 hw with hw | hw
        · exact h1.2 w hw
        · simp at hw
          rcases hw with rfl | rfl | rfl
          · exact hAl
          · rw [length_unaryB]; omega
          · simp
    have := coin_loop (R := R) (D := D) (A := A) (Q := Q) (F := F) hS hL hBU hnext
      ((2 * n - 1).log2 + 1) [] _
      (by simp) (by omega) hst
    simp only [binVal_nil, List.length_nil, pow_zero, one_mul, zero_add] at this
    have e : (m + 1) * ((2 * n - 1).log2 + 2) = m * ((2 * n - 1).log2 + 2) + ((2 * n - 1).log2 + 2) := by
      ring
    exact this.mono (by rw [e]; omega)
end att
end
end LBS
end ZLIPPadding.Padding.ZL
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL
namespace LBS
open ZLIPPadding.Padding
noncomputable section
open Classical
def padM {n : ℕ} (X : ZMat n) (N : ℕ) : ZMat N := fun i j =>
  if hi : i.val < n then (if hj : j.val < n then X ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0)
  else if i = j then 1 else 0
theorem padGram_eq {n : ℕ} (G : ZMat n) (N : ℕ) : padGram G N = padM G N := rfl
theorem sum_castLE {n N : ℕ} (hnN : n ≤ N) (f : Fin N → ℤ) (hf : ∀ k : Fin N, n ≤ k.val → f k = 0) :
    ∑ k, f k = ∑ k : Fin n, f (Fin.castLE hnN k) := by
  symm
  refine Fintype.sum_of_injective (Fin.castLE hnN) (Fin.castLE_injective hnN) _ f ?_ (fun _ => rfl)
  intro k hk
  apply hf
  by_contra h; push Not at h
  exact hk ⟨⟨k.val, h⟩, Fin.ext rfl⟩
theorem padM_mul {n N : ℕ} (hnN : n ≤ N) (X Y : ZMat n) : padM X N * padM Y N = padM (X * Y) N := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.val < n
  · rw [sum_castLE hnN]
    · by_cases hj : j.val < n
      · simp only [padM, hi, hj, dif_pos, Fin.val_castLE, Fin.is_lt, Matrix.mul_apply]
      · simp only [padM, hi, hj, dif_pos, dif_neg, not_false_eq_true, Fin.val_castLE, Fin.is_lt]
        rw [Finset.sum_eq_zero]
        intro k _
        have : Fin.castLE hnN k ≠ j := by intro h; apply hj; rw [← h]; simp
        simp [this]
    · intro k hk
      simp [padM, hi, show ¬ k.val < n by omega]
  · have : ∀ k, padM X N i k = if i = k then 1 else 0 := by intro k; simp [padM, hi]
    simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp [padM, hi]
theorem padM_one {n N : ℕ} : padM (1 : ZMat n) N = 1 := by
  ext i j
  simp only [padM, Matrix.one_apply]
  by_cases hi : i.val < n
  · by_cases hj : j.val < n
    · simp [hi, hj, Fin.ext_iff]
    · have : i ≠ j := by intro h; apply hj; rw [← h]; exact hi
      simp [hi, hj, this]
  · simp [hi]
theorem padM_transpose {n N : ℕ} (X : ZMat n) : (padM X N).transpose = padM X.transpose N := by
  ext i j
  simp only [Matrix.transpose_apply, padM]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp [hi, hj]
  · have : j ≠ i := by intro h; apply hj; rw [h]; exact hi
    simp [hi, hj, this]
  · have : i ≠ j := by intro h; apply hi; rw [h]; exact hj
    simp [hi, hj, this]
  · simp [hi, hj, eq_comm]
theorem padGram_valid {n N : ℕ} (G : ZMat n) (hG : ValidGram G) (hnN : n ≤ N) (hN : 0 < N) :
    ValidGram (padGram G N) := by
  obtain ⟨_, M, ⟨Minv, hM1, hM2⟩, hGM⟩ := hG
  refine ⟨hN, padM M N, ⟨padM Minv N, ?_, ?_⟩, ?_⟩
  · rw [padM_mul hnN, hM1, padM_one]
  · rw [padM_mul hnN, hM2, padM_one]
  · rw [padGram_eq, hGM, ← padM_mul hnN, ← padM_transpose]
theorem conj_valid {N : ℕ} {K U : ZMat N} (hK : ValidGram K) (hU : Unimodular U) :
    ValidGram (U.transpose * K * U) := by
  obtain ⟨hN, M, ⟨Minv, hM1, hM2⟩, hKM⟩ := hK
  obtain ⟨Uinv, hU1, hU2⟩ := hU
  refine ⟨hN, M * U, ⟨Uinv * Minv, ?_, ?_⟩, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hU1, Matrix.one_mul, hM1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Minv, hM2, Matrix.one_mul, hU2]
  · rw [hKM, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
theorem decRandomL_conv (N : ℕ) (w : Bits) :
    decRandomL N w = (decRandom N w).map fun p => (matEntries p.1, matEntries p.2) := by
  rw [decRandomL_spec]
  rcases h : decRandomL N w with _ | ⟨Hl, Ul⟩
  · rfl
  · obtain ⟨h1, h2⟩ := decRandomL_some h
    simp [h1, h2]
theorem lawOf_bind_eq (R : RandomizerCode) {N : ℕ} (K : ZMat N) (m : ℕ) {β : Type}
    (hsupp : ∀ o ∈ (lawOf R.code (randomFuel R K m) (encRequest K m 0)).support, ∃ w, o = some w)
    (Kb : Option Bits → PMF β) (K' : Option (ZMat N × ZMat N) → PMF β)
    (h : ∀ w, Kb (some w) = K' (decRandom N w)) :
    (lawOf R.code (randomFuel R K m) (encRequest K m 0)).bind Kb = (finiteLaw R K m).bind K' := by
  rw [← lawOf_finiteLaw, PMF.bind_map]
  apply pmf_bind_congr
  intro o ho
  obtain ⟨w, rfl⟩ := hsupp o ho
  exact h w
theorem finiteLaw_ne_zero (R : RandomizerCode) {N : ℕ} (K : ZMat N) (m : ℕ) {w : Bits}
    (hw : some w ∈ (lawOf R.code (randomFuel R K m) (encRequest K m 0)).support)
    {hu : ZMat N × ZMat N} (h : decRandom N w = some hu) : finiteLaw R K m (some hu) ≠ 0 := by
  rw [← PMF.mem_support_iff, ← lawOf_finiteLaw, PMF.support_map]
  exact ⟨some w, hw, by simp [h]⟩
theorem random_out (R : RandomizerCode) (hR : FiniteImplementation R) {N : ℕ} (K : ZMat N)
    (hK : ValidGram K) (m : ℕ) (hm : 0 < m) {w : Bits}
    (hw : some w ∈ (lawOf R.code (randomFuel R K m) (encRequest K m 0)).support)
    {H U : ZMat N} (h : decRandom N w = some (H, U)) :
    ValidGram H ∧ (encInts (matEntries H)).length ≤ w.length ∧
      (encInts (matEntries U)).length ≤ w.length := by
  have hne := finiteLaw_ne_zero R K m hw h
  obtain ⟨hU, hH⟩ := (hR.2 N K hK m hm).2.1 (H, U) hne
  have hL : decRandomL N w = some (matEntries H, matEntries U) := by rw [decRandomL_conv, h]; rfl
  obtain ⟨he, -, -⟩ := decRandomL_eq hL
  refine ⟨?_, ?_, ?_⟩
  · simp only at hH; rw [hH]; exact conj_valid hK hU
  · rw [← he]; simp
  · rw [← he]; simp
structure Bnd (R : RandomizerCode) (A : Oracle) {n : ℕ} (G : ZMat n) (N b u : ℕ)
    (W S F Q P1 P2 Pq Vb : ℕ) : Prop where
  hn : 0 < n
  hnN : n ≤ N
  hG : ValidGram G
  hR : FiniteImplementation R
  hS : 60 * W + 40 ≤ S
  hP1 : randomFuel R G (32 * n) ≤ P1
  hP2 : ∀ H' : ZMat n, (encInts (matEntries H')).length ≤ P1 → randomFuel R (padGram H' N) (8 * N) ≤ P2
  hReq2 : ∀ H' : ZMat n, (encInts (matEntries H')).length ≤ P1 →
    (encRequest (padGram H' N) (8 * N) 0).length ≤ W
  hPq : ∀ (H : ZMat N) (q : ZVec N), ValidGram H → A N H q ≠ 0 →
    (encInts (matEntries H)).length ≤ P2 → (encVec q).length ≤ Pq
  hVb : ∀ (H' U' : ZMat n) (U : ZMat N) (q : ZVec N) (a : ZVec n),
    (encInts (matEntries U')).length ≤ P1 → (encInts (matEntries U)).length ≤ P2 →
    (encVec q).length ≤ Pq → screen H' (project (U.mulVec q)) = some a →
    (encOptL (some (vecEntries (U'.mulVec a)))).length ≤ Vb
  hVb1 : 1 ≤ Vb
  hFP1 : P1 ≤ F
  hFP2 : P2 ≤ F
  hQ : (2 * N + P2 + 2) ^ 3 + Pq ≤ Q
  hW8 : 8 ≤ W
  hWP1 : P1 ≤ W
  hWP2 : P2 ≤ W
  hWPq : Pq ≤ W
  hWTB : trialsB n N b u ≤ W
  hWM : basisRounds n b u * (2 * Vb + 1) + basisRounds n b u ≤ W
  hWq : 2 * N + 1 + P2 ≤ W
  hWreq : (encRequest G b u).length ≤ W
  hWreq32 : (encRequest G (32 * n) 0).length ≤ W
  hWN : N ≤ W
  hWb : b ≤ W
  hWu : u ≤ W
  hWn : (encNat n).length ≤ W
  hWL : (2 * n - 1).log2 + 1 ≤ W
  hWAl : n * (n * n * (Vb + 2) + 2) + n * n * (Vb + 2) ≤ W
theorem collectL_mem (n : ℕ) (Gl : List ℤ) :
    ∀ (xs : List (Option (List ℤ))) v, v ∈ collectL n Gl xs → some v ∈ xs := by
  intro xs
  induction xs with
  | nil => intro v h; simp [collectL] at h
  | cons x xs ih =>
    intro v h
    rcases x with _ | a
    · simp only [collectL] at h; exact List.mem_cons_of_mem _ (ih v h)
    · simp only [collectL] at h
      split_ifs at h
      · rcases List.mem_cons.1 h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih v h)
      · exact List.mem_cons_of_mem _ (ih v h)
theorem encInt_natAbs_eq {x y : ℤ} (h : x.natAbs = y.natAbs) : (encInt x).length = (encInt y).length := by
  rw [length_encInt, length_encInt, h]
theorem finishL_bound {n : ℕ} {Gl : List ℤ} {rs : List (Option (List ℤ))} {Vb : ℕ}
    (hrs : ∀ o ∈ rs, (encOptL o).length ≤ Vb) {Al : List ℤ} (h : finishL n Gl rs = some Al) :
    (encInts Al).length ≤ n * n * (Vb + 2) ∧
      ∀ j, (encInts (basisUnitL n Al j)).length ≤ n * (n * n * (Vb + 2) + 2) := by
  unfold finishL at h
  simp only at h
  split_ifs at h with hl
  obtain rfl := Option.some.inj h
  have hent : ∀ z ∈ ((List.range n).flatMap fun i => (List.range n).map fun j =>
      ((collectL n Gl rs).getD j []).getD i 0), (encInt z).length ≤ Vb + 2 := by
    intro z hz
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hz
    obtain ⟨i, hi, j, hj, rfl⟩ := hz
    have hor : (collectL n Gl rs).getD j [] = [] ∨ (collectL n Gl rs).getD j [] ∈ collectL n Gl rs := by
      rcases Nat.lt_or_ge j (collectL n Gl rs).length with h | h
      · right; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
      · left; rw [List.getD_eq_default _ _ h]
    rcases hor with h0 | h0
    · rw [h0]; simp [encInt, encNat]
    · have hm := collectL_mem n Gl rs _ h0
      have hv := hrs _ hm
      simp only [encOptL, List.length_cons] at hv
      have := encInt_getD_le ((collectL n Gl rs).getD j []) i
      omega
  have hlen : ((List.range n).flatMap fun i => (List.range n).map fun j =>
      ((collectL n Gl rs).getD j []).getD i 0).length = n * n := by
    simp [List.length_flatMap, List.sum_replicate]
  have h1 := encInts_le hent
  rw [hlen] at h1
  refine ⟨h1, fun j => ?_⟩
  have hent2 : ∀ z ∈ basisUnitL n ((List.range n).flatMap fun i => (List.range n).map fun j =>
      ((collectL n Gl rs).getD j []).getD i 0) j, (encInt z).length ≤ n * n * (Vb + 2) + 2 := by
    intro z hz
    simp only [basisUnitL, List.mem_map, List.mem_range] at hz
    obtain ⟨i, hi, rfl⟩ := hz
    split_ifs with h2 h3 h3
    · rw [one_mul]; have := encInt_getD_le (((List.range n).flatMap fun i => (List.range n).map fun j =>
        ((collectL n Gl rs).getD j []).getD i 0)) (n * i + j / 2); omega
    · simp [encInt, encNat]
    · rw [encInt_natAbs_eq (y := ((List.range n).flatMap fun i => (List.range n).map fun j =>
        ((collectL n Gl rs).getD j []).getD i 0).getD (n * i + j / 2) 0) (by simp)]
      have := encInt_getD_le (((List.range n).flatMap fun i => (List.range n).map fun j =>
        ((collectL n Gl rs).getD j []).getD i 0)) (n * i + j / 2); omega
    · simp [encInt, encNat]
  have := encInts_le hent2
  simp only [basisUnitL, List.length_map, List.length_range] at this
  exact this
def FinL (sm : Bool) (n b : ℕ) (Gl : List ℤ) (rs : List (Option (List ℤ))) : PMF (Option Bits) :=
  match finishL n Gl rs with
  | none => PMF.pure (some [])
  | some Al => if sm then AttL n b Al 0 else PMF.pure (some (encInts Al))
section fin
variable {R : RandomizerCode} {D : DimensionCode} {A : Oracle} {n : ℕ} {G : ZMat n} {N b u : ℕ}
  {W S F Q P1 P2 Pq Vb : ℕ}
theorem finish_seg (hB : Bnd R A G N b u W S F Q P1 P2 Pq Vb) (sm : Bool)
    {rs : List (Option (List ℤ))} (hrs : ∀ o ∈ rs, (encOptL o).length ≤ Vb)
    {st : List Bits} (hst : BaseSt G N b u st) (h6 : gB st 6 = encBlobs (rs.map encOptL))
    (hok : StOK W st) :
    YGB sm R D A S F Q N ((b - 3) * ((2 * n - 1).log2 + 2)) (finishBS sm st)
      (FinL sm n b (matEntries G) rs) := by
  unfold finishBS FinL
  rw [hst.parse]
  simp only [h6, decBlobs_results]
  rcases hf : finishL n (matEntries G) rs with _ | Al
  · exact YG_halt _ [] [] (emit_le (StOK_lit (by simp) (by simp)) (by simp) hB.hS _)
  · obtain ⟨hA1, hA2⟩ := finishL_bound hrs hf
    have hWAl := hB.hWAl
    cases sm
    · simp only [Bool.false_eq_true, if_false]
      exact YG_halt _ [] _ (emit_le (StOK_lit (by simp) (by simp)) (by omega) hB.hS _)
    · simp only [if_true]
      exact att_loop (R := R) (D := D) (A := A) (Q := Q) (F := F) (Al := Al) hB.hS hB.hWL
        (fun j => by have := hA2 j; omega) (by omega) hB.hW8 hB.hWb (b - 3) 0 (by omega) st hst hok
end fin
end
end LBS
end ZLIPPadding.Padding.ZL
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL
namespace LBS
open ZLIPPadding.Padding
noncomputable section
open Classical
def InL (R : RandomizerCode) (A : Oracle) {n : ℕ} (H' U' : ZMat n) (N TB : ℕ)
    (Lnext : Option (List ℤ) → PMF (Option Bits)) (t : ℕ) : PMF (Option Bits) :=
  ((firstSuccess (paddingTrial R A H' N) (TB - t)).map
    (Option.map fun a => vecEntries (U'.mulVec a))).bind Lnext
theorem InL_ge {R : RandomizerCode} {A : Oracle} {n : ℕ} {H' U' : ZMat n} {N TB : ℕ}
    {Lnext : Option (List ℤ) → PMF (Option Bits)} {t : ℕ} (h : TB ≤ t) :
    InL R A H' U' N TB Lnext t = Lnext none := by
  rw [InL, show TB - t = 0 by omega, firstSuccess, PMF.pure_map, PMF.pure_bind]; rfl
theorem InL_succ {R : RandomizerCode} {A : Oracle} {n : ℕ} {H' U' : ZMat n} {N TB : ℕ}
    {Lnext : Option (List ℤ) → PMF (Option Bits)} {t m : ℕ} (hm : TB - t = m + 1) :
    InL R A H' U' N TB Lnext t = (finiteLaw R (padGram H' N) (8 * N)).bind fun o =>
      match o with
      | none => InL R A H' U' N TB Lnext (t + 1)
      | some (H, U) => (A N H).bind fun q =>
          match screen H' (project (U.mulVec q)) with
          | some a => Lnext (some (vecEntries (U'.mulVec a)))
          | none => InL R A H' U' N TB Lnext (t + 1) := by
  have hm' : TB - (t + 1) = m := by omega
  rw [InL, hm, firstSuccess, paddingTrial, PMF.map_bind, PMF.bind_bind, PMF.bind_bind]
  congr 1; funext o
  rcases o with _ | ⟨H, U⟩
  · simp only [PMF.pure_bind]
    rw [InL, hm']; rfl
  · simp only [PMF.bind_map, PMF.bind_bind]
    congr 1; funext q
    simp only [Function.comp_apply]
    rcases screen H' (project (U.mulVec q)) with _ | a
    · simp only []; rw [InL, hm', PMF.bind_map]; rfl
    · simp only [PMF.pure_map, PMF.pure_bind, Option.map_some]; rfl
section inner
variable {R : RandomizerCode} {D : DimensionCode} {A : Oracle} {n : ℕ} {G : ZMat n} {N b u : ℕ}
  {W S F Q P1 P2 Pq Vb : ℕ}
theorem record_seg (hB : Bnd R A G N b u W S F Q P1 P2 Pq Vb) (sm : Bool) {j : ℕ}
    {rs : List (Option (List ℤ))} (hrsW : (encBlobs (rs.map encOptL)).length + 2 * Vb + 1 ≤ W)
    {Lnext : Option (List ℤ) → PMF (Option Bits)} {Tn : ℕ}
    (hnext : ∀ o, (encOptL o).length ≤ Vb → ∀ st', BaseSt G N b u st' →
      gB st' 6 = encBlobs ((rs ++ [o]).map encOptL) → StOK W st' →
      YGB sm R D A S F Q N Tn (startRound sm st' (j + 1)) (Lnext o))
    {st : List Bits} (hst : BaseSt G N b u st) (h5 : gB st 5 = unaryB j)
    (h6 : gB st 6 = encBlobs (rs.map encOptL)) (hok : StOK W st) (o : Option (List ℤ))
    (ho : (encOptL o).length ≤ Vb) :
    YGB sm R D A S F Q N Tn (recordRound sm st o) (Lnext o) := by
  rw [recordRound_eq, h5, length_unaryB]
  have hW8 := hB.hW8
  refine hnext o ho _ (BaseSt_setBS hst 5 _ (by simp)) ?_ (StOK_setBS hok (by omega) ?_)
  · rw [gB_setBS_head _ _ _ _ _ (by omega) (by omega), h6, results_snoc]
  · intro e he; simp at he; rw [he]; simp only [List.length_append, length_frame, h6]; omega
theorem inner_seg (hB : Bnd R A G N b u W S F Q P1 P2 Pq Vb) (sm : Bool) {j : ℕ}
    {rs : List (Option (List ℤ))} {H' U' : ZMat n} (hH' : ValidGram H')
    (hH'1 : (encInts (matEntries H')).length ≤ P1) (hU'1 : (encInts (matEntries U')).length ≤ P1)
    (hrsW : (encBlobs (rs.map encOptL)).length + 2 * Vb + 1 ≤ W)
    {Lnext : Option (List ℤ) → PMF (Option Bits)} {Tn : ℕ}
    (hnext : ∀ o, (encOptL o).length ≤ Vb → ∀ st', BaseSt G N b u st' →
      gB st' 6 = encBlobs ((rs ++ [o]).map encOptL) → StOK W st' →
      YGB sm R D A S F Q N Tn (startRound sm st' (j + 1)) (Lnext o)) :
    ∀ m t, trialsB n N b u - t = m → ∀ st, BaseSt G N b u st → gB st 5 = unaryB j →
      gB st 6 = encBlobs (rs.map encOptL) → gB st 7 = encInts (matEntries H') →
      gB st 8 = encInts (matEntries U') → StOK W st →
      YGB sm R D A S F Q N (2 * m + Tn) (startInner sm st t)
        (InL R A H' U' N (trialsB n N b u) Lnext t) := by
  have hN : 0 < N := lt_of_lt_of_le hB.hn hB.hnN
  have hW8 := hB.hW8
  have hWTB := hB.hWTB
  have hWP2 := hB.hWP2
  have hWPq := hB.hWPq
  have hWq := hB.hWq
  intro m
  induction m with
  | zero =>
    intro t ht st hst h5 h6 h7 h8 hok
    rw [startInner_ge sm hst (by omega), InL_ge (by omega)]
    exact (record_seg hB sm hrsW hnext hst h5 h6 hok none (by simp [encOptL]; exact hB.hVb1)).mono
      (by omega)
  | succ m ih =>
    intro t ht st hst h5 h6 h7 h8 hok
    rw [startInner_lt sm hst h7 (by omega), InL_succ ht]
    have hKv : ValidGram (padGram H' N) := padGram_valid H' hH' hB.hnN hN
    have hm8 : 0 < 8 * N := by omega
    have hsupp := lawOf_R_halts R hB.hR (padGram H' N) hKv (8 * N) hm8
    rw [← lawOf_bind_eq R (padGram H' N) (8 * N)
      (fun o ho => by obtain ⟨w, hw, -⟩ := hsupp o ho; exact ⟨w, hw⟩)
      (fun o => match o with
        | none => PMF.pure none
        | some w => match decRandom N w with
          | none => InL R A H' U' N (trialsB n N b u) Lnext (t + 1)
          | some (H, U) => (A N H).bind fun q =>
            match screen H' (project (U.mulVec q)) with
            | some a => Lnext (some (vecEntries (U'.mulVec a)))
            | none => InL R A H' U' N (trialsB n N b u) Lnext (t + 1)) _ (fun w => rfl)]
    rw [show randomFuel R (padGram H' N) (8 * N) = fR R (encRequest (padGram H' N) (8 * N) 0) from
      (fR_spec R _ _).symm]
    rw [show 2 * (m + 1) + Tn = (2 * m + Tn + 1) + 1 by ring]
    set st6 := setBS st 6 [(9, unaryB t)] with hst6
    have k6 : ∀ i, i ≠ 0 → i < 11 → i ≠ 9 → gB st6 i = gB st i := fun i h0 h11 h9 =>
      gB_setBS_keep st 6 _ i h0 h11 (by simp; omega)
    have hB6 : BaseSt G N b u st6 := BaseSt_setBS hst 6 _ (by simp)
    have hok6 : StOK W st6 := StOK_setBS hok (by omega) (by simp [length_unaryB]; omega)
    have h69 : gB st6 9 = unaryB t := gB_setBS_head _ _ _ _ _ (by omega) (by omega)
    have hP2 := hB.hP2 H' hH'1
    refine YG_callR (emit_le hok6 (hB.hReq2 H' hH'1) hB.hS _)
      (by rw [fR_spec]; exact le_trans hP2 hB.hFP2) fun o ho => ?_
    rw [fR_spec] at ho
    obtain ⟨w, rfl, hw⟩ := hsupp o ho
    refine ⟨w, rfl, app_le hok6 (by omega) hB.hS, ?_⟩
    simp only []
    rw [ctrlBS_app, step6 sm st6 (gB_setBS_phase _ _ _) hB6 w, decRandomL_conv]
    rcases hd : decRandom N w with _ | ⟨H, U⟩
    · simp only [Option.map_none]
      rw [h69, length_unaryB]
      exact (ih (t + 1) (by omega) st6 hB6 (by rw [k6 5 (by omega) (by omega) (by omega)]; exact h5)
        (by rw [k6 6 (by omega) (by omega) (by omega)]; exact h6)
        (by rw [k6 7 (by omega) (by omega) (by omega)]; exact h7)
        (by rw [k6 8 (by omega) (by omega) (by omega)]; exact h8) hok6).mono (by omega)
    · simp only [Option.map_some]
      obtain ⟨hV, hHl, hUl⟩ := random_out R hB.hR (padGram H' N) hKv (8 * N) hm8 ho hd
      set st7 := setBS st6 7 [(10, encInts (matEntries U))] with hst7
      have k7 : ∀ i, i ≠ 0 → i < 11 → i ≠ 10 → gB st7 i = gB st6 i := fun i h0 h11 h10 =>
        gB_setBS_keep st6 7 _ i h0 h11 (by simp; omega)
      have hB7 : BaseSt G N b u st7 := BaseSt_setBS hB6 7 _ (by simp)
      have hok7 : StOK W st7 := StOK_setBS hok6 (by omega) (by simp; omega)
      have hpay : (encNat N ++ encInts (matEntries H)).length ≤ 2 * N + 1 + P2 := by
        have := length_encNat_le N; simp only [List.length_append]; omega
      refine YG_query (H := ⟨N, H⟩) (emit_le hok7 (by omega) hB.hS _) (decGram_encGram H) rfl hV
        fun q hq => ?_
      have hq' := hB.hPq H q hV hq (by omega)
      refine ⟨?_, app_le hok7 (by omega) hB.hS, ?_⟩
      · have h1 : (encNat N ++ encInts (matEntries H)).length + 1 ≤ 2 * N + P2 + 2 := by omega
        have := Nat.pow_le_pow_left h1 3
        have := hB.hQ
        omega
      · have h77 : gB st7 7 = encInts (matEntries H') := by
          rw [k7 7 (by omega) (by omega) (by omega), k6 7 (by omega) (by omega) (by omega)]; exact h7
        have h78 : gB st7 8 = encInts (matEntries U') := by
          rw [k7 8 (by omega) (by omega) (by omega), k6 8 (by omega) (by omega) (by omega)]; exact h8
        have h710 : gB st7 10 = encInts (matEntries U) := gB_setBS_head _ _ _ _ _ (by omega) (by omega)
        have h75 : gB st7 5 = unaryB j := by
          rw [k7 5 (by omega) (by omega) (by omega), k6 5 (by omega) (by omega) (by omega)]; exact h5
        have h76 : gB st7 6 = encBlobs (rs.map encOptL) := by
          rw [k7 6 (by omega) (by omega) (by omega), k6 6 (by omega) (by omega) (by omega)]; exact h6
        rw [ctrlBS_app, step7 sm st7 (gB_setBS_phase _ _ _) hB7 h77 h78 h710 q]
        rcases hsc : screen H' (project (U.mulVec q)) with _ | a
        · simp only []
          rw [k7 9 (by omega) (by omega) (by omega), h69, length_unaryB]
          exact ih (t + 1) (by omega) st7 hB7 h75 h76 h77 h78 hok7
        · simp only []
          exact (record_seg hB sm hrsW hnext hB7 h75 h76 hok7 _
            (hB.hVb H' U' U q a hU'1 (by omega) hq' hsc)).mono (by omega)
end inner
end
end LBS
end ZLIPPadding.Padding.ZL
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL
namespace LBS
open ZLIPPadding.Padding
noncomputable section
open Classical
def axisL (R : RandomizerCode) (A : Oracle) {n : ℕ} (G : ZMat n) (N b u : ℕ) :
    PMF (Option (List ℤ)) :=
  (axisLaw R A G N b u).map (Option.map vecEntries)
def RoundL (sm : Bool) (R : RandomizerCode) (A : Oracle) {n : ℕ} (G : ZMat n) (N b u : ℕ)
    (rs : List (Option (List ℤ))) (m : ℕ) : PMF (Option Bits) :=
  (iid (axisL R A G N b u) m).bind fun os => FinL sm n b (matEntries G) (rs ++ os)
theorem iid_map {α β : Type} (μ : PMF α) (f : α → β) :
    ∀ k, (iid μ k).map (List.map f) = iid (μ.map f) k := by
  intro k
  induction k with
  | zero => simp [iid, PMF.pure_map]
  | succ k ih =>
    simp only [iid]
    rw [PMF.map_bind, PMF.bind_map]
    congr 1; funext x
    simp only [Function.comp_apply]
    rw [← ih, PMF.map_comp, PMF.map_comp]
    rfl
theorem RoundL_succ (sm : Bool) (R : RandomizerCode) (A : Oracle) {n : ℕ} (G : ZMat n) (N b u : ℕ)
    (rs : List (Option (List ℤ))) (m : ℕ) :
    RoundL sm R A G N b u rs (m + 1) =
      (axisL R A G N b u).bind fun o => RoundL sm R A G N b u (rs ++ [o]) m := by
  simp only [RoundL, iid, PMF.bind_bind]
  congr 1; funext o
  rw [PMF.bind_map]
  congr 1; funext os
  simp
theorem axis_bind (R : RandomizerCode) (A : Oracle) {n : ℕ} (G : ZMat n) (N b u : ℕ)
    (Lnext : Option (List ℤ) → PMF (Option Bits)) :
    (axisL R A G N b u).bind Lnext = (finiteLaw R G (32 * n)).bind fun hu =>
      match hu with
      | none => Lnext none
      | some (H', U') => InL R A H' U' N (basisTrials n N b u) Lnext 0 := by
  rw [axisL, axisLaw, PMF.bind_map, PMF.bind_bind]
  congr 1; funext hu
  rcases hu with _ | ⟨H', U'⟩
  · simp only [PMF.pure_bind, Function.comp_apply, Option.map_none]
  · simp only [InL, Nat.sub_zero, PMF.bind_map]
    congr 1; funext o
    rcases o with _ | a <;> rfl
section rounds
variable {R : RandomizerCode} {D : DimensionCode} {A : Oracle} {n : ℕ} {G : ZMat n} {N b u : ℕ}
  {W S F Q P1 P2 Pq Vb : ℕ}
theorem results_le {Vb : ℕ} {rs : List (Option (List ℤ))} (h : ∀ o ∈ rs, (encOptL o).length ≤ Vb) :
    (encBlobs (rs.map encOptL)).length ≤ rs.length * (2 * Vb + 1) := by
  have := length_encBlobs_le (l := rs.map encOptL) (B := Vb) (by
    intro w hw; obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hw; exact h o ho)
  simpa using this
theorem rounds_seg (hB : Bnd R A G N b u W S F Q P1 P2 Pq Vb) (sm : Bool) :
    ∀ m j (rs : List (Option (List ℤ))) st, basisRounds n b u - j = m → j ≤ basisRounds n b u →
      rs.length = j → (∀ o ∈ rs, (encOptL o).length ≤ Vb) → BaseSt G N b u st →
      gB st 6 = encBlobs (rs.map encOptL) → StOK W st →
      YGB sm R D A S F Q N (m * (2 * trialsB n N b u + 1) + (b - 3) * ((2 * n - 1).log2 + 2))
        (startRound sm st j) (RoundL sm R A G N b u rs m) := by
  have hN : 0 < N := lt_of_lt_of_le hB.hn hB.hnN
  have hW8 := hB.hW8
  have hWM := hB.hWM
  have hWP1 := hB.hWP1
  intro m
  induction m with
  | zero =>
    intro j rs st hm hj hl hrs hst h6 hok
    rw [startRound_ge sm hst (by omega), zero_mul, zero_add]
    have h := finish_seg (D := D) hB sm hrs (BaseSt_setBS hst 5 [(5, unaryB j)] (by simp))
      (by rw [gB_setBS_keep _ _ _ _ (by omega) (by omega) (by simp)]; exact h6)
      (StOK_setBS (upd := [(5, unaryB j)]) hok (by omega) (by simp [length_unaryB]; omega))
    apply h.congr
    simp [RoundL, iid, PMF.pure_bind]
  | succ m ih =>
    intro j rs st hm hj hl hrs hst h6 hok
    have hjM : j < basisRounds n b u := by omega
    rw [startRound_lt sm hst hjM, RoundL_succ, axis_bind, ← trialsB_spec hB.hn hB.hnN]
    have hn32 : 0 < 32 * n := by have := hB.hn; omega
    have hsupp := lawOf_R_halts R hB.hR G hB.hG (32 * n) hn32
    rw [← lawOf_bind_eq R G (32 * n)
      (fun o ho => by obtain ⟨w, hw, -⟩ := hsupp o ho; exact ⟨w, hw⟩)
      (fun o => match o with
        | none => PMF.pure none
        | some w => match decRandom n w with
          | none => RoundL sm R A G N b u (rs ++ [none]) m
          | some (H', U') => InL R A H' U' N (trialsB n N b u)
              (fun o => RoundL sm R A G N b u (rs ++ [o]) m) 0) _ (fun w => rfl)]
    rw [show randomFuel R G (32 * n) = fR R (encRequest G (32 * n) 0) from (fR_spec R _ _).symm]
    rw [show (m + 1) * (2 * trialsB n N b u + 1) + (b - 3) * ((2 * n - 1).log2 + 2) =
      (2 * trialsB n N b u + (m * (2 * trialsB n N b u + 1) + (b - 3) * ((2 * n - 1).log2 + 2))) + 1
      by ring]
    set Tn := m * (2 * trialsB n N b u + 1) + (b - 3) * ((2 * n - 1).log2 + 2) with hTn
    set st5 := setBS st 5 [(5, unaryB j)] with hst5
    have hB5 : BaseSt G N b u st5 := BaseSt_setBS hst 5 _ (by simp)
    have hok5 : StOK W st5 := StOK_setBS hok (by omega) (by simp [length_unaryB]; omega)
    have h55 : gB st5 5 = unaryB j := gB_setBS_head _ _ _ _ _ (by omega) (by omega)
    have h56 : gB st5 6 = encBlobs (rs.map encOptL) := by
      rw [gB_setBS_keep _ _ _ _ (by omega) (by omega) (by simp)]; exact h6
    have hrsW : (encBlobs (rs.map encOptL)).length + 2 * Vb + 1 ≤ W := by
      have h1 := results_le hrs
      rw [hl] at h1
      have h2 : j * (2 * Vb + 1) + (2 * Vb + 1) ≤ basisRounds n b u * (2 * Vb + 1) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hjM
      omega
    have hnext : ∀ o, (encOptL o).length ≤ Vb → ∀ st', BaseSt G N b u st' →
        gB st' 6 = encBlobs ((rs ++ [o]).map encOptL) → StOK W st' →
        YGB sm R D A S F Q N Tn (startRound sm st' (j + 1)) (RoundL sm R A G N b u (rs ++ [o]) m) := by
      intro o ho st' hst' h6' hok'
      exact ih (j + 1) (rs ++ [o]) st' (by omega) (by omega) (by simp [hl])
        (by intro o' ho'; rcases List.mem_append.1 ho' with h | h; exact hrs o' h; simp at h; rw [h]; exact ho)
        hst' h6' hok'
    refine YG_callR (emit_le hok5 hB.hWreq32 hB.hS _)
      (by rw [fR_spec]; exact le_trans hB.hP1 hB.hFP1) fun o ho => ?_
    rw [fR_spec] at ho
    obtain ⟨w, rfl, hw⟩ := hsupp o ho
    have hw1 := hB.hP1
    refine ⟨w, rfl, app_le hok5 (by omega) hB.hS, ?_⟩
    simp only []
    rw [ctrlBS_app, step5 sm st5 (gB_setBS_phase _ _ _) hB5 w, decRandomL_conv]
    rcases hd : decRandom n w with _ | ⟨H', U'⟩
    · simp only [Option.map_none]
      exact (record_seg hB sm hrsW hnext hB5 h55 h56 hok5 none (by simp [encOptL]; exact hB.hVb1)).mono
        (by omega)
    · simp only [Option.map_some]
      obtain ⟨hV, hHl, hUl⟩ := random_out R hB.hR G hB.hG (32 * n) hn32 ho hd
      set st7 := setBS st5 6 [(7, encInts (matEntries H')), (8, encInts (matEntries U'))] with hst7
      have k7 : ∀ i, i ≠ 0 → i < 11 → i ≠ 7 → i ≠ 8 → gB st7 i = gB st5 i := fun i h0 h11 h7 h8 =>
        gB_setBS_keep st5 6 _ i h0 h11 (by simp; omega)
      have hB7 : BaseSt G N b u st7 := BaseSt_setBS hB5 6 _ (by simp)
      have hok7 : StOK W st7 := StOK_setBS hok5 (by omega) (by simp; omega)
      have h77 : gB st7 7 = encInts (matEntries H') := gB_setBS_head _ _ _ _ _ (by omega) (by omega)
      have h78 : gB st7 8 = encInts (matEntries U') := gB_setBS_second _ _ _ _ _ _ (by omega) (by omega)
        (by omega)
      have := inner_seg (D := D) hB sm hV (by omega) (by omega) hrsW hnext (trialsB n N b u) 0
        (by omega) st7 hB7 (by rw [k7 5 (by omega) (by omega) (by omega) (by omega)]; exact h55)
        (by rw [k7 6 (by omega) (by omega) (by omega) (by omega)]; exact h56) h77 h78 hok7
      exact this
end rounds
end
end LBS
end ZLIPPadding.Padding.ZL
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL
namespace LBS
open ZLIPPadding.Padding
noncomputable section
open Classical
section main
variable {R : RandomizerCode} {D : DimensionCode} {A : Oracle} {n : ℕ} {G : ZMat n} {N b u : ℕ}
  {W S F Q P1 P2 Pq Vb : ℕ}
def Tr0 (n N b u : ℕ) : ℕ :=
  basisRounds n b u * (2 * trialsB n N b u + 1) + (b - 3) * ((2 * n - 1).log2 + 2)
theorem prefix_seg (hB : Bnd R A G N b u W S F Q P1 P2 Pq Vb) {Γ : ℕ → ℝ}
    (hD : DimensionImplementation Γ D) (hND : D.dimension n = N) (hFD : D.clock.eval (n + 1) ≤ F)
    (sm : Bool) :
    YGB sm R D A S F Q N (Tr0 n N b u + 4) (ctrlBS sm (false :: encRequest G b u))
      (RoundL sm R A G N b u [] (basisRounds n b u)) := by
  have hS := hB.hS
  have hW8 := hB.hW8
  have hWq := hB.hWq
  have hWN := hB.hWN
  have hWb := hB.hWb
  have hWu := hB.hWu
  have hWreq := hB.hWreq
  set req0 := encRequest G b u with hreq0
  rw [x0_eq, ctrlBS_app, step0 sm req0 (parseReq_encRequest G b u)]
  have hsupp : (lawOf D.code (fD D (encNat n)) (encNat n)) = PMF.pure (some (encNat N)) := by
    rw [fD_spec, lawOf_D Γ D hD n hB.hn, hND]
  have hlaw : RoundL sm R A G N b u [] (basisRounds n b u) =
      (lawOf D.code (fD D (encNat n)) (encNat n)).bind fun _ =>
        RoundL sm R A G N b u [] (basisRounds n b u) := by
    rw [hsupp, PMF.pure_bind]
  rw [hlaw, show Tr0 n N b u + 4 = (Tr0 n N b u + 3) + 1 by ring]
  have hNl : (encNat N).length ≤ W := by have := length_encNat_le N; omega
  have hok1 : StOK W [unaryB 1, req0] := StOK_lit (by simp) (by simp [length_unaryB]; omega)
  refine YG_callD (emit_le hok1 hB.hWn hS _) (by rw [fD_spec]; exact hFD) fun o ho => ?_
  rw [hsupp] at ho
  simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
  subst ho
  refine ⟨_, rfl, app_le hok1 hNl hS, ?_⟩
  rw [ctrlBS_app, step1 sm _ rfl N]
  have hok2 : StOK W [unaryB 2, req0] := StOK_lit (by simp) (by simp [length_unaryB]; omega)
  have hb1 : (N.bits).length ≤ W := le_trans (bits_length_le N) hWN
  rw [show Tr0 n N b u + 3 = (Tr0 n N b u + 2) + 1 by ring]
  refine YG_unary (emit_le hok2 hb1 hS _) (by rw [binVal_bits]; omega)
    (app_le hok2 (by simp [binVal_bits]; omega) hS) ?_
  rw [binVal_bits, ctrlBS_app]
  rw [step2 sm _ rfl rfl]
  have hok3 : StOK W [unaryB 3, req0, List.replicate N true] :=
    StOK_lit (by simp) (by simp [length_unaryB]; omega)
  have hb2 : (b.bits).length ≤ W := le_trans (bits_length_le b) hWb
  rw [show Tr0 n N b u + 2 = (Tr0 n N b u + 1) + 1 by ring]
  refine YG_unary (emit_le hok3 hb2 hS _) (by rw [binVal_bits]; omega)
    (app_le hok3 (by simp [binVal_bits]; omega) hS) ?_
  rw [binVal_bits, ctrlBS_app]
  rw [step3 sm _ rfl rfl]
  have hok4 : StOK W [unaryB 4, req0, List.replicate N true, List.replicate b true] :=
    StOK_lit (by simp) (by simp [length_unaryB]; omega)
  have hb3 : (u.bits).length ≤ W := le_trans (bits_length_le u) hWu
  refine YG_unary (emit_le hok4 hb3 hS _) (by rw [binVal_bits]; omega)
    (app_le hok4 (by simp [binVal_bits]; omega) hS) ?_
  rw [binVal_bits, ctrlBS_app, step4 sm _ rfl]
  have hst : BaseSt G N b u [unaryB 4, gB [unaryB 4, req0, List.replicate N true, List.replicate b true] 1,
      gB [unaryB 4, req0, List.replicate N true, List.replicate b true] 2,
      gB [unaryB 4, req0, List.replicate N true, List.replicate b true] 3, List.replicate u true, [], []] :=
    ⟨rfl, rfl, rfl, rfl⟩
  exact rounds_seg (D := D) hB sm (basisRounds n b u) 0 [] _ (by omega) (by omega) rfl (by simp) hst rfl
    (StOK_lit (by simp) (by simp [gB, length_unaryB]; omega))
theorem outDec_eq {α : Type} (dec : Bits → Option α) (μ : PMF (Option (Bits × Req × ℕ))) :
    μ.map (outDec dec) = (μ.map (Option.map Prod.fst)).map fun o => o.bind dec := by
  rw [PMF.map_comp]; congr 1; funext o; rcases o with _ | ⟨out, req, qc⟩ <;> rfl
theorem main_abstract (hB : Bnd R A G N b u W S F Q P1 P2 Pq Vb) {Γ : ℕ → ℝ}
    (hD : DimensionImplementation Γ D) (hND : D.dimension n = N) (hFD : D.clock.eval (n + 1) ≤ F)
    (sm : Bool) {E : ℕ} (hE : Tr0 n N b u + 5 ≤ E) :
    ElOK (ctrlBS sm) R.code D.code (fR R) (fD D) A S F E (false :: encRequest G b u) ∧
    (absRun (ctrlBS sm) R.code D.code (fR R) (fD D) A E (false :: encRequest G b u) [] 0).map
        (Option.map Prod.fst) = RoundL sm R A G N b u [] (basisRounds n b u) ∧
    ∀ o ∈ (absRun (ctrlBS sm) R.code D.code (fR R) (fD D) A E (false :: encRequest G b u) [] 0).support,
      ∃ out req qc, o = some (out, req, qc) ∧ qc ≤ E * Q ∧ ∀ H ∈ req, H.1 = N ∧ ValidGram H.2 := by
  have h := prefix_seg (A := A) hB hD hND hFD sm
  have hx : (false :: encRequest G b u).length ≤ S := by
    have := hB.hWreq; have := hB.hS; simp; omega
  have hG := Good_of_GY rfl hx h.2 E (by omega)
  refine ⟨elOK_of_Good _ _ hG, ?_, ?_⟩
  · exact outRun_of_YL rfl h.1 E (by omega)
  · intro o ho
    obtain ⟨out, req, qc, rfl, hqc, hr⟩ := support_of_Good _ _ [] 0 hG (by simp) o ho
    exact ⟨out, req, qc, rfl, by omega, hr⟩
theorem lawB (hB : Bnd R A G N b u W S F Q P1 P2 Pq Vb) :
    (RoundL false R A G N b u [] (basisRounds n b u)).map (fun o => o.bind (decMat n)) =
      basisLaw R A G N b u := by
  rw [RoundL, axisL, ← iid_map, PMF.bind_map, PMF.map_bind, basisLaw]
  rw [← PMF.bind_pure_comp]
  congr 1; funext xs
  simp only [Function.comp_apply, List.nil_append, FinL]
  rw [finishL_spec G hB.hG]
  rcases finishBasis G xs with _ | V
  · simp [PMF.pure_map, decMat_nil hB.hn]
  · simp [PMF.pure_map, decMat_encMat]
theorem lawS (hB : Bnd R A G N b u W S F Q P1 P2 Pq Vb) :
    (RoundL true R A G N b u [] (basisRounds n b u)).map (fun o => o.bind (decVec n)) =
      samplerLaw R A G N b u := by
  rw [RoundL, axisL, ← iid_map, PMF.bind_map, PMF.map_bind, samplerLaw, basisLaw, PMF.bind_map]
  congr 1; funext xs
  simp only [Function.comp_apply, List.nil_append, FinL]
  rw [finishL_spec G hB.hG]
  rcases finishBasis G xs with _ | V
  · simp [PMF.pure_map, decVec_nil hB.hn]
  · simp only [Option.map_some, if_true, sampleGivenBasis, AttL, Nat.sub_zero, PMF.map_comp]
    congr 1
    funext o
    rcases o with _ | j
    · simp [outAtt, decVec_nil hB.hn]
    · simp [outAtt, basisUnitL_spec, decVec_encInts]
end main
end
end LBS
end ZLIPPadding.Padding.ZL
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL
namespace LBS
open ZLIPPadding.Padding
noncomputable section
open Classical
theorem poly_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum; intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)
theorem mem_matEntries {m : ℕ} (M : ZMat m) (i j : Fin m) : M i j ∈ matEntries M := by
  exact List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, List.mem_ofFn.2 ⟨j, rfl⟩⟩
theorem of_mem_matEntries {m : ℕ} {M : ZMat m} {z : ℤ} (h : z ∈ matEntries M) : ∃ i j, M i j = z := by
  obtain ⟨l, hl, hz⟩ := List.mem_flatten.1 h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hz
  exact ⟨i, j, rfl⟩
theorem mem_vecEntries {m : ℕ} (v : ZVec m) (i : Fin m) : v i ∈ vecEntries v := by
  exact List.mem_ofFn.2 ⟨i, rfl⟩
theorem entry_lt {m : ℕ} (M : ZMat m) (i j : Fin m) :
    (M i j).natAbs < 2 ^ (encInts (matEntries M)).length :=
  natAbs_lt_of_encInt (encInt_le_encInts (mem_matEntries M i j))
theorem ventry_lt {m : ℕ} (v : ZVec m) (i : Fin m) : (v i).natAbs < 2 ^ (encVec v).length :=
  natAbs_lt_of_encInt (encInt_le_encInts (mem_vecEntries v i))
theorem mulVec_natAbs_le {m : ℕ} (M : ZMat m) (v : ZVec m) {B C : ℕ} (hM : ∀ i j, (M i j).natAbs ≤ B)
    (hv : ∀ j, (v j).natAbs ≤ C) (i : Fin m) : ((M.mulVec v) i).natAbs ≤ m * (B * C) := by
  simp only [Matrix.mulVec, dotProduct]
  refine le_trans (Int.natAbs_sum_le _ _) ?_
  calc ∑ j, (M i j * v j).natAbs ≤ ∑ _j : Fin m, B * C := by
        apply Finset.sum_le_sum; intro j _
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hM i j) (hv j)
    _ = m * (B * C) := by simp
theorem vb_bound {n N : ℕ} (H' U' : ZMat n) (U : ZMat N) (q : ZVec N) (a : ZVec n)
    {P1 P2 Pq : ℕ} (h1 : (encInts (matEntries U')).length ≤ P1) (h2 : (encInts (matEntries U)).length ≤ P2)
    (hq : (encVec q).length ≤ Pq) (hs : screen H' (project (U.mulVec q)) = some a) :
    (encOptL (some (vecEntries (U'.mulVec a)))).length ≤
      1 + n * (2 * (n + N + P1 + P2 + Pq + 1) + 2) := by
  have hU : ∀ i j, (U i j).natAbs ≤ 2 ^ P2 := fun i j =>
    le_trans (entry_lt U i j).le (Nat.pow_le_pow_right (by norm_num) h2)
  have hQ : ∀ j, (q j).natAbs ≤ 2 ^ Pq := fun j =>
    le_trans (ventry_lt q j).le (Nat.pow_le_pow_right (by norm_num) hq)
  have hU' : ∀ i j, (U' i j).natAbs ≤ 2 ^ P1 := fun i j =>
    le_trans (entry_lt U' i j).le (Nat.pow_le_pow_right (by norm_num) h1)
  have hc : ∀ i, ((U.mulVec q) i).natAbs ≤ N * (2 ^ P2 * 2 ^ Pq) := mulVec_natAbs_le U q hU hQ
  have hp : ∀ i, ((project (n := n) (U.mulVec q)) i).natAbs ≤ N * (2 ^ P2 * 2 ^ Pq) := by
    intro i; simp only [project]; split_ifs
    · exact hc _
    · simp
  have ha : ∀ i, (a i).natAbs ≤ N * (2 ^ P2 * 2 ^ Pq) := by
    intro i
    unfold screen at hs
    split_ifs at hs
    obtain rfl := Option.some.inj hs
    simp only [primitive]
    exact le_trans (Int.natAbs_ediv_le_natAbs _ _) (hp i)
  have hv : ∀ i, ((U'.mulVec a) i).natAbs ≤ n * (2 ^ P1 * (N * (2 ^ P2 * 2 ^ Pq))) :=
    mulVec_natAbs_le U' a hU' ha
  have hX : n * (2 ^ P1 * (N * (2 ^ P2 * 2 ^ Pq))) < 2 ^ (n + N + P1 + P2 + Pq + 1) := by
    have e1 : n < 2 ^ n := Nat.lt_two_pow_self
    have e2 : N < 2 ^ N := Nat.lt_two_pow_self
    have : n * (2 ^ P1 * (N * (2 ^ P2 * 2 ^ Pq))) ≤ 2 ^ n * (2 ^ P1 * (2 ^ N * (2 ^ P2 * 2 ^ Pq))) := by
      apply Nat.mul_le_mul e1.le; apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_right; exact e2.le
    calc _ ≤ 2 ^ n * (2 ^ P1 * (2 ^ N * (2 ^ P2 * 2 ^ Pq))) := this
      _ = 2 ^ (n + N + P1 + P2 + Pq) := by simp only [← pow_add]; ring_nf
      _ < 2 ^ (n + N + P1 + P2 + Pq + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hent : ∀ z ∈ vecEntries (U'.mulVec a), (encInt z).length ≤ 2 * (n + N + P1 + P2 + Pq + 1) + 2 := by
    intro z hz
    simp only [vecEntries, List.mem_ofFn] at hz
    obtain ⟨i, rfl⟩ := hz
    exact encInt_le_of_lt (lt_of_le_of_lt (hv i) hX)
  have := encInts_le hent
  simp only [vecEntries, List.length_ofFn] at this
  simp only [encOptL, List.length_cons]
  simp only [vecEntries] at this ⊢
  omega
theorem padGram_entries {n : ℕ} (H' : ZMat n) (N : ℕ) :
    (encInts (matEntries (padGram H' N))).length ≤ N * N * ((encInts (matEntries H')).length + 4) := by
  have hent : ∀ z ∈ matEntries (padGram H' N), (encInt z).length ≤ (encInts (matEntries H')).length + 4 := by
    intro z hz
    obtain ⟨i, j, rfl⟩ := of_mem_matEntries hz
    simp only [padGram]
    split_ifs with h1 h2 h3
    · have := encInt_le_encInts (mem_matEntries H' ⟨i.val, h1⟩ ⟨j.val, h2⟩); omega
    · simp [encInt, encNat]
    · simp [encInt, encNat]
    · simp [encInt, encNat]
  have := encInts_le hent
  rw [length_matEntries] at this
  exact this
theorem length_encRequest {n : ℕ} (G : ZMat n) (a c : ℕ) :
    (encRequest G a c).length = (encGram G).length + (encNat a).length + (encNat c).length := by
  simp only [encRequest, encGram, List.length_append]; omega
theorem trialsZ_le (n N num den limit : ℕ) : trialsZ n N num den limit ≤ limit := by
  unfold trialsZ
  generalize hf : List.find? _ (List.range (limit + 1)) = o
  rcases o with _ | t
  · simp
  · have := List.mem_of_find?_eq_some hf
    simp only [List.mem_range] at this
    simp only [Option.getD_some]; omega
theorem log2_le {x : ℕ} (hx : 0 < x) : (2 * x - 1).log2 + 1 ≤ 2 * x := by
  have h : 2 * x - 1 ≠ 0 := by omega
  · have := (Nat.log2_lt h).2 (Nat.lt_two_pow_self (n := 2 * x - 1)); omega
end
end LBS
end ZLIPPadding.Padding.ZL
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL
namespace LBS
open ZLIPPadding.Padding
noncomputable section
open Classical
theorem gamma_sq_le {n N : ℕ} {Γ : ℕ → ℝ} (hn : 0 < n) (hN : 0 < N) (hΓ1 : 1 ≤ Γ N)
    (h : (n : ℝ) * Γ N ^ 2 / (N : ℝ) ≤ 1 / 4) : Γ N ^ 2 ≤ (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ hN'] at h
  nlinarith [sq_nonneg (Γ N)]
theorem basisRounds_le {n b u s : ℕ} (hn : n ≤ s) (hb : b ≤ s) (hu : u ≤ s) (hs : 1 ≤ s) :
    basisRounds n b u ≤ 104 * s ^ 2 := by
  unfold basisRounds
  have : 8 * n * (b + u + n + 10) ≤ 8 * s * (3 * s + 10 * s) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith
theorem trialsB_le {n N b u s : ℕ} (hn : n ≤ s) (hN : N ≤ s) (hb : b ≤ s) (hu : u ≤ s) (hs : 1 ≤ s) :
    trialsB n N b u ≤ 1440 * s ^ 3 := by
  have h1 := trialsZ_le n N u (2 ^ (b + 1) * (64 * n * basisRounds n b u))
    (8 * N * (b + u + 64 * n + basisRounds n b u + 10))
  have hM := basisRounds_le hn hb hu hs
  have h2 : 8 * N * (b + u + 64 * n + basisRounds n b u + 10) ≤ 8 * s * (76 * s ^ 2 + 104 * s ^ 2) := by
    apply Nat.mul_le_mul (by omega)
    have : s ≤ s ^ 2 := by nlinarith
    omega
  unfold trialsB
  nlinarith
theorem mkBnd {Γ : ℕ → ℝ} {R : RandomizerCode} (hR : FiniteImplementation R) {D : DimensionCode}
    (hD : DimensionImplementation Γ D) {Pa : Polynomial ℕ}
    (hPa : ∀ (N : ℕ) (H : ZMat N) (q : ZVec N), ValidGram H → (qnorm H q : ℝ) ≤ N →
      (encVec q).length ≤ Pa.eval (N + (encMat H).length))
    {n : ℕ} {G : ZMat n} (hG : ValidGram G) {A : Oracle} (hA : CorrectOracle Γ A) (b u : ℕ)
    {N s P1 P2 Pq K : ℕ} (hN : N = D.dimension n) (hs : s = sizeParameter G N b u)
    (hP1 : P1 = R.clock.eval (34 * s)) (hP2 : P2 = R.clock.eval (s ^ 2 * (P1 + 4) + 11 * s + 2))
    (hPq : Pq = Pa.eval (s + P2)) (hK : K = s + P1 + P2 + Pq + 10) :
    Bnd R A G N b u (10000 * K ^ 5) (60 * (10000 * K ^ 5) + 40) (P1 + P2 + D.clock.eval (s + 1))
      ((2 * s + P2 + 2) ^ 3 + Pq) P1 P2 Pq (10 * K ^ 2) ∧
    D.clock.eval (n + 1) ≤ P1 + P2 + D.clock.eval (s + 1) ∧
    Tr0 n N b u + 5 ≤ 400000 * K ^ 5 := by
  have hn : 0 < n := hG.1
  obtain ⟨hnN, hΓ1, hΓ2, -⟩ := hD.2.2.2 n hn
  rw [← hN] at hnN hΓ1 hΓ2
  have hN0 : 0 < N := by omega
  have hsd : s = (encGram G).length + N + b + u + 1 := by rw [hs]; rfl
  have hgs : (encGram G).length + 1 ≤ s := by omega
  have hNs : N ≤ s := by omega
  have hns : n ≤ s := by omega
  have hbs : b ≤ s := by omega
  have hus : u ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have hK1 : 10 ≤ K := by omega
  have hsK : s ≤ K := by omega
  have hP1K : P1 ≤ K := by omega
  have hP2K : P2 ≤ K := by omega
  have hPqK : Pq ≤ K := by omega
  have k15 : K ≤ K ^ 5 := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have k25 : K ^ 2 ≤ K ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have k35 : K ^ 3 ≤ K ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have k45 : K ^ 4 ≤ K ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have k12 : K ≤ K ^ 2 := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
  have hss : s ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hsK 2
  have hs3 : s ^ 3 ≤ K ^ 3 := Nat.pow_le_pow_left hsK 3
  have hencn : (encNat n).length ≤ (encGram G).length := by simp [encGram]
  have hM := basisRounds_le hns hbs hus hs1
  have hTB := trialsB_le hns hNs hbs hus hs1
  have hpadE : ∀ H' : ZMat n, (encInts (matEntries H')).length ≤ P1 →
      (encGram (padGram H' N)).length ≤ 2 * s + 1 + s ^ 2 * (P1 + 4) := by
    intro H' hH'
    have h1 := padGram_entries H' N
    have h2 : N * N * ((encInts (matEntries H')).length + 4) ≤ s ^ 2 * (P1 + 4) := by
      rw [sq]; exact Nat.mul_le_mul (Nat.mul_le_mul hNs hNs) (by omega)
    have h3 := length_encNat_le N
    simp only [encGram, encMat, List.length_append]
    omega
  have hsP : s ^ 2 * (P1 + 4) ≤ K ^ 3 + 4 * K ^ 2 := by
    have : s ^ 2 * (P1 + 4) ≤ K ^ 2 * (K + 4) := Nat.mul_le_mul hss (by omega)
    have e : K ^ 2 * (K + 4) = K ^ 3 + 4 * K ^ 2 := by ring
    omega
  refine ⟨⟨hn, hnN, hG, hR, le_refl _, ?_, ?_, ?_, ?_, ?_, by omega, by omega, by omega, ?_,
    by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, by omega, by omega, by omega, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · 
    rw [hP1]; unfold randomFuel; apply poly_mono; omega
  · 
    intro H' hH'
    rw [hP2]; unfold randomFuel; apply poly_mono
    have := hpadE H' hH'; omega
  · 
    intro H' hH'
    rw [length_encRequest]
    have := hpadE H' hH'
    have h1 := length_encNat_le (8 * N)
    have h2 : (encNat 0).length = 1 := by simp [encNat]
    omega
  · 
    intro H q hV hq hH
    have hqn : (qnorm H q : ℝ) ≤ N :=
      le_trans (hA N H hV q hq).2 (gamma_sq_le hn hN0 hΓ1 hΓ2)
    rw [hPq]
    exact le_trans (hPa N H q hV hqn) (poly_mono _ (by simp only [encMat]; omega))
  · 
    intro H' U' U q a h1 h2 h3 h4
    have := vb_bound H' U' U q a h1 h2 h3 h4
    have e1 : n * (2 * (n + N + P1 + P2 + Pq + 1) + 2) ≤ K * (4 * K + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have e2 : K * (4 * K + 2) = 4 * K ^ 2 + 2 * K := by ring
    omega
  · 
    have := Nat.pow_le_pow_left (show 2 * N + P2 + 2 ≤ 2 * s + P2 + 2 by omega) 3
    omega
  · 
    have : 1440 * s ^ 3 ≤ 1440 * K ^ 5 := by omega
    omega
  · 
    have h1 : basisRounds n b u * (2 * (10 * K ^ 2) + 1) + basisRounds n b u ≤
        104 * K ^ 2 * (20 * K ^ 2 + 2) := by
      have : basisRounds n b u ≤ 104 * K ^ 2 := by omega
      have e : basisRounds n b u * (2 * (10 * K ^ 2) + 1) + basisRounds n b u =
        basisRounds n b u * (20 * K ^ 2 + 2) := by ring
      rw [e]; exact Nat.mul_le_mul_right _ this
    have e2 : 104 * K ^ 2 * (20 * K ^ 2 + 2) = 2080 * K ^ 4 + 208 * K ^ 2 := by ring
    omega
  · 
    omega
  · 
    rw [length_encRequest]
    have := length_encNat_le b; have := length_encNat_le u; omega
  · 
    rw [length_encRequest]
    have := length_encNat_le (32 * n); have h2 : (encNat 0).length = 1 := by simp [encNat]
    omega
  · 
    omega
  · 
    have := log2_le hn; omega
  · 
    have e1 : n * (n * n * (10 * K ^ 2 + 2) + 2) + n * n * (10 * K ^ 2 + 2) ≤
        K * (K * K * (10 * K ^ 2 + 2) + 2) + K * K * (10 * K ^ 2 + 2) := by
      have hnK : n ≤ K := by omega
      apply Nat.add_le_add
      · exact Nat.mul_le_mul hnK (Nat.add_le_add_right (Nat.mul_le_mul_right _
          (Nat.mul_le_mul hnK hnK)) _)
      · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hnK hnK)
    have e2 : K * (K * K * (10 * K ^ 2 + 2) + 2) + K * K * (10 * K ^ 2 + 2) =
        10 * K ^ 5 + 10 * K ^ 4 + 2 * K ^ 3 + 2 * K ^ 2 + 2 * K := by ring
    omega
  · 
    have := poly_mono D.clock (show n + 1 ≤ s + 1 by omega); omega
  · 
    unfold Tr0
    have hL := log2_le hn
    have h1 : basisRounds n b u * (2 * trialsB n N b u + 1) ≤ 104 * K ^ 2 * (2880 * K ^ 3 + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (b - 3) * ((2 * n - 1).log2 + 2) ≤ K * (2 * K + 1) := Nat.mul_le_mul (by omega) (by omega)
    have e1 : 104 * K ^ 2 * (2880 * K ^ 3 + 1) = 299520 * K ^ 5 + 104 * K ^ 2 := by ring
    have e2 : K * (2 * K + 1) = 2 * K ^ 2 + K := by ring
    omega
end
end LBS
end ZLIPPadding.Padding.ZL
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL
namespace LBS
open ZLIPPadding.Padding
noncomputable section
open Classical
open Polynomial
theorem final_generic (Γ : ℕ → ℝ) (R : RandomizerCode) (hR : FiniteImplementation R) (D : DimensionCode)
    (hD : DimensionImplementation Γ D) :
    ∃ cE cS cF cQ : Polynomial ℕ, ∀ (n : ℕ) (G : ZMat n), ValidGram G → ∀ A : Oracle,
      CorrectOracle Γ A → ∀ b u : ℕ, ∀ sm : Bool,
      ElOK (ctrlBS sm) R.code D.code (fR R) (fD D) A (cS.eval (sizeParameter G (D.dimension n) b u))
        (cF.eval (sizeParameter G (D.dimension n) b u)) (cE.eval (sizeParameter G (D.dimension n) b u))
        (false :: encRequest G b u) ∧
      (absRun (ctrlBS sm) R.code D.code (fR R) (fD D) A (cE.eval (sizeParameter G (D.dimension n) b u))
        (false :: encRequest G b u) [] 0).map (Option.map Prod.fst) =
          RoundL sm R A G (D.dimension n) b u [] (basisRounds n b u) ∧
      (∀ o ∈ (absRun (ctrlBS sm) R.code D.code (fR R) (fD D) A
          (cE.eval (sizeParameter G (D.dimension n) b u)) (false :: encRequest G b u) [] 0).support,
        ∃ out req qc, o = some (out, req, qc) ∧ qc ≤ cQ.eval (sizeParameter G (D.dimension n) b u) ∧
          ∀ H ∈ req, H.1 = D.dimension n ∧ ValidGram H.2) ∧
      (RoundL false R A G (D.dimension n) b u [] (basisRounds n b u)).map (fun o => o.bind (decMat n)) =
        basisLaw R A G (D.dimension n) b u ∧
      (RoundL true R A G (D.dimension n) b u [] (basisRounds n b u)).map (fun o => o.bind (decVec n)) =
        samplerLaw R A G (D.dimension n) b u := by
  obtain ⟨Pa, hPa⟩ := answer_size
  let p1 : Polynomial ℕ := R.clock.comp (34 * X)
  let p2 : Polynomial ℕ := R.clock.comp (X ^ 2 * (p1 + 4) + 11 * X + 2)
  let pq : Polynomial ℕ := Pa.comp (X + p2)
  let kk : Polynomial ℕ := X + p1 + p2 + pq + 10
  let pQ : Polynomial ℕ := (2 * X + p2 + 2) ^ 3 + pq
  refine ⟨400000 * kk ^ 5, 60 * (10000 * kk ^ 5) + 40, p1 + p2 + D.clock.comp (X + 1),
    400000 * kk ^ 5 * pQ, ?_⟩
  intro n G hG A hA b u sm
  set s := sizeParameter G (D.dimension n) b u with hs
  have e1 : p1.eval s = R.clock.eval (34 * s) := by simp [p1, eval_comp]
  have e2 : p2.eval s = R.clock.eval (s ^ 2 * (p1.eval s + 4) + 11 * s + 2) := by
    simp [p2, eval_comp]
  have e3 : pq.eval s = Pa.eval (s + p2.eval s) := by simp [pq, eval_comp]
  have e4 : kk.eval s = s + p1.eval s + p2.eval s + pq.eval s + 10 := by simp [kk]
  have e5 : pQ.eval s = (2 * s + p2.eval s + 2) ^ 3 + pq.eval s := by simp [pQ]
  have eE : (400000 * kk ^ 5).eval s = 400000 * (kk.eval s) ^ 5 := by simp
  have eS : (60 * (10000 * kk ^ 5) + 40).eval s = 60 * (10000 * (kk.eval s) ^ 5) + 40 := by simp
  have eF : (p1 + p2 + D.clock.comp (X + 1)).eval s = p1.eval s + p2.eval s + D.clock.eval (s + 1) := by
    simp [eval_comp]
  have eQ : (400000 * kk ^ 5 * pQ).eval s = 400000 * (kk.eval s) ^ 5 * pQ.eval s := by simp
  obtain ⟨hB, hFD, hE⟩ := mkBnd hR hD hPa hG hA b u (N := D.dimension n) (s := s) rfl hs e1 (by rw [e2, e1])
    e3 e4
  obtain ⟨h1, h2, h3⟩ := main_abstract hB hD rfl hFD sm hE
  rw [eE, eS, eF, eQ, e5]
  exact ⟨h1, h2, h3, lawB hB, lawS hB⟩
end
end LBS
theorem ctrlB_law (Γ : ℕ → ℝ) (hΓ : ∀ d : ℕ, 0 < d → 1 ≤ Γ d) (R : RandomizerCode)
    (hR : FiniteImplementation R) (D : DimensionCode) (hD : DimensionImplementation Γ D) :
    ∃ cE cS cF cQ : Polynomial ℕ, ∀ (n : ℕ) (G : ZMat n), ValidGram G → ∀ A : Oracle,
      CorrectOracle Γ A → ∀ b u : ℕ,
      let N := D.dimension n
      let s := sizeParameter G N b u
      let x0 := false :: encRequest G b u
      ElOK ctrlB R.code D.code (fR R) (fD D) A (cS.eval s) (cF.eval s) (cE.eval s) x0 ∧
      (absRun ctrlB R.code D.code (fR R) (fD D) A (cE.eval s) x0 [] 0).map (outDec (decMat n)) =
        basisLaw R A G N b u ∧
      ∀ o ∈ (absRun ctrlB R.code D.code (fR R) (fD D) A (cE.eval s) x0 [] 0).support,
        ∃ out req qc, o = some (out, req, qc) ∧ qc ≤ cQ.eval s ∧
          ∀ H ∈ req, H.1 = N ∧ ValidGram H.2 := by
  obtain ⟨cE, cS, cF, cQ, h⟩ := LBS.final_generic Γ R hR D hD
  refine ⟨cE, cS, cF, cQ, ?_⟩
  intro n G hG A hA b u N s x0
  obtain ⟨h1, h2, h3, h4, -⟩ := h n G hG A hA b u false
  refine ⟨h1, ?_, h3⟩
  rw [LBS.outDec_eq]
  exact (congrArg (fun μ => μ.map fun o => o.bind (decMat n)) h2).trans h4
theorem ctrlS_law (Γ : ℕ → ℝ) (hΓ : ∀ d : ℕ, 0 < d → 1 ≤ Γ d) (R : RandomizerCode)
    (hR : FiniteImplementation R) (D : DimensionCode) (hD : DimensionImplementation Γ D) :
    ∃ cE cS cF cQ : Polynomial ℕ, ∀ (n : ℕ) (G : ZMat n), ValidGram G → ∀ A : Oracle,
      CorrectOracle Γ A → ∀ b u : ℕ,
      let N := D.dimension n
      let s := sizeParameter G N b u
      let x0 := false :: encRequest G b u
      ElOK ctrlS R.code D.code (fR R) (fD D) A (cS.eval s) (cF.eval s) (cE.eval s) x0 ∧
      (absRun ctrlS R.code D.code (fR R) (fD D) A (cE.eval s) x0 [] 0).map (outDec (decVec n)) =
        samplerLaw R A G N b u ∧
      ∀ o ∈ (absRun ctrlS R.code D.code (fR R) (fD D) A (cE.eval s) x0 [] 0).support,
        ∃ out req qc, o = some (out, req, qc) ∧ qc ≤ cQ.eval s ∧
          ∀ H ∈ req, H.1 = N ∧ ValidGram H.2 := by
  obtain ⟨cE, cS, cF, cQ, h⟩ := LBS.final_generic Γ R hR D hD
  refine ⟨cE, cS, cF, cQ, ?_⟩
  intro n G hG A hA b u N s x0
  obtain ⟨h1, h2, h3, -, h5⟩ := h n G hG A hA b u true
  refine ⟨h1, ?_, h3⟩
  rw [LBS.outDec_eq]
  exact (congrArg (fun μ => μ.map fun o => o.bind (decVec n)) h2).trans h5
end ZLIPPadding.Padding.ZL
end


