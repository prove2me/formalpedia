-- Prove2me | Definitions.hex_fd.hex_5f.Def_HRC_GF1
-- name    : HRC_GF1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T15:57:18.93418+00:00
-- url     : https://prove2.me/theorems/fd5fe331-8775-54d8-9dd1-705784cee6be
-- title:
--   Hypergraph recovery library, part GF1 (binary fields, syndrome decoding)
-- statement:
--   Part `HRC_GF1` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   **Component GF (binary fields).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. Computable cyclotomic binary fields $\mathrm{GF}(2^{2\cdot 3^l}) = \mathbb{F}_2[X]/(X^{2\cdot 3^l}+X^{3^l}+1)$ represented as bit lists: the bit-list arithmetic, its correctness (the representation map is a ring homomorphism onto a field), tower embeddings between levels, and the choice of the level for a required field size.
--
--   **Component SYN (syndrome decoding).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. Syndrome decoding: a computable field structure on bit lists, BCH-type labels and their decoder (Lemma A.2), sparse recovery from power syndromes by trace splitting (Theorem A.3), and recovery of a sparse full cut (Theorem A.6), instantiated over the cyclotomic binary fields.
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.GF.Defs`: Cyclotomic binary fields GF(2^{2·3^l}) — computable bit-list algorithms
--
--   - `Solutions.GF.Field`: The field `F l = F₂[X]/(Φ_l)`, `Φ_l = X^{2·3^l} + X^{3^l} + 1 = cyclotomic (3^{l+1})` over `ZMod 2`
--
--   - `Solutions.GF.Arith`: Correctness of the bit-list arithmetic: `toF` is a homomorphism on valid (length `d l`) lists.
--
--   - `Solutions.GF.Tower`: Tower embeddings `GF(2^{d a}) ↪ GF(2^{d b})` (`a ≤ b`) and subfield coordinates
--
--   - `Solutions.GF.Level`: `gfLevel t`: the least level `l` with `t ≤ d l`, and `d (gfLevel t) ≤ 3t+3`.
--
--   - `Solutions.GF.All`
--
--   - `Solutions.SYN.GFld`: SYN/GFld — a computable `Field` structure on bit lists `GF(2^{d l})`
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf; finite-field arithmetic used by the sketches of Appendices A and B; Appendix A, Lemma A.2, Theorems A.3 and A.6

import Mathlib

section
namespace HypRecov.GF
def d (l : ℕ) : ℕ := 2 * 3 ^ l
def gfZero (l : ℕ) : List Bool := List.replicate (d l) false
def gfOne (l : ℕ) : List Bool := true :: List.replicate (d l - 1) false
def gfAdd (a b : List Bool) : List Bool := List.zipWith xor a b
def gfMask (l : ℕ) : List Bool := (List.range (d l)).map (fun i => i == 0 || i == 3 ^ l)
def gfMulX (l : ℕ) (a : List Bool) : List Bool :=
  if a.getD (d l - 1) false then gfAdd (false :: a.take (d l - 1)) (gfMask l)
  else false :: a.take (d l - 1)
def gfMul (l : ℕ) (a b : List Bool) : List Bool :=
  b.foldr (fun bit acc => gfAdd (if bit then a else gfZero l) (gfMulX l acc)) (gfZero l)
def gfSq (l : ℕ) (a : List Bool) : List Bool := gfMul l a a
def gfPow (l : ℕ) (a : List Bool) (e : ℕ) : List Bool :=
  (Nat.bits e).foldr (fun bit acc => if bit then gfMul l (gfSq l acc) a else gfSq l acc) (gfOne l)
def gfInv (l : ℕ) (a : List Bool) : List Bool := gfPow l a (2 ^ d l - 2)
def gfEq (a b : List Bool) : Bool := a == b
def gfOfNat (l : ℕ) (x : ℕ) : List Bool := (List.range (d l)).map (fun i => x.testBit i)
def gfToNat (a : List Bool) : ℕ := a.foldr (fun b n => (if b then 1 else 0) + 2 * n) 0
def gfEmb (a b : ℕ) (x : List Bool) : List Bool :=
  (List.range (d b)).map (fun j => if j % 3 ^ (b - a) = 0 then x.getD (j / 3 ^ (b - a)) false
    else false)
def gfCoord (a b : ℕ) (y : List Bool) (j : ℕ) : List Bool :=
  (List.range (d a)).map (fun i => y.getD (i * 3 ^ (b - a) + j) false)
def gfCoords (a b : ℕ) (y : List Bool) : List (List Bool) :=
  (List.range (3 ^ (b - a))).map (gfCoord a b y)
def gfInterleave (a b : ℕ) (cs : List (List Bool)) : List Bool :=
  (List.range (d b)).map (fun n => (cs.getD (n % 3 ^ (b - a)) []).getD (n / 3 ^ (b - a)) false)
def gfLevel (t : ℕ) : ℕ :=
  (List.range t).foldr (fun l acc => if t ≤ 2 * 3 ^ l then l else acc) t
end HypRecov.GF

end
section
open Polynomial
namespace HypRecov.GF
theorem two_coprime (l : ℕ) : Nat.Coprime 2 (3 ^ (l + 1)) :=
  Nat.Coprime.pow_right _ (by norm_num)
theorem zmod_two_pow_eq_one {m k : ℕ} (h : (2 : ZMod m) ^ k = 1) : m ∣ 2 ^ k - 1 := by
  have h' : ((1 : ℕ) : ZMod m) = ((2 ^ k : ℕ) : ZMod m) := by push_cast; exact h.symm
  rw [ZMod.natCast_eq_natCast_iff] at h'
  exact (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mp h'
theorem two_orderOf (l : ℕ) :
    orderOf (ZMod.unitOfCoprime 2 (two_coprime l)) = 2 * 3 ^ l := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by positivity)
  · apply Units.ext
    simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
    have h := Nat.ModEq.pow_totient (two_coprime l)
    rw [Nat.totient_prime_pow (by norm_num) (by omega)] at h
    simp only [Nat.add_sub_cancel] at h
    have h' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    push_cast at h'
    rw [show 2 * 3 ^ l = 3 ^ l * (3 - 1) by omega]
    exact h'
  · intro p hp hpd h
    have h2 := congrArg Units.val h
    simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at h2
    have hdvd := zmod_two_pow_eq_one h2
    rcases (Nat.Prime.dvd_mul hp).mp hpd with h2p | h3p
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2p
      subst hp2
      have hodd : Odd (3 ^ l) := Odd.pow (by decide)
      obtain ⟨k, hk⟩ := hodd
      have h3 : 3 ∣ 2 ^ (2 * 3 ^ l / 2) - 1 :=
        dvd_trans (dvd_pow_self 3 (by omega)) hdvd
      rw [show 2 * 3 ^ l / 2 = 3 ^ l by omega, hk, pow_succ, pow_mul] at h3
      have : (2 ^ 2) ^ k * 2 % 3 = 2 := by
        rw [Nat.mul_mod, Nat.pow_mod]; norm_num
      omega
    · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3p)
      subst hp3
      have hl : l ≠ 0 := by rintro rfl; norm_num at h3p
      obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
      rw [show 2 * 3 ^ (j + 1) / 3 = 2 * 3 ^ j by rw [pow_succ]; omega, pow_mul] at hdvd
      norm_num at hdvd
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have hv := padicValNat.pow_sub_pow (x := 4) (y := 1) (p := 3) (by decide) (by norm_num)
        (by norm_num) (by norm_num) (n := 3 ^ j) (by positivity)
      simp only [one_pow, padicValNat.prime_pow] at hv
      norm_num at hv
      have hne : 4 ^ 3 ^ j - 1 ≠ 0 := by
        have : 1 < 4 ^ 3 ^ j := Nat.one_lt_pow (by positivity) (by norm_num)
        omega
      have := (padicValNat_dvd_iff_le hne).mp hdvd
      omega
noncomputable def Phi (l : ℕ) : (ZMod 2)[X] := X ^ (2 * 3 ^ l) + X ^ (3 ^ l) + 1
theorem Phi_eq_cyclotomic (l : ℕ) : Phi l = cyclotomic (3 ^ (l + 1)) (ZMod 2) := by
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_three]
  simp [Finset.sum_range_succ, Phi, ← pow_mul]
  ring
theorem phi_irreducible (l : ℕ) : Irreducible (Phi l) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpn : ¬ 2 ∣ 3 ^ (l + 1) := by
    intro h; have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h; norm_num at this
  rw [Phi_eq_cyclotomic]
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree hpn dvd_rfl
  rw [natDegree_cyclotomic, Nat.totient_prime_pow Nat.prime_three (by omega)]
  have := two_orderOf l
  simp only [Nat.add_sub_cancel]
  convert this.symm using 1
  omega
instance instFactIrreducible (l : ℕ) : Fact (Irreducible (Phi l)) := ⟨phi_irreducible l⟩
theorem Phi_monic (l : ℕ) : (Phi l).Monic := by
  unfold Phi; monicity!
theorem Phi_natDegree (l : ℕ) : (Phi l).natDegree = d l := by
  unfold Phi d; compute_degree!
theorem Phi_ne_zero (l : ℕ) : Phi l ≠ 0 := (Phi_monic l).ne_zero
theorem d_pos (l : ℕ) : 0 < d l := by unfold d; positivity
theorem two_le_d (l : ℕ) : 2 ≤ d l := by unfold d; have := Nat.one_le_pow l 3 (by norm_num); omega
abbrev F (l : ℕ) := AdjoinRoot (Phi l)
instance instFiniteF (l : ℕ) : Finite (F l) := by
  have := (Phi_monic l).finite_adjoinRoot
  exact Module.finite_of_finite (ZMod 2)
noncomputable instance instFintypeF (l : ℕ) : Fintype (F l) := Fintype.ofFinite _
instance instCharPF (l : ℕ) : CharP (F l) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (F l)).injective 2
theorem finrank_F (l : ℕ) : Module.finrank (ZMod 2) (F l) = d l := by
  rw [(AdjoinRoot.powerBasis (Phi_ne_zero l)).finrank, AdjoinRoot.powerBasis_dim, Phi_natDegree]
theorem card_F (l : ℕ) : Fintype.card (F l) = 2 ^ d l := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, finrank_F]
theorem natCard_F (l : ℕ) : Nat.card (F l) = 2 ^ d l := by
  rw [Nat.card_eq_fintype_card, card_F]
noncomputable def polyOf : List Bool → (ZMod 2)[X]
  | [] => 0
  | b :: bs => (if b then 1 else 0) + X * polyOf bs
@[simp] theorem polyOf_nil : polyOf [] = 0 := rfl
@[simp] theorem polyOf_cons (b : Bool) (bs : List Bool) :
    polyOf (b :: bs) = (if b then 1 else 0) + X * polyOf bs := rfl
theorem coeff_polyOf (bs : List Bool) (n : ℕ) :
    (polyOf bs).coeff n = if bs.getD n false then 1 else 0 := by
  induction bs generalizing n with
  | nil => simp
  | cons b bs ih =>
    cases n with
    | zero => cases b <;> simp
    | succ n => cases b <;> simp [coeff_X_mul, ih, coeff_one]
theorem polyOf_append (l₁ l₂ : List Bool) :
    polyOf (l₁ ++ l₂) = polyOf l₁ + X ^ l₁.length * polyOf l₂ := by
  induction l₁ with
  | nil => simp
  | cons b bs ih => simp [ih, pow_succ]; ring
theorem polyOf_replicate_false (n : ℕ) : polyOf (List.replicate n false) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]
theorem degree_polyOf_lt (bs : List Bool) : (polyOf bs).degree < bs.length := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_polyOf, List.getD_eq_default _ _ hm]
  simp
theorem polyOf_inj {a b : List Bool} (hl : a.length = b.length) (h : polyOf a = polyOf b) :
    a = b := by
  apply List.ext_getElem hl
  intro n h1 h2
  have := congrArg (fun p => p.coeff n) h
  simp only [coeff_polyOf, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  revert this
  cases a[n] <;> cases b[n] <;> simp
noncomputable def toF (l : ℕ) (bs : List Bool) : F l := AdjoinRoot.mk (Phi l) (polyOf (bs.take (d l)))
theorem toF_eq_mk {l : ℕ} {bs : List Bool} (h : bs.length = d l) :
    toF l bs = AdjoinRoot.mk (Phi l) (polyOf bs) := by
  rw [toF, List.take_of_length_le (by omega)]
theorem toF_injective {l : ℕ} {a b : List Bool} (ha : a.length = d l) (hb : b.length = d l)
    (h : toF l a = toF l b) : a = b := by
  rw [toF_eq_mk ha, toF_eq_mk hb, AdjoinRoot.mk_eq_mk] at h
  have hdeg : (polyOf a - polyOf b).degree < (Phi l).degree := by
    rw [degree_eq_natDegree (Phi_ne_zero l), Phi_natDegree]
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · simpa [ha] using degree_polyOf_lt a
    · simpa [hb] using degree_polyOf_lt b
  have := eq_zero_of_dvd_of_degree_lt h hdeg
  exact polyOf_inj (by omega) (sub_eq_zero.mp this)
theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl
theorem toF_surjective (l : ℕ) (y : F l) : ∃ bs : List Bool, bs.length = d l ∧ toF l bs = y := by
  classical
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
  set r := g %ₘ Phi l with hr
  have hrdeg : r.degree < d l := by
    have := degree_modByMonic_lt g (Phi_monic l)
    rwa [degree_eq_natDegree (Phi_ne_zero l), Phi_natDegree] at this
  refine ⟨(List.range (d l)).map (fun i => decide (r.coeff i = 1)), by simp, ?_⟩
  rw [toF_eq_mk (by simp)]
  have hp : polyOf ((List.range (d l)).map (fun i => decide (r.coeff i = 1))) = r := by
    ext n
    rw [coeff_polyOf]
    by_cases hn : n < d l
    · rw [List.getD_eq_getElem _ _ (by simpa using hn)]
      simp only [List.getElem_map, List.getElem_range]
      rcases zmod2_cases (r.coeff n) with h | h <;> simp [h]
    · rw [List.getD_eq_default _ _ (by simpa using hn)]
      have := (degree_lt_iff_coeff_zero r (d l)).mp hrdeg n (by omega)
      simp [this]
  rw [hp, AdjoinRoot.mk_eq_mk, hr, modByMonic_eq_sub_mul_div g (Phi l)]
  exact ⟨-(g /ₘ Phi l), by ring⟩
end HypRecov.GF

end
section
open Polynomial
namespace HypRecov.GF
theorem two_eq_zero_poly : (2 : (ZMod 2)[X]) = 0 := by
  rw [show (2 : (ZMod 2)[X]) = C (2 : ZMod 2) from (map_ofNat C 2).symm,
    show (2 : ZMod 2) = 0 from rfl, map_zero]
theorem one_add_one_poly : (1 : (ZMod 2)[X]) + 1 = 0 := by
  rw [one_add_one_eq_two, two_eq_zero_poly]
theorem getD_map_range (n i : ℕ) (f : ℕ → Bool) :
    ((List.range n).map f).getD i false = if i < n then f i else false := by
  by_cases h : i < n
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp [h]
  · rw [List.getD_eq_default _ _ (by simpa using h)]; simp [h]
theorem take_append_getD {a : List Bool} {n : ℕ} (h : a.length = n + 1) :
    a.take n ++ [a.getD n false] = a := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  rw [List.getElem_append]
  split_ifs with hi
  · simp
  · simp at h1 hi
    have : i = n := by omega
    subst this
    simp [List.getElem?_eq_getElem h2]
theorem length_gfZero (l : ℕ) : (gfZero l).length = d l := by simp [gfZero]
theorem length_gfOne (l : ℕ) : (gfOne l).length = d l := by
  have := d_pos l; simp [gfOne]; omega
theorem length_gfAdd {l : ℕ} {a b : List Bool} (ha : a.length = d l) (hb : b.length = d l) :
    (gfAdd a b).length = d l := by simp [gfAdd, ha, hb]
theorem length_gfMask (l : ℕ) : (gfMask l).length = d l := by simp [gfMask]
theorem length_gfMulX {l : ℕ} {a : List Bool} (ha : a.length = d l) :
    (gfMulX l a).length = d l := by
  have h1 : (false :: a.take (d l - 1)).length = d l := by
    have := d_pos l; simp [ha]; omega
  unfold gfMulX
  split_ifs
  · exact length_gfAdd h1 (length_gfMask l)
  · exact h1
theorem bitC_xor (x y : Bool) :
    (if xor x y then (1 : (ZMod 2)[X]) else 0) = (if x then 1 else 0) + (if y then 1 else 0) := by
  cases x <;> cases y <;> simp [one_add_one_poly]
theorem polyOf_gfAdd {a b : List Bool} (h : a.length = b.length) :
    polyOf (gfAdd a b) = polyOf a + polyOf b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [gfAdd]
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have := ih h
      simp only [gfAdd, List.zipWith_cons_cons, polyOf_cons] at this ⊢
      rw [this, bitC_xor]
      ring
theorem polyOf_gfZero (l : ℕ) : polyOf (gfZero l) = 0 := polyOf_replicate_false _
theorem polyOf_gfOne (l : ℕ) : polyOf (gfOne l) = 1 := by
  simp [gfOne, polyOf_replicate_false]
theorem polyOf_gfMask (l : ℕ) : polyOf (gfMask l) = X ^ (3 ^ l) + 1 := by
  ext n
  rw [coeff_polyOf, gfMask, getD_map_range]
  have h0 : 3 ^ l ≠ 0 := by positivity
  have hd : 3 ^ l < d l := by unfold d; omega
  simp only [coeff_add, coeff_X_pow, coeff_one]
  by_cases hn0 : n = 0
  · subst hn0; simp [d_pos, Ne.symm h0]
  · by_cases hn : n = 3 ^ l
    · subst hn; simp [hd]
    · simp [hn0, hn]
theorem toF_gfZero (l : ℕ) : toF l (gfZero l) = 0 := by
  rw [toF_eq_mk (length_gfZero l), polyOf_gfZero, map_zero]
theorem toF_gfOne (l : ℕ) : toF l (gfOne l) = 1 := by
  rw [toF_eq_mk (length_gfOne l), polyOf_gfOne, map_one]
theorem toF_gfAdd {l : ℕ} {a b : List Bool} (ha : a.length = d l) (hb : b.length = d l) :
    toF l (gfAdd a b) = toF l a + toF l b := by
  rw [toF_eq_mk (length_gfAdd ha hb), toF_eq_mk ha, toF_eq_mk hb, polyOf_gfAdd (by omega),
    map_add]
theorem mk_X_pow_d (l : ℕ) :
    AdjoinRoot.mk (Phi l) (X ^ d l) = AdjoinRoot.mk (Phi l) (X ^ (3 ^ l) + 1) := by
  rw [AdjoinRoot.mk_eq_mk]
  refine ⟨1, ?_⟩
  rw [Phi, mul_one, d]
  linear_combination (exp := 1) (-(X ^ (3 ^ l) + 1 : (ZMod 2)[X])) * two_eq_zero_poly
theorem mk_polyOf_gfMulX {l : ℕ} {a : List Bool} (ha : a.length = d l) :
    AdjoinRoot.mk (Phi l) (polyOf (gfMulX l a)) =
      AdjoinRoot.mk (Phi l) (polyOf a) * AdjoinRoot.root (Phi l) := by
  have hd := d_pos l
  have hsplit := take_append_getD (a := a) (n := d l - 1) (by omega)
  have ht : (a.take (d l - 1)).length = d l - 1 := by simp [ha]
  have hpa : polyOf a = polyOf (a.take (d l - 1)) +
      X ^ (d l - 1) * (if a.getD (d l - 1) false then 1 else 0) := by
    conv_lhs => rw [← hsplit]
    rw [polyOf_append, ht]; simp
  have hXd : (X : (ZMod 2)[X]) ^ (d l - 1) * X = X ^ d l := by
    rw [← pow_succ]; congr 1; omega
  unfold gfMulX
  cases htop : a.getD (d l - 1) false
  · simp only [htop, Bool.false_eq_true, if_false] at hpa ⊢
    rw [hpa, polyOf_cons, ← AdjoinRoot.mk_X, ← map_mul]
    congr 1; simp; ring
  · simp only [htop, if_true] at hpa ⊢
    rw [polyOf_gfAdd (by simp [ht, length_gfMask]; omega), polyOf_gfMask, hpa,
      ← AdjoinRoot.mk_X, ← map_mul, polyOf_cons]
    rw [show (polyOf (a.take (d l - 1)) + X ^ (d l - 1) * 1) * X =
      X * polyOf (a.take (d l - 1)) + X ^ d l by rw [← hXd]; ring]
    have := mk_X_pow_d l
    simp only [map_add, Bool.false_eq_true, if_false, zero_add] at this ⊢
    rw [this]
theorem toF_gfMulX {l : ℕ} {a : List Bool} (ha : a.length = d l) :
    toF l (gfMulX l a) = toF l a * AdjoinRoot.root (Phi l) := by
  rw [toF_eq_mk (length_gfMulX ha), toF_eq_mk ha, mk_polyOf_gfMulX ha]
theorem gfMul_cons (l : ℕ) (a : List Bool) (bit : Bool) (b : List Bool) :
    gfMul l a (bit :: b) = gfAdd (if bit then a else gfZero l) (gfMulX l (gfMul l a b)) := rfl
theorem gfMul_spec {l : ℕ} {a : List Bool} (ha : a.length = d l) (b : List Bool) :
    (gfMul l a b).length = d l ∧
      AdjoinRoot.mk (Phi l) (polyOf (gfMul l a b)) =
        AdjoinRoot.mk (Phi l) (polyOf a) * AdjoinRoot.mk (Phi l) (polyOf b) := by
  induction b with
  | nil => exact ⟨length_gfZero l, by simp [gfMul, polyOf_gfZero]⟩
  | cons bit b ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hite : (if bit then a else gfZero l).length = d l := by
      cases bit <;> simp [ha, length_gfZero]
    rw [gfMul_cons]
    refine ⟨length_gfAdd hite (length_gfMulX ih1), ?_⟩
    rw [polyOf_gfAdd (by rw [hite, length_gfMulX ih1]), map_add, mk_polyOf_gfMulX ih1, ih2,
      polyOf_cons, map_add, map_mul, AdjoinRoot.mk_X]
    cases bit <;> simp [polyOf_gfZero] <;> ring
theorem length_gfMul {l : ℕ} {a : List Bool} (ha : a.length = d l) (b : List Bool) :
    (gfMul l a b).length = d l := (gfMul_spec ha b).1
theorem toF_gfMul {l : ℕ} {a b : List Bool} (ha : a.length = d l) (hb : b.length = d l) :
    toF l (gfMul l a b) = toF l a * toF l b := by
  rw [toF_eq_mk (length_gfMul ha b), toF_eq_mk ha, toF_eq_mk hb, (gfMul_spec ha b).2]
theorem length_gfSq {l : ℕ} {a : List Bool} (ha : a.length = d l) : (gfSq l a).length = d l :=
  length_gfMul ha a
theorem toF_gfSq {l : ℕ} {a : List Bool} (ha : a.length = d l) :
    toF l (gfSq l a) = toF l a ^ 2 := by
  rw [gfSq, toF_gfMul ha ha, sq]
theorem gfToNat_cons (b : Bool) (a : List Bool) :
    gfToNat (b :: a) = (if b then 1 else 0) + 2 * gfToNat a := rfl
theorem gfToNat_bits (e : ℕ) : gfToNat (Nat.bits e) = e := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rcases Nat.even_or_odd' e with ⟨n, rfl | rfl⟩
    · by_cases hn : n = 0
      · subst hn; simp [gfToNat, Nat.zero_bits]
      · rw [Nat.bit0_bits n hn, gfToNat_cons, ih n (by omega)]; simp
    · rw [Nat.bit1_bits, gfToNat_cons, ih n (by omega)]; simp; ring
theorem gfPow_spec {l : ℕ} {a : List Bool} (ha : a.length = d l) (bs : List Bool) :
    (bs.foldr (fun bit acc => if bit then gfMul l (gfSq l acc) a else gfSq l acc)
        (gfOne l)).length = d l ∧
      toF l (bs.foldr (fun bit acc => if bit then gfMul l (gfSq l acc) a else gfSq l acc)
        (gfOne l)) = toF l a ^ gfToNat bs := by
  induction bs with
  | nil => exact ⟨length_gfOne l, by simp [toF_gfOne, gfToNat]⟩
  | cons bit bs ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [List.foldr_cons, gfToNat_cons]
    cases bit
    · simp only [Bool.false_eq_true, if_false]
      refine ⟨length_gfSq ih1, ?_⟩
      rw [toF_gfSq ih1, ih2, ← pow_mul]; ring_nf
    · simp only [if_true]
      refine ⟨length_gfMul (length_gfSq ih1) a, ?_⟩
      rw [toF_gfMul (length_gfSq ih1) ha, toF_gfSq ih1, ih2, ← pow_mul, ← pow_succ]; ring_nf
theorem length_gfPow {l : ℕ} {a : List Bool} (ha : a.length = d l) (e : ℕ) :
    (gfPow l a e).length = d l := (gfPow_spec ha (Nat.bits e)).1
theorem toF_gfPow {l : ℕ} {a : List Bool} (ha : a.length = d l) (e : ℕ) :
    toF l (gfPow l a e) = toF l a ^ e := by
  have := (gfPow_spec ha (Nat.bits e)).2
  rw [gfToNat_bits] at this
  exact this
theorem length_gfInv {l : ℕ} {a : List Bool} (ha : a.length = d l) :
    (gfInv l a).length = d l := length_gfPow ha _
theorem pow_card_sub_two_eq_inv (l : ℕ) (x : F l) : x ^ (2 ^ d l - 2) = x⁻¹ := by
  have h4 : 4 ≤ 2 ^ d l := by
    have := two_le_d l
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d l := Nat.pow_le_pow_right (by norm_num) this
  by_cases hx : x = 0
  · subst hx; rw [zero_pow (by omega), inv_zero]
  · have h1 := FiniteField.pow_card_sub_one_eq_one x hx
    rw [card_F] at h1
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show 2 ^ d l - 2 + 1 = 2 ^ d l - 1 by omega, h1]
theorem toF_gfInv {l : ℕ} {a : List Bool} (ha : a.length = d l) :
    toF l (gfInv l a) = (toF l a)⁻¹ := by
  rw [gfInv, toF_gfPow ha, pow_card_sub_two_eq_inv]
theorem gfEq_iff {l : ℕ} {a b : List Bool} (ha : a.length = d l) (hb : b.length = d l) :
    gfEq a b = true ↔ toF l a = toF l b := by
  simp only [gfEq, beq_iff_eq]
  exact ⟨fun h => h ▸ rfl, toF_injective ha hb⟩
theorem length_gfOfNat (l x : ℕ) : (gfOfNat l x).length = d l := by simp [gfOfNat]
theorem gfToNat_cons_eq_bit (b : Bool) (a : List Bool) :
    gfToNat (b :: a) = Nat.bit b (gfToNat a) := by
  rw [gfToNat_cons]; cases b <;> simp [Nat.bit]; ring
theorem testBit_gfToNat (a : List Bool) (i : ℕ) : (gfToNat a).testBit i = a.getD i false := by
  induction a generalizing i with
  | nil => simp [gfToNat]
  | cons b a ih =>
    rw [gfToNat_cons_eq_bit]
    cases i with
    | zero => simp
    | succ i => simp [Nat.testBit_bit_succ, ih]
theorem gfToNat_lt (a : List Bool) : gfToNat a < 2 ^ a.length := by
  induction a with
  | nil => simp [gfToNat]
  | cons b a ih => rw [gfToNat_cons, List.length_cons, pow_succ]; split_ifs <;> omega
theorem gfOfNat_gfToNat {l : ℕ} {a : List Bool} (ha : a.length = d l) :
    gfOfNat l (gfToNat a) = a := by
  apply List.ext_getElem (by rw [length_gfOfNat, ha])
  intro i h1 h2
  simp [gfOfNat, testBit_gfToNat, List.getElem?_eq_getElem h2]
theorem gfToNat_gfOfNat (l x : ℕ) : gfToNat (gfOfNat l x) = x % 2 ^ d l := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_gfToNat, gfOfNat, getD_map_range, Nat.testBit_mod_two_pow]
  by_cases h : i < d l <;> simp [h]
theorem gfOfNat_injective {l x y : ℕ} (hx : x < 2 ^ d l) (hy : y < 2 ^ d l)
    (h : gfOfNat l x = gfOfNat l y) : x = y := by
  have := congrArg gfToNat h
  rwa [gfToNat_gfOfNat, gfToNat_gfOfNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
end HypRecov.GF

end
section
open Polynomial
namespace HypRecov.GF
theorem d_eq_mul {a b : ℕ} (hab : a ≤ b) : d b = d a * 3 ^ (b - a) := by
  unfold d; rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hab]
theorem pow_sub_pos (a b : ℕ) : 0 < 3 ^ (b - a) := by positivity
theorem expand_Phi {a b : ℕ} (hab : a ≤ b) : expand (ZMod 2) (3 ^ (b - a)) (Phi a) = Phi b := by
  have h1 : 3 ^ (b - a) * (2 * 3 ^ a) = 2 * 3 ^ b := by
    have := d_eq_mul hab; unfold d at this; rw [this]; ring
  have h2 : 3 ^ (b - a) * 3 ^ a = 3 ^ b := by rw [← pow_add, Nat.sub_add_cancel hab]
  simp only [Phi, map_add, map_pow, expand_X, map_one, ← pow_mul, h1, h2]
theorem aeval_root_pow_Phi {a b : ℕ} (hab : a ≤ b) :
    aeval (AdjoinRoot.root (Phi b) ^ 3 ^ (b - a)) (Phi a) = 0 := by
  rw [← expand_aeval, expand_Phi hab, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
noncomputable def gfIota (a b : ℕ) (hab : a ≤ b) : F a →+* F b :=
  AdjoinRoot.lift (algebraMap (ZMod 2) (F b)) (AdjoinRoot.root (Phi b) ^ 3 ^ (b - a))
    (by rw [← aeval_def]; exact aeval_root_pow_Phi hab)
theorem gfIota_root {a b : ℕ} (hab : a ≤ b) :
    gfIota a b hab (AdjoinRoot.root (Phi a)) = AdjoinRoot.root (Phi b) ^ 3 ^ (b - a) :=
  AdjoinRoot.lift_root _
theorem gfIota_mk {a b : ℕ} (hab : a ≤ b) (p : (ZMod 2)[X]) :
    gfIota a b hab (AdjoinRoot.mk (Phi a) p) =
      AdjoinRoot.mk (Phi b) (expand (ZMod 2) (3 ^ (b - a)) p) := by
  rw [gfIota, AdjoinRoot.lift_mk, ← aeval_def, ← expand_aeval, AdjoinRoot.aeval_eq]
theorem gfIota_injective {a b : ℕ} (hab : a ≤ b) : Function.Injective (gfIota a b hab) :=
  (gfIota a b hab).injective
theorem length_gfEmb (a b : ℕ) (x : List Bool) : (gfEmb a b x).length = d b := by
  simp [gfEmb]
theorem polyOf_gfEmb {a b : ℕ} (hab : a ≤ b) {x : List Bool} (hx : x.length = d a) :
    polyOf (gfEmb a b x) = expand (ZMod 2) (3 ^ (b - a)) (polyOf x) := by
  have hm := pow_sub_pos a b
  ext n
  rw [coeff_polyOf, gfEmb, getD_map_range, coeff_expand hm, coeff_polyOf]
  by_cases hn : n < d b
  · rw [if_pos hn]
    by_cases hmn : n % 3 ^ (b - a) = 0
    · rw [if_pos hmn, if_pos (Nat.dvd_of_mod_eq_zero hmn)]
    · rw [if_neg hmn, if_neg (fun h => hmn (Nat.mod_eq_zero_of_dvd h))]
      simp
  · rw [if_neg hn]
    have hge : d a ≤ n / 3 ^ (b - a) := by
      rw [Nat.le_div_iff_mul_le hm, ← d_eq_mul hab]; omega
    rw [List.getD_eq_default _ _ (by omega)]
    simp
theorem toF_gfEmb {a b : ℕ} (hab : a ≤ b) {x : List Bool} (hx : x.length = d a) :
    toF b (gfEmb a b x) = gfIota a b hab (toF a x) := by
  rw [toF_eq_mk (length_gfEmb a b x), toF_eq_mk hx, gfIota_mk, polyOf_gfEmb hab hx]
theorem length_gfInterleave (a b : ℕ) (cs : List (List Bool)) :
    (gfInterleave a b cs).length = d b := by simp [gfInterleave]
theorem polyOf_gfInterleave {a b : ℕ} (hab : a ≤ b) {cs : List (List Bool)}
    (hcs : ∀ j < 3 ^ (b - a), (cs.getD j []).length = d a) :
    polyOf (gfInterleave a b cs) =
      ∑ j ∈ Finset.range (3 ^ (b - a)),
        expand (ZMod 2) (3 ^ (b - a)) (polyOf (cs.getD j [])) * X ^ j := by
  set m := 3 ^ (b - a) with hmdef
  have hm : 0 < m := pow_sub_pos a b
  ext n
  rw [coeff_polyOf, gfInterleave, getD_map_range, finsetSum_coeff]
  simp only [coeff_mul_X_pow', coeff_expand hm]
  have hmod : n % m < m := Nat.mod_lt n hm
  rw [Finset.sum_eq_single (n % m)]
  · have hle : n % m ≤ n := Nat.mod_le n m
    have hsub : n - n % m = m * (n / m) := by
      rw [Nat.sub_eq_iff_eq_add hle]; exact (Nat.div_add_mod n m).symm
    rw [if_pos hle, hsub, if_pos (dvd_mul_right m _), Nat.mul_div_cancel_left _ hm,
      coeff_polyOf]
    by_cases hn : n < d b
    · rw [if_pos hn]
    · rw [if_neg hn]
      have hge : d a ≤ n / m := by
        rw [Nat.le_div_iff_mul_le hm, ← d_eq_mul hab]; omega
      rw [List.getD_eq_default _ _ (by rw [hcs _ hmod]; omega)]
  · intro j hj hne
    have hjm : j < m := Finset.mem_range.mp hj
    split_ifs with h1 h2
    · exfalso
      have := (Nat.modEq_iff_dvd' h1).mpr h2
      unfold Nat.ModEq at this
      rw [Nat.mod_eq_of_lt hjm] at this
      exact hne this
    · rfl
    · rfl
  · intro h; exact absurd (Finset.mem_range.mpr hmod) h
theorem toF_gfInterleave {a b : ℕ} (hab : a ≤ b) {cs : List (List Bool)}
    (hcs : ∀ j < 3 ^ (b - a), (cs.getD j []).length = d a) :
    toF b (gfInterleave a b cs) =
      ∑ j ∈ Finset.range (3 ^ (b - a)),
        gfIota a b hab (toF a (cs.getD j [])) * AdjoinRoot.root (Phi b) ^ j := by
  rw [toF_eq_mk (length_gfInterleave a b cs), polyOf_gfInterleave hab hcs, map_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [toF_eq_mk (hcs j (Finset.mem_range.mp hj)), gfIota_mk, map_mul, map_pow, AdjoinRoot.mk_X]
theorem length_gfCoord (a b : ℕ) (y : List Bool) (j : ℕ) : (gfCoord a b y j).length = d a := by
  simp [gfCoord]
theorem length_gfCoords (a b : ℕ) (y : List Bool) : (gfCoords a b y).length = 3 ^ (b - a) := by
  simp [gfCoords]
theorem getD_gfCoords {a b : ℕ} (y : List Bool) {j : ℕ} (hj : j < 3 ^ (b - a)) :
    (gfCoords a b y).getD j [] = gfCoord a b y j := by
  rw [List.getD_eq_getElem _ _ (by rw [length_gfCoords]; exact hj)]
  simp [gfCoords]
theorem gfInterleave_gfCoords {a b : ℕ} (hab : a ≤ b) {y : List Bool} (hy : y.length = d b) :
    gfInterleave a b (gfCoords a b y) = y := by
  set m := 3 ^ (b - a) with hmdef
  have hm : 0 < m := pow_sub_pos a b
  apply List.ext_getElem (by rw [length_gfInterleave, hy])
  intro n h1 h2
  have hn : n < d b := by omega
  have hna : n / m < d a := by
    rw [Nat.div_lt_iff_lt_mul hm, ← d_eq_mul hab]; exact hn
  simp only [gfInterleave, List.getElem_map, List.getElem_range]
  rw [getD_gfCoords y (Nat.mod_lt n hm), gfCoord, getD_map_range, if_pos hna,
    ← hmdef, Nat.div_add_mod' n m, List.getD_eq_getElem _ _ h2]
theorem gfCoords_gfInterleave {a b : ℕ} (hab : a ≤ b) {cs : List (List Bool)}
    (hlen : cs.length = 3 ^ (b - a)) (hcs : ∀ j < 3 ^ (b - a), (cs.getD j []).length = d a) :
    gfCoords a b (gfInterleave a b cs) = cs := by
  set m := 3 ^ (b - a) with hmdef
  have hm : 0 < m := pow_sub_pos a b
  apply List.ext_getElem (by rw [length_gfCoords, hlen])
  intro j h1 h2
  have hj : j < m := by omega
  have hcj := hcs j hj
  rw [List.getD_eq_getElem _ _ h2] at hcj
  simp only [gfCoords, List.getElem_map, List.getElem_range]
  apply List.ext_getElem (by rw [length_gfCoord, hcj])
  intro i h3 h4
  have hi : i < d a := by omega
  have hlt : i * m + j < d b := by
    rw [d_eq_mul hab]
    calc i * m + j < i * m + m := by omega
      _ = (i + 1) * m := by ring
      _ ≤ d a * m := Nat.mul_le_mul_right _ hi
  simp only [gfCoord, List.getElem_map, List.getElem_range]
  rw [gfInterleave, getD_map_range, if_pos hlt, ← hmdef]
  have e1 : (i * m + j) % m = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have e2 : (i * m + j) / m = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hj, zero_add]
  rw [e1, e2, List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ h4]
theorem toF_eq_sum_gfCoord {a b : ℕ} (hab : a ≤ b) {y : List Bool} (hy : y.length = d b) :
    toF b y = ∑ j ∈ Finset.range (3 ^ (b - a)),
      gfIota a b hab (toF a (gfCoord a b y j)) * AdjoinRoot.root (Phi b) ^ j := by
  have hcs : ∀ j < 3 ^ (b - a), ((gfCoords a b y).getD j []).length = d a := fun j hj => by
    rw [getD_gfCoords y hj, length_gfCoord]
  conv_lhs => rw [← gfInterleave_gfCoords hab hy]
  rw [toF_gfInterleave hab hcs]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [getD_gfCoords y (Finset.mem_range.mp hj)]
theorem sum_iota_root_pow_inj {a b : ℕ} (hab : a ≤ b) (c c' : ℕ → F a)
    (h : ∑ j ∈ Finset.range (3 ^ (b - a)), gfIota a b hab (c j) * AdjoinRoot.root (Phi b) ^ j =
      ∑ j ∈ Finset.range (3 ^ (b - a)), gfIota a b hab (c' j) * AdjoinRoot.root (Phi b) ^ j) :
    ∀ j < 3 ^ (b - a), c j = c' j := by
  choose xs hxs using toF_surjective a
  set m := 3 ^ (b - a) with hmdef
  have key : ∀ c : ℕ → F a,
      (((List.range m).map (fun j => xs (c j))).length = m) ∧
      (∀ j < m, (((List.range m).map (fun j => xs (c j))).getD j []) = xs (c j)) := by
    intro c
    refine ⟨by simp, fun j hj => ?_⟩
    rw [List.getD_eq_getElem _ _ (by simpa using hj)]
    simp
  obtain ⟨hl, hg⟩ := key c
  obtain ⟨hl', hg'⟩ := key c'
  have hcs : ∀ j < m, (((List.range m).map (fun j => xs (c j))).getD j []).length = d a :=
    fun j hj => by rw [hg j hj]; exact (hxs _).1
  have hcs' : ∀ j < m, (((List.range m).map (fun j => xs (c' j))).getD j []).length = d a :=
    fun j hj => by rw [hg' j hj]; exact (hxs _).1
  have e : ∀ (c : ℕ → F a) (hg : ∀ j < m,
      (((List.range m).map (fun j => xs (c j))).getD j []) = xs (c j)),
      ∑ j ∈ Finset.range m, gfIota a b hab
          (toF a (((List.range m).map (fun j => xs (c j))).getD j [])) *
          AdjoinRoot.root (Phi b) ^ j =
        ∑ j ∈ Finset.range m, gfIota a b hab (c j) * AdjoinRoot.root (Phi b) ^ j := by
    intro c hg
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hg j (Finset.mem_range.mp hj), (hxs _).2]
  have hI := toF_gfInterleave hab hcs
  have hI' := toF_gfInterleave hab hcs'
  rw [e c hg] at hI
  rw [e c' hg'] at hI'
  have heq := toF_injective (length_gfInterleave a b _) (length_gfInterleave a b _)
    (hI.trans (h.trans hI'.symm))
  have hc := congrArg (gfCoords a b) heq
  rw [gfCoords_gfInterleave hab hl hcs, gfCoords_gfInterleave hab hl' hcs'] at hc
  intro j hj
  have := congrArg (fun L => toF a (L.getD j [])) hc
  simp only [hg j hj, hg' j hj, (hxs _).2] at this
  exact this
theorem eq_toF_gfCoord_of_sum {a b : ℕ} (hab : a ≤ b) {y : List Bool} (hy : y.length = d b)
    (c : ℕ → F a)
    (h : toF b y = ∑ j ∈ Finset.range (3 ^ (b - a)),
      gfIota a b hab (c j) * AdjoinRoot.root (Phi b) ^ j) :
    ∀ j < 3 ^ (b - a), c j = toF a (gfCoord a b y j) :=
  sum_iota_root_pow_inj hab c (fun j => toF a (gfCoord a b y j))
    (h.symm.trans (toF_eq_sum_gfCoord hab hy))
end HypRecov.GF

end
section
namespace HypRecov.GF
theorem foldr_first_aux (P : ℕ → Prop) [DecidablePred P] (n init : ℕ) :
    let v := (List.range n).foldr (fun l acc => if P l then l else acc) init
    (v = init ∧ ∀ l < n, ¬ P l) ∨ (v < n ∧ P v ∧ ∀ l < v, ¬ P l) := by
  induction n generalizing init with
  | zero => left; simp
  | succ n ih =>
    simp only [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rcases ih (if P n then n else init) with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · by_cases hP : P n
      · right
        rw [h1, if_pos hP]
        exact ⟨by omega, hP, h2⟩
      · left
        rw [h1, if_neg hP]
        refine ⟨rfl, fun l hl => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h | h
        · exact h2 l h
        · exact h ▸ hP
    · right; exact ⟨by omega, h2, h3⟩
theorem gfLevel_spec (t : ℕ) : t ≤ d (gfLevel t) ∧ ∀ l < gfLevel t, d l < t := by
  rcases foldr_first_aux (fun l => t ≤ 2 * 3 ^ l) t t with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · have e : gfLevel t = t := h1
    rw [e]
    refine ⟨?_, fun l hl => ?_⟩
    · unfold d
      have := Nat.lt_pow_self (n := t) (a := 3) (by norm_num)
      omega
    · have := h2 l hl; unfold d; omega
  · refine ⟨h2, fun l hl => ?_⟩
    have := h3 l hl; unfold d; omega
theorem le_d_gfLevel (t : ℕ) : t ≤ d (gfLevel t) := (gfLevel_spec t).1
theorem d_lt_of_lt_gfLevel {t l : ℕ} (hl : l < gfLevel t) : d l < t := (gfLevel_spec t).2 l hl
theorem d_gfLevel_le (t : ℕ) : d (gfLevel t) ≤ 3 * t + 3 := by
  rcases Nat.eq_zero_or_pos (gfLevel t) with h | h
  · rw [h]; unfold d; omega
  · obtain ⟨w, hw⟩ : ∃ w, gfLevel t = w + 1 := ⟨gfLevel t - 1, by omega⟩
    have := d_lt_of_lt_gfLevel (t := t) (l := w) (by omega)
    rw [hw]; unfold d at this ⊢; rw [pow_succ]; omega
end HypRecov.GF

end
section
end
section
namespace HypRecov.SYN
open HypRecov.GF Polynomial
set_option linter.unusedSectionVars false
def G (l : ℕ) : Type := {x : List Bool // x.length = d l}
instance instDecEqG (l : ℕ) : DecidableEq (G l) :=
  inferInstanceAs (DecidableEq {x : List Bool // x.length = d l})
namespace G
variable {l : ℕ}
instance : Zero (G l) := ⟨⟨gfZero l, length_gfZero l⟩⟩
instance : One (G l) := ⟨⟨gfOne l, length_gfOne l⟩⟩
instance : Add (G l) := ⟨fun a b => ⟨gfAdd a.1 b.1, length_gfAdd a.2 b.2⟩⟩
instance : Neg (G l) := ⟨fun a => a⟩
instance : Sub (G l) := ⟨fun a b => ⟨gfAdd a.1 b.1, length_gfAdd a.2 b.2⟩⟩
instance : Mul (G l) := ⟨fun a b => ⟨gfMul l a.1 b.1, length_gfMul a.2 b.1⟩⟩
instance : Inv (G l) := ⟨fun a => ⟨gfInv l a.1, length_gfInv a.2⟩⟩
instance : Div (G l) := ⟨fun a b => ⟨gfMul l a.1 (gfInv l b.1), length_gfMul a.2 _⟩⟩
instance : Pow (G l) ℕ := ⟨fun a e => ⟨gfPow l a.1 e, length_gfPow a.2 e⟩⟩
instance : Pow (G l) ℤ := ⟨fun a e => match e with
  | .ofNat n => ⟨gfPow l a.1 n, length_gfPow a.2 n⟩
  | .negSucc n => ⟨gfInv l (gfPow l a.1 (n + 1)), length_gfInv (length_gfPow a.2 _)⟩⟩
instance : NatCast (G l) := ⟨fun n => if n % 2 = 0 then 0 else 1⟩
instance : IntCast (G l) := ⟨fun n => if n % 2 = 0 then 0 else 1⟩
instance : NNRatCast (G l) := ⟨fun q => (q.num : G l) * (q.den : G l)⁻¹⟩
instance : RatCast (G l) := ⟨fun q => (q.num : G l) * (q.den : G l)⁻¹⟩
instance : SMul ℕ (G l) := ⟨fun n x => (n : G l) * x⟩
instance : SMul ℤ (G l) := ⟨fun n x => (n : G l) * x⟩
instance : SMul ℚ≥0 (G l) := ⟨fun q x => (q : G l) * x⟩
instance : SMul ℚ (G l) := ⟨fun q x => (q : G l) * x⟩
noncomputable def φ (x : G l) : F l := toF l x.1
theorem φ_injective : Function.Injective (φ (l := l)) := fun a b h =>
  Subtype.ext (toF_injective a.2 b.2 h)
theorem φ_zero : φ (0 : G l) = 0 := toF_gfZero l
theorem φ_one : φ (1 : G l) = 1 := toF_gfOne l
theorem φ_add (x y : G l) : φ (x + y) = φ x + φ y := toF_gfAdd x.2 y.2
theorem φ_mul (x y : G l) : φ (x * y) = φ x * φ y := toF_gfMul x.2 y.2
theorem φ_neg (x : G l) : φ (-x) = -φ x := (CharTwo.neg_eq (φ x)).symm
theorem φ_sub (x y : G l) : φ (x - y) = φ x - φ y := by
  rw [CharTwo.sub_eq_add]; exact toF_gfAdd x.2 y.2
theorem φ_inv (x : G l) : φ x⁻¹ = (φ x)⁻¹ := toF_gfInv x.2
theorem φ_div (x y : G l) : φ (x / y) = φ x / φ y := by
  show toF l (gfMul l x.1 (gfInv l y.1)) = _
  rw [toF_gfMul x.2 (length_gfInv y.2), toF_gfInv y.2, div_eq_mul_inv]; rfl
theorem φ_npow (x : G l) (n : ℕ) : φ (x ^ n) = φ x ^ n := toF_gfPow x.2 n
theorem φ_zpow (x : G l) (n : ℤ) : φ (x ^ n) = φ x ^ n := by
  cases n with
  | ofNat n => show toF l (gfPow l x.1 n) = _; rw [toF_gfPow x.2]; simp; rfl
  | negSucc n =>
    show toF l (gfInv l (gfPow l x.1 (n + 1))) = _
    rw [toF_gfInv (length_gfPow x.2 _), toF_gfPow x.2, zpow_negSucc]; rfl
theorem φ_natCast (n : ℕ) : φ (n : G l) = n := by
  rw [CharP.cast_eq_mod (F l) 2 n]
  show φ (if n % 2 = 0 then 0 else 1) = _
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, φ_zero, φ_one]
theorem φ_intCast (n : ℤ) : φ (n : G l) = n := by
  rw [CharP.intCast_eq_intCast_mod (F l) 2]
  show φ (if n % 2 = 0 then 0 else 1) = _
  rcases Int.emod_two_eq_zero_or_one n with h | h <;> simp [h, φ_zero, φ_one]
theorem φ_nnratCast (q : ℚ≥0) : φ (q : G l) = q := by
  show φ ((q.num : G l) * (q.den : G l)⁻¹) = _
  rw [φ_mul, φ_inv, φ_natCast, φ_natCast, NNRat.cast_def, div_eq_mul_inv]
theorem φ_ratCast (q : ℚ) : φ (q : G l) = q := by
  show φ ((q.num : G l) * (q.den : G l)⁻¹) = _
  rw [φ_mul, φ_inv, φ_intCast, φ_natCast, Rat.cast_def, div_eq_mul_inv]
theorem φ_nsmul (n : ℕ) (x : G l) : φ (n • x) = n • φ x := by
  show φ ((n : G l) * x) = _; rw [φ_mul, φ_natCast, nsmul_eq_mul]
theorem φ_zsmul (n : ℤ) (x : G l) : φ (n • x) = n • φ x := by
  show φ ((n : G l) * x) = _; rw [φ_mul, φ_intCast, zsmul_eq_mul]
theorem φ_nnqsmul (q : ℚ≥0) (x : G l) : φ (q • x) = q • φ x := by
  show φ ((q : G l) * x) = _; rw [φ_mul, φ_nnratCast, NNRat.smul_def]
theorem φ_qsmul (q : ℚ) (x : G l) : φ (q • x) = q • φ x := by
  show φ ((q : G l) * x) = _; rw [φ_mul, φ_ratCast, Rat.smul_def]
end G
open G
noncomputable abbrev fieldAux (l : ℕ) : Field (G l) :=
  Function.Injective.field φ φ_injective φ_zero φ_one φ_add φ_mul φ_neg φ_sub φ_inv φ_div
    φ_nsmul φ_zsmul φ_nnqsmul φ_qsmul φ_npow φ_zpow φ_natCast φ_intCast φ_nnratCast φ_ratCast
instance instFieldG (l : ℕ) : Field (G l) :=
  { add := (· + ·), zero := 0, nsmul := (· • ·), neg := Neg.neg, sub := (· - ·), zsmul := (· • ·),
    mul := (· * ·), one := 1, npow := fun n x => x ^ n, natCast := Nat.cast, intCast := Int.cast,
    inv := Inv.inv, div := (· / ·), zpow := fun n x => x ^ n, nnratCast := NNRat.cast,
    ratCast := Rat.cast, nnqsmul := (· • ·), qsmul := (· • ·),
    add_assoc := (fieldAux l).add_assoc,
    zero_add := (fieldAux l).zero_add,
    add_zero := (fieldAux l).add_zero,
    nsmul_zero := (fieldAux l).nsmul_zero,
    nsmul_succ := (fieldAux l).nsmul_succ,
    add_comm := (fieldAux l).add_comm,
    mul_assoc := (fieldAux l).mul_assoc,
    one_mul := (fieldAux l).one_mul,
    mul_one := (fieldAux l).mul_one,
    npow_zero := (fieldAux l).npow_zero,
    npow_succ := (fieldAux l).npow_succ,
    left_distrib := (fieldAux l).left_distrib,
    right_distrib := (fieldAux l).right_distrib,
    zero_mul := (fieldAux l).zero_mul,
    mul_zero := (fieldAux l).mul_zero,
    neg_add_cancel := (fieldAux l).neg_add_cancel,
    sub_eq_add_neg := (fieldAux l).sub_eq_add_neg,
    zsmul_zero' := (fieldAux l).zsmul_zero',
    zsmul_succ' := (fieldAux l).zsmul_succ',
    zsmul_neg' := (fieldAux l).zsmul_neg',
    natCast_zero := (fieldAux l).natCast_zero,
    natCast_succ := (fieldAux l).natCast_succ,
    intCast_ofNat := (fieldAux l).intCast_ofNat,
    intCast_negSucc := (fieldAux l).intCast_negSucc,
    mul_comm := (fieldAux l).mul_comm,
    exists_pair_ne := (fieldAux l).exists_pair_ne,
    mul_inv_cancel := (fieldAux l).mul_inv_cancel,
    inv_zero := (fieldAux l).inv_zero,
    div_eq_mul_inv := (fieldAux l).div_eq_mul_inv,
    zpow_zero' := (fieldAux l).zpow_zero',
    zpow_succ' := (fieldAux l).zpow_succ',
    zpow_neg' := (fieldAux l).zpow_neg',
    nnratCast_def := (fieldAux l).nnratCast_def,
    nnqsmul_def := (fieldAux l).nnqsmul_def,
    ratCast_def := (fieldAux l).ratCast_def,
    qsmul_def := (fieldAux l).qsmul_def }
noncomputable def φHom (l : ℕ) : G l →+* F l where
  toFun := φ
  map_one' := φ_one
  map_mul' := φ_mul
  map_zero' := φ_zero
  map_add' := φ_add
theorem φHom_apply {l : ℕ} (x : G l) : φHom l x = φ x := rfl
theorem φ_surjective (l : ℕ) : Function.Surjective (φ (l := l)) := fun y => by
  obtain ⟨bs, hl, h⟩ := toF_surjective l y
  exact ⟨⟨bs, hl⟩, h⟩
noncomputable def equivF (l : ℕ) : G l ≃+* F l :=
  RingEquiv.ofBijective (φHom l) ⟨φ_injective, φ_surjective l⟩
instance instCharPG (l : ℕ) : CharP (G l) 2 :=
  charP_of_injective_ringHom (f := (equivF l).symm.toRingHom) (equivF l).symm.injective 2
theorem φ_sum {l : ℕ} {ι : Type*} (s : Finset ι) (f : ι → G l) :
    φ (∑ i ∈ s, f i) = ∑ i ∈ s, φ (f i) := map_sum (φHom l) f s
theorem φ_eq_zero {l : ℕ} {x : G l} : φ x = 0 ↔ x = 0 := by
  rw [← φ_zero]; exact φ_injective.eq_iff
def gIotaFun (a b : ℕ) (x : G a) : G b := ⟨gfEmb a b x.1, length_gfEmb a b _⟩
theorem φ_gIotaFun {a b : ℕ} (hab : a ≤ b) (x : G a) : φ (gIotaFun a b x) = gfIota a b hab (φ x) :=
  toF_gfEmb hab x.2
def gIota (a b : ℕ) (hab : a ≤ b) : G a →+* G b where
  toFun := gIotaFun a b
  map_one' := φ_injective (by rw [φ_gIotaFun hab, G.φ_one, map_one, G.φ_one])
  map_mul' x y := φ_injective (by
    rw [φ_gIotaFun hab, G.φ_mul, map_mul, G.φ_mul, φ_gIotaFun hab, φ_gIotaFun hab])
  map_zero' := φ_injective (by rw [φ_gIotaFun hab, G.φ_zero, map_zero, G.φ_zero])
  map_add' x y := φ_injective (by
    rw [φ_gIotaFun hab, G.φ_add, map_add, G.φ_add, φ_gIotaFun hab, φ_gIotaFun hab])
theorem φ_gIota {a b : ℕ} (hab : a ≤ b) (x : G a) : φ (gIota a b hab x) = gfIota a b hab (φ x) :=
  φ_gIotaFun hab x
def gRoot (l : ℕ) : G l := ⟨gfMulX l (gfOne l), length_gfMulX (length_gfOne l)⟩
theorem φ_gRoot (l : ℕ) : φ (gRoot l) = AdjoinRoot.root (Phi l) := by
  show toF l (gfMulX l (gfOne l)) = _
  rw [toF_gfMulX (length_gfOne l), toF_gfOne, one_mul]
def gCoord (a b : ℕ) (y : G b) (j : ℕ) : G a := ⟨gfCoord a b y.1 j, length_gfCoord a b _ j⟩
theorem gCoord_sum {a b : ℕ} (hab : a ≤ b) (c : ℕ → G a) :
    ∀ j < 3 ^ (b - a),
      gCoord a b (∑ i ∈ Finset.range (3 ^ (b - a)), gIota a b hab (c i) * gRoot b ^ i) j = c j := by
  intro j hj
  set y := ∑ i ∈ Finset.range (3 ^ (b - a)), gIota a b hab (c i) * gRoot b ^ i
  have h : toF b y.1 = ∑ i ∈ Finset.range (3 ^ (b - a)),
      gfIota a b hab (φ (c i)) * AdjoinRoot.root (Phi b) ^ i := by
    show φ y = _
    rw [φ_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [G.φ_mul, G.φ_npow, φ_gIota, φ_gRoot]
  have := eq_toF_gfCoord_of_sum hab y.2 (fun i => φ (c i)) h j hj
  exact φ_injective this.symm
def gBeta (a v : ℕ) : G a := ⟨gfOfNat a (v + 1), length_gfOfNat a _⟩
theorem gBeta_inj {a v w : ℕ} (hv : v < 2 ^ d a - 1) (hw : w < 2 ^ d a - 1)
    (h : gBeta a v = gBeta a w) : v = w := by
  have := gfOfNat_injective (l := a) (x := v + 1) (y := w + 1) (by omega) (by omega)
    (congrArg Subtype.val h)
  omega
def trF {K : Type*} [CommSemiring K] (D : ℕ) (y : K) : K :=
  ∑ ℓ ∈ Finset.range D, y ^ (2 ^ ℓ)
theorem trF_eq_algebraMap (l : ℕ) (y : F l) :
    trF (d l) y = algebraMap (ZMod 2) (F l) (Algebra.trace (ZMod 2) (F l) y) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, finrank_F, Nat.card_zmod]; rfl
theorem trF_F_01 (l : ℕ) (y : F l) : trF (d l) y = 0 ∨ trF (d l) y = 1 := by
  rw [trF_eq_algebraMap]
  rcases zmod2_cases (Algebra.trace (ZMod 2) (F l) y) with h | h <;> simp [h]
theorem trF_F_sep (l : ℕ) (x : F l) (hx : x ≠ 0) :
    ∃ t < d l, trF (d l) (AdjoinRoot.root (Phi l) ^ t * x) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hx
  have htr := (traceForm_nondegenerate (ZMod 2) (F l)).1 x
  simp_rw [Algebra.traceForm_apply] at htr
  apply htr
  intro y
  let pb := AdjoinRoot.powerBasis (Phi_ne_zero l)
  have hdim : pb.dim = d l := by rw [AdjoinRoot.powerBasis_dim, Phi_natDegree]
  rw [← pb.basis.sum_repr y, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [mul_smul_comm, map_smul, PowerBasis.coe_basis, AdjoinRoot.powerBasis_gen]
  have hi : (i : ℕ) < d l := hdim ▸ i.2
  have h0 := hcon i hi
  rw [trF_eq_algebraMap, mul_comm] at h0
  have : Algebra.trace (ZMod 2) (F l) (x * AdjoinRoot.root (Phi l) ^ (i : ℕ)) = 0 :=
    (FaithfulSMul.algebraMap_injective (ZMod 2) (F l)) (by rw [h0, map_zero])
  rw [this, smul_zero]
theorem φ_trF {l : ℕ} (D : ℕ) (y : G l) : φ (trF D y) = trF D (φ y) := by
  unfold trF; rw [φ_sum]; simp_rw [G.φ_npow]
theorem trF_G_01 (l : ℕ) (y : G l) : trF (d l) y = 0 ∨ trF (d l) y = 1 := by
  rcases trF_F_01 l (φ y) with h | h
  · left; apply φ_injective; rw [φ_trF, h, G.φ_zero]
  · right; apply φ_injective; rw [φ_trF, h, G.φ_one]
theorem trF_G_sep (l : ℕ) (x : G l) (hx : x ≠ 0) :
    ∃ t < d l, trF (d l) (gRoot l ^ t * x) ≠ 0 := by
  have hx' : φ x ≠ 0 := fun h => hx (φ_eq_zero.mp h)
  obtain ⟨t, ht, h⟩ := trF_F_sep l (φ x) hx'
  refine ⟨t, ht, fun h0 => h ?_⟩
  have := congrArg φ h0
  rwa [φ_trF, G.φ_mul, G.φ_npow, φ_gRoot, G.φ_zero] at this
end HypRecov.SYN

end


