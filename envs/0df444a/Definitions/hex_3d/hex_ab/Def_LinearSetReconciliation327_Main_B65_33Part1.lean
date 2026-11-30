-- Prove2me | Definitions.hex_3d.hex_ab.Def_LinearSetReconciliation327_Main_B65_33Part1
-- name    : LinearSetReconciliation327_Main_B65_33Part1
-- status  : Definition
-- author  : @djwj233
-- created : 2026-11-28T07:26:27.513901+00:00
-- url     : https://prove2.me/theorems/3dabd45d-9d88-4952-a411-73edc7ebe506
-- title:
--   Theorem 6.5 supporting machine proof B65_33Part1
-- statement:
--   Definitions and verified machine facts used in the row-column set reconciliation construction.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Sections 5, 6.2 and 9.2

import Definitions.hex_2a.hex_e9.Def_LinearSetReconciliation327_Main_Basic
import Definitions.hex_2f.hex_df.Def_LinearSetReconciliation327_Main_Framework
import Definitions.hex_40.hex_62.Def_LinearSetReconciliation327_Main_Pinsketch
import Definitions.hex_a5.hex_b6.Def_LinearSetReconciliation327_Main_TopLevel
set_option autoImplicit false

section S_Upstream616520261123
set_option autoImplicit false

open scoped ENNReal
open Finset

noncomputable section

attribute [local instance] Classical.propDecidable

namespace LinearSetReconciliation327.Main.Upstream6165

/-! ## Pinsketch uniqueness (self-contained copy of the uniqueness half of
Proposition 2.1)

`s612_pin_unique` says that a vector of weight at most `t` is determined by its syndrome
`Pin_{N,t}`; the lemmas below it are the characteristic-two and Vandermonde ingredients.
Inlined so that this file needs no open platform theorem. -/
section FieldFacts

variable {F : Type} [Field F] [Algebra (ZMod 2) F]

/-- A field that is a `ZMod 2`-algebra has characteristic two. -/
theorem s612_pinsketch_two_eq_zero : (2 : F) = 0 := by
  have h : ((2 : ℕ) : F) = 0 := by
    rw [← map_natCast (algebraMap (ZMod 2) F) 2, CharP.cast_eq_zero (ZMod 2) 2, map_zero]
  simpa using h

theorem s612_pinsketch_charP : CharP F 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero s612_pinsketch_two_eq_zero

/-- In characteristic two, `a + a = 0`. -/
theorem s612_pinsketch_add_self (a : F) : a + a = 0 := by
  haveI := s612_pinsketch_charP (F := F)
  exact CharTwo.add_self_eq_zero a

/-- In characteristic two, `a + b = 0` forces `a = b`. -/
theorem s612_pinsketch_eq_of_add_eq_zero {a b : F} (h : a + b = 0) : a = b := by
  haveI := s612_pinsketch_charP (F := F)
  exact CharTwo.add_eq_zero.mp h

/-- The freshman's dream: squaring is additive in characteristic two. -/
theorem s612_pinsketch_sum_sq {α : Type} (s : Finset α) (f : α → F) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
  haveI := s612_pinsketch_charP (F := F)
  exact CharTwo.sum_sq s f

/-- `(n : F)` is `0` or `1` according to the parity of `n`, in characteristic two. -/
theorem s612_pinsketch_natCast_eq_ite (n : ℕ) : (n : F) = if Even n then 0 else 1 := by
  haveI := s612_pinsketch_charP (F := F)
  exact CharTwo.natCast_eq_ite n

/-- The only two elements of `ZMod 2`. -/
theorem s612_zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  exact h z

/-- Scalar multiplication by a `ZMod 2`-element is either `0` or the identity. -/
theorem s612_zmod2_smul_eq (z : ZMod 2) (v : F) : z • v = if z = 1 then v else 0 := by
  rcases s612_zmod2_eq_zero_or_one z with h | h <;> simp [h]

end FieldFacts

/-! ## Power sums as sums over the support -/

section PowerSums

variable {F : Type} [Field F] [Algebra (ZMod 2) F]
variable {N : ℕ}

/-- The `ZMod 2`-support of a binary vector, written exactly as in the statement. -/
def s612_binSupp (x : Fin N → ZMod 2) : Finset (Fin N) := univ.filter (fun i => x i = 1)

theorem s612_mem_binSupp {x : Fin N → ZMod 2} {i : Fin N} : i ∈ s612_binSupp x ↔ x i = 1 := by
  simp [s612_binSupp]

/-- `P_a(x)` is the `a`-th power sum of the field elements indexed by the support. -/
theorem s612_pinPower_eq_sum_supp (ι : ℕ → F) (a : ℕ) (x : Fin N → ZMod 2) :
    pinPower ι a x = ∑ i ∈ s612_binSupp x, ι i.val ^ a := by
  rw [pinPower]
  calc ∑ i, x i • ι i.val ^ a
      = ∑ i, (if x i = 1 then ι i.val ^ a else 0) := by
        exact Finset.sum_congr rfl (fun i _ => s612_zmod2_smul_eq (x i) _)
    _ = ∑ i ∈ univ.filter (fun i => x i = 1), ι i.val ^ a :=
        (Finset.sum_filter (s := univ) (p := fun i => x i = 1) (f := fun i => ι i.val ^ a)).symm

/-- The power sums are additive: the map `x ↦ P_a(x)` is `F₂`-linear. -/
theorem s612_pinPower_add (ι : ℕ → F) (a : ℕ) (x y : Fin N → ZMod 2) :
    pinPower ι a (x + y) = pinPower ι a x + pinPower ι a y := by
  simp only [pinPower, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- The power sums commute with scalar multiplication. -/
theorem s612_pinPower_smul (ι : ℕ → F) (a : ℕ) (c : ZMod 2) (x : Fin N → ZMod 2) :
    pinPower ι a (c • x) = c • pinPower ι a x := by
  have h : ∀ i : Fin N, (c • x) i • (ι i.val ^ a) = c • (x i • (ι i.val ^ a)) := by
    intro i
    rw [Pi.smul_apply, smul_eq_mul, smul_smul]
  simp only [pinPower]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ => h i)

/-- **Frobenius**, as in the paper: in characteristic two, `P_{2a}(x) = P_a(x)^2`. -/
theorem s612_pinPower_frobenius (ι : ℕ → F) (a : ℕ) (x : Fin N → ZMod 2) :
    pinPower ι (2 * a) x = (pinPower ι a x) ^ 2 := by
  rw [s612_pinPower_eq_sum_supp, s612_pinPower_eq_sum_supp]
  calc ∑ i ∈ s612_binSupp x, ι i.val ^ (2 * a)
      = ∑ i ∈ s612_binSupp x, (ι i.val ^ a) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Nat.mul_comm 2 a, pow_mul]
    _ = (∑ i ∈ s612_binSupp x, ι i.val ^ a) ^ 2 := (s612_pinsketch_sum_sq _ _).symm

/-- Two binary vectors with the same support of the sum: the support of `x + x'` is contained in
the union of the supports. -/
theorem s612_binSupp_add_subset (x x' : Fin N → ZMod 2) :
    s612_binSupp (x + x') ⊆ s612_binSupp x ∪ s612_binSupp x' := by
  intro i hi
  simp only [s612_binSupp, mem_filter, mem_univ, true_and, mem_union] at hi ⊢
  rcases s612_zmod2_eq_zero_or_one (x i) with hx | hx <;> rcases s612_zmod2_eq_zero_or_one (x' i) with hy | hy
  · rw [Pi.add_apply, hx, hy] at hi; simp at hi
  · exact Or.inr hy
  · exact Or.inl hx
  · rw [Pi.add_apply, hx, hy] at hi; simp at hi

end PowerSums
section Uniqueness

variable {F : Type} [Field F] [Algebra (ZMod 2) F]

/-- **Vandermonde lemma.** `m` distinct nonzero field elements cannot have `m` consecutive
vanishing power sums starting at `s`: the Vandermonde matrix of the family is invertible, so the
vector of all ones would be zero. -/
theorem s612_vandermonde_window {α : Type} [Fintype α]
    (v : α → F) (hinj : Function.Injective v) (hne : ∀ i, v i ≠ 0) (s : ℕ)
    (h : ∀ j : Fin (Fintype.card α), ∑ i : α, v i ^ (s + j.val) = 0) :
    Fintype.card α = 0 := by
  classical
  by_contra hcard
  have hpos : 0 < Fintype.card α := Nat.pos_of_ne_zero hcard
  let v' : Fin (Fintype.card α) → F := fun k => v ((Fintype.equivFin α).symm k)
  have hinj' : Function.Injective v' := by
    intro a b hab
    exact (Fintype.equivFin α).symm.injective (hinj hab)
  have hne' : ∀ k : Fin (Fintype.card α), v' k ≠ 0 := fun k => hne _
  have h' : ∀ j : Fin (Fintype.card α),
      ∑ k : Fin (Fintype.card α), v' k ^ (s + j.val) = 0 := by
    intro j
    have hsumeq := Fintype.sum_equiv (Fintype.equivFin α)
      (fun i : α => v i ^ (s + j.val)) (fun k : Fin (Fintype.card α) => v' k ^ (s + j.val))
      (fun i => by simp [v'])
    rw [← hsumeq]
    exact h j
  -- the vector of `s`-th powers and its Vandermonde image
  let c : Fin (Fintype.card α) → F := fun k => v' k ^ s
  have hker : Matrix.mulVec (Matrix.transpose (Matrix.vandermonde v')) c = 0 := by
    funext j
    simp only [Pi.zero_apply]
    have h0 := h' j
    have hthis : Matrix.mulVec (Matrix.transpose (Matrix.vandermonde v')) c j
        = ∑ k : Fin (Fintype.card α), v' k ^ (s + j.val) := by
      rw [Matrix.mulVec_apply_eq_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Matrix.transpose_apply, Matrix.vandermonde_apply]
      show v' k ^ (j : ℕ) * v' k ^ s = v' k ^ (s + j.val)
      rw [← pow_add, Nat.add_comm]
    rw [hthis, h0]
  have hdet : (Matrix.transpose (Matrix.vandermonde v')).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hinj'
  have hc : c = 0 :=
    Matrix.mulVec_injective_of_det_ne_zero hdet (by rw [hker, Matrix.mulVec_zero])
  have hlast : v' ⟨0, hpos⟩ ^ s = 0 := by
    have := congrFun hc ⟨0, hpos⟩
    simpa [c] using this
  exact (pow_ne_zero s (hne' ⟨0, hpos⟩)) hlast

/-- **Proposition 2.1, recovery of every light vector**, as in the paper: a vector of weight at
most `t` is determined by its syndrome `Pin_{N,t}(x)`. -/
theorem s612_pin_unique {N t : ℕ} (ι : ℕ → F) (h0 : ∀ v < N, ι v ≠ 0)
    (hinj : Set.InjOn ι (Set.Iio N)) {x x' : Fin N → ZMod 2}
    (hx : (univ.filter fun i => x i = 1).card ≤ t)
    (hx' : (univ.filter fun i => x' i = 1).card ≤ t)
    (hp : pin ι t x = pin ι t x') : x = x' := by
  classical
  set y : Fin N → ZMod 2 := x + x' with hy
  -- the weight of the difference is at most `2t`
  have hm2 : (s612_binSupp y).card ≤ 2 * t := by
    calc (s612_binSupp y).card ≤ (s612_binSupp x ∪ s612_binSupp x').card :=
          Finset.card_le_card (s612_binSupp_add_subset x x')
      _ ≤ (s612_binSupp x).card + (s612_binSupp x').card := Finset.card_union_le _ _
      _ ≤ t + t := Nat.add_le_add hx hx'
      _ = 2 * t := by omega
  -- the odd power sums vanish
  have hodd : ∀ j : Fin t, pinPower ι (2 * j.val + 1) y = 0 := by
    intro j
    have hpj : pinPower ι (2 * j.val + 1) x = pinPower ι (2 * j.val + 1) x' := by
      have h1 := congrFun hp j
      simpa [pin] using h1
    rw [hy, s612_pinPower_add, hpj, s612_pinsketch_add_self]
  -- Frobenius upgrades this to all power sums up to `2t - 1`
  have hP : ∀ a, 1 ≤ a → a ≤ 2 * t - 1 → pinPower ι a y = 0 := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro ha1 ha2
      rcases Nat.even_or_odd a with he | ho
      · obtain ⟨k, rfl⟩ := he
        have hkpos : 0 < k := by omega
        have hklt : k < k + k := by omega
        have hk1 : 1 ≤ k := hkpos
        have hk2 : k ≤ 2 * t - 1 := by omega
        have hstep : pinPower ι (k + k) y = (pinPower ι k y) ^ 2 := by
          rw [show k + k = 2 * k by omega, s612_pinPower_frobenius]
        rw [hstep, ih k hklt hk1 hk2]
        simp
      · obtain ⟨k, rfl⟩ := ho
        have hkt : k < t := by omega
        exact hodd ⟨k, hkt⟩
  -- the window of `|supp y|` consecutive power sums that vanishes
  have hm0 : (s612_binSupp y).card = 0 := by
    have hcard : Fintype.card {i : Fin N // i ∈ s612_binSupp y} = (s612_binSupp y).card := by
      simp
    have hz : Fintype.card {i : Fin N // i ∈ s612_binSupp y} = 0 := by
      refine s612_vandermonde_window (α := {i : Fin N // i ∈ s612_binSupp y})
        (v := fun i => ι (i : Fin N).val) ?_ ?_
        (if Even (s612_binSupp y).card then 0 else 1) ?_
      · intro a b hab
        exact Subtype.ext (Fin.ext (hinj a.1.isLt b.1.isLt hab))
      · intro i
        exact h0 i.1.val i.1.isLt
      · intro j
        have hjlt : j.val < (s612_binSupp y).card := by
          rw [← hcard]
          exact j.isLt
        have h1 : pinPower ι ((if Even (s612_binSupp y).card then 0 else 1) + j.val) y = 0 := by
          by_cases hme : Even (s612_binSupp y).card
          · rw [if_pos hme, Nat.zero_add]
            by_cases hj0 : j.val = 0
            · rw [hj0, s612_pinPower_eq_sum_supp]
              simp only [pow_zero]
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, s612_pinsketch_natCast_eq_ite, if_pos hme]
            · have ha1 : 1 ≤ j.val := Nat.pos_of_ne_zero hj0
              have ha2 : j.val ≤ 2 * t - 1 := by omega
              exact hP j.val ha1 ha2
          · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hme
            rw [if_neg hme]
            have ha1 : 1 ≤ 1 + j.val := by omega
            have ha2 : 1 + j.val ≤ 2 * t - 1 := by omega
            exact hP (1 + j.val) ha1 ha2
        rw [s612_pinPower_eq_sum_supp] at h1
        exact (Finset.sum_coe_sort (s612_binSupp y)
          (fun i : Fin N => ι i.val ^ ((if Even (s612_binSupp y).card then 0 else 1) + j.val))).trans h1
    rw [hcard] at hz
    exact hz
  -- hence the difference vanishes
  have hempty : s612_binSupp y = ∅ := Finset.card_eq_zero.mp hm0
  have hy0 : y = 0 := by
    funext i
    have hi : i ∉ s612_binSupp y := by rw [hempty]; simp
    simp only [s612_binSupp, mem_filter, mem_univ, true_and, not_not] at hi
    rcases s612_zmod2_eq_zero_or_one (y i) with h | h
    · exact h
    · exact absurd h hi
  funext i
  have hxy : x i + x' i = 0 := by
    have h1 := congrFun hy0 i
    simpa [hy, Pi.add_apply] using h1
  exact s612_pinsketch_eq_of_add_eq_zero hxy

end Uniqueness


/-! ## Generic finite-probability helpers -/

lemma prU_nonneg {α : Type} [Fintype α] (P : α → Prop) : 0 ≤ prU P := by
  unfold prU
  positivity

lemma prU_le_one {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) : prU P ≤ 1 := by
  classical
  unfold prU
  have hc : (0:ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_one hc]
  have h := Finset.card_filter_le (s := (univ : Finset α)) (p := P)
  have h2 : ((univ.filter P).card : ℝ) ≤ ((univ : Finset α).card : ℝ) := by exact_mod_cast h
  simpa using h2

lemma expU_le {α : Type} [Fintype α] {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : expU f ≤ expU g := by
  unfold expU
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (by positivity)

lemma card_filter_classical {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ((s.filter p).card : ℝ) =
      ((@Finset.filter α p (fun a => Classical.propDecidable (p a)) s).card : ℝ) :=
  congrArg (fun z : Finset α => (z.card : ℝ))
    (Finset.filter_congr_decidable s p (fun a => Classical.propDecidable (p a))).symm

lemma expU_indicator {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    expU (fun a => if P a then (1:ℝ) else 0) = prU P := by
  have hsum : (∑ a : α, if P a then (1:ℝ) else 0) =
      ((@Finset.filter α P (fun a => Classical.propDecidable (P a)) univ).card : ℝ) := by
    have h1 : (∑ a : α, if P a then (1:ℝ) else 0) =
        ((∑ a : α, if P a then (1:ℕ) else 0 : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> simp
    rw [h1, Finset.sum_boole]
    exact card_filter_classical univ P
  unfold expU prU
  rw [hsum]

lemma expU_sum_finset {α ι : Type} [Fintype α] (s : Finset ι) (f : ι → α → ℝ) :
    expU (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, expU (f i) := by
  unfold expU
  rw [← Finset.sum_div, Finset.sum_comm]

lemma expU_const {α : Type} [Fintype α] [Nonempty α] (c : ℝ) : expU (fun _ : α => c) = c := by
  unfold expU
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : ((Fintype.card α : ℕ) : ℝ) ≠ 0 := by
    have h : 0 < Fintype.card α := Fintype.card_pos
    exact_mod_cast h.ne'
  field_simp

lemma expU_fst_prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (f : α → ℝ) : expU (fun p : α × β => f p.1) = expU f := by
  have hsum : (∑ p : α × β, f p.1) = (Fintype.card β : ℝ) * (∑ a : α, f a) := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
  have hb : ((Fintype.card β : ℕ) : ℝ) ≠ 0 := by
    have h : 0 < Fintype.card β := Fintype.card_pos
    exact_mod_cast h.ne'
  have ha : ((Fintype.card α : ℕ) : ℝ) ≠ 0 := by
    have h : 0 < Fintype.card α := Fintype.card_pos
    exact_mod_cast h.ne'
  unfold expU
  rw [hsum, Fintype.card_prod, Nat.cast_mul]
  field_simp

lemma prU_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (P : β → Prop) :
    prU (fun a => P (e a)) = prU P := by
  classical
  unfold prU
  rw [Fintype.card_congr e]
  have h : (univ.filter fun a : α => P (e a)).card = (univ.filter P).card := by
    refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
    · intro a ha
      simpa using ha
    · intro a1 _ a2 _ h
      exact e.injective h
    · intro b hb
      exact ⟨e.symm b, by simpa using hb, by simp⟩
  rw [h]

lemma expU_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    expU (fun a => f (e a)) = expU f := by
  unfold expU
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

/-! ## Row geometry -/

open Classical in
lemma mem_rowImage {N m : ℕ} {π : Equiv.Perm (Fin N)} {j : ℕ} {S : Finset ℕ} {y : ℕ} :
    y ∈ rowImage N m π j S ↔
      ∃ i : Fin N, i.val ∈ S ∧ (π i).val % m = j ∧ (π i).val / m = y := by
  rw [rowImage, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    exact ⟨i, hi.2.1, hi.2.2, rfl⟩
  · rintro ⟨i, hS, hmod, hdiv⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hS, hmod⟩, hdiv⟩

lemma rowImage_mono {N m : ℕ} (π : Equiv.Perm (Fin N)) (j : ℕ) {S T : Finset ℕ}
    (h : S ⊆ T) : rowImage N m π j S ⊆ rowImage N m π j T := by
  intro y hy
  rw [mem_rowImage] at hy ⊢
  obtain ⟨i, hiS, h1, h2⟩ := hy
  exact ⟨i, h hiS, h1, h2⟩

lemma rowImage_card_le {N m : ℕ} (π : Equiv.Perm (Fin N)) (j : ℕ) {S T : Finset ℕ}
    (h : S ⊆ T) : (rowImage N m π j S).card ≤ (rowImage N m π j T).card :=
  Finset.card_le_card (rowImage_mono π j h)

/-- A position `t < N` sits in row `t % m` at local index `t / m`, which is smaller than the row
length. -/
lemma div_lt_rowLen {N m : ℕ} (hm : 0 < m) {t : ℕ} (ht : t < N) :
    t / m < rowLen N m (t % m) := by
  set r := t % m
  have hrlt : r < m := Nat.mod_lt _ hm
  have ht_eq : m * (t / m) + r = t := Nat.div_add_mod t m
  have hmaps : Set.MapsTo (fun a => m * a + r) ↑(range (t / m + 1))
      ↑((range N).filter fun p => p % m = r) := by
    intro a ha
    simp only [mem_coe, mem_range] at ha
    simp only [mem_coe, mem_filter, mem_range]
    refine ⟨?_, ?_⟩
    · have h1 : m * a ≤ m * (t / m) := Nat.mul_le_mul_left m (by omega)
      omega
    · rw [show m * a + r = r + m * a by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt]
  have hinj : Set.InjOn (fun a => m * a + r) ↑(range (t / m + 1)) := by
    intro a _ b _ hab
    have h : m * a = m * b := Nat.add_right_cancel hab
    exact Nat.eq_of_mul_eq_mul_left hm h
  have hle := Finset.card_le_card_of_injOn (fun a => m * a + r) hmaps hinj
  rw [card_range] at hle
  simpa [rowLen] using hle

lemma rowImage_subset_range_rowLen {N m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin N)) (j : ℕ)
    (S : Finset ℕ) : rowImage N m π j S ⊆ range (rowLen N m j) := by
  intro y hy
  rw [mem_rowImage] at hy
  obtain ⟨i, -, hmod, hdiv⟩ := hy
  rw [mem_range, ← hdiv, ← hmod]
  exact div_lt_rowLen hm (π i).isLt

/-- The cardinality of a row image is the number of source positions of `S` landing in that row. -/
lemma rowImage_card_eq_sum {N m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin N)) (j : ℕ)
    (S : Finset ℕ) :
    (rowImage N m π j S).card =
      ∑ i : Fin N, if (i.val ∈ S ∧ (π i).val % m = j) then 1 else 0 := by
  classical
  rw [rowImage, Finset.card_image_of_injOn (f := fun i : Fin N => (π i).val / m)]
  · rw [Finset.card_filter]
  · intro a ha b hb hab
    simp only [mem_coe, mem_filter, mem_univ, true_and] at ha hb
    have hab' : (π a).val / m = (π b).val / m := hab
    have h1 : (π a).val = (π b).val := by
      calc (π a).val = m * ((π a).val / m) + (π a).val % m := (Nat.div_add_mod _ _).symm
        _ = m * ((π b).val / m) + (π b).val % m := by rw [hab', ha.2, hb.2]
        _ = (π b).val := Nat.div_add_mod _ _
    exact π.injective (Fin.ext h1)

/-- The row loads of the labels `0, …, d-1` sum to `d`. -/
lemma sum_refLoad {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) (π : Equiv.Perm (Fin n)) :
    ∑ j ∈ range d, (rowImage n d π j (range d)).card = d := by
  classical
  have h1 : ∀ j ∈ range d, (rowImage n d π j (range d)).card =
      ∑ i : Fin n, if (i.val ∈ range d ∧ (π i).val % d = j) then 1 else 0 := by
    intro j _
    exact rowImage_card_eq_sum hd π j (range d)
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ i : Fin n,
      (∑ j ∈ range d, if (i.val ∈ range d ∧ (π i).val % d = j) then 1 else 0)
        = if i.val < d then 1 else 0 := by
    intro i
    by_cases hi : i.val < d
    · rw [if_pos hi]
      have hmem : (π i).val % d ∈ range d := mem_range.mpr (Nat.mod_lt _ hd)
      rw [Finset.sum_eq_single ((π i).val % d)]
      · rw [if_pos ⟨mem_range.mpr hi, rfl⟩]
      · intro b _ hb
        rw [if_neg]
        intro hcon
        exact hb hcon.2.symm
      · intro hnot
        exact absurd hmem hnot
    · rw [if_neg hi]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      intro hcon
      exact hi (mem_range.mp hcon.1)
  rw [Finset.sum_congr rfl fun i _ => h2 i]
  have h3 : (∑ i : Fin n, if i.val < d then (1:ℕ) else 0) = d := by
    rw [Finset.sum_boole]
    have h5 : (univ.filter fun i : Fin n => i.val < d).card = (univ : Finset (Fin d)).card := by
      refine Finset.card_bij (fun (a : Fin n)
        (ha : a ∈ univ.filter fun i : Fin n => i.val < d) =>
        (⟨a.val, by simpa using ha⟩ : Fin d)) ?_ ?_ ?_
      · intro a ha
        simp
      · intro a1 ha1 a2 ha2 h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro b _
        exact ⟨⟨b.val, b.isLt.trans_le hdn⟩, by simp [b.isLt], by simp⟩
    have h6 : (univ : Finset (Fin d)).card = d := by simp
    rw [h5, h6]
    simp
  rw [h3]

/-! ## Uniform permutation: position and pair marginals -/

lemma prU_mul_left {n : ℕ} (τ : Equiv.Perm (Fin n)) (Q : Equiv.Perm (Fin n) → Prop) :
    prU (fun π => Q (τ * π)) = prU Q := by
  have h := prU_equiv (Equiv.mulLeft τ) Q
  simpa [Equiv.mulLeft] using h

lemma exists_perm_pair {α : Type} [DecidableEq α] {a b a' b' : α}
    (hab : a ≠ b) (hab' : a' ≠ b') : ∃ τ : Equiv.Perm α, τ a = a' ∧ τ b = b' := by
  classical
  refine ⟨Equiv.swap (Equiv.swap a a' b) b' * Equiv.swap a a', ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    rw [Equiv.swap_apply_of_ne_of_ne]
    · intro hc
      have h2 := congrArg (Equiv.swap a a') hc
      simp at h2
      exact hab h2
    · exact hab'
  · rw [Equiv.Perm.mul_apply]
    by_cases h : Equiv.swap a a' b = b'
    · rw [h]; simp
    · rw [Equiv.swap_apply_left]

lemma prU_pos_eq {n : ℕ} (i : Fin n) (a a' : Fin n) :
    prU (fun π : Equiv.Perm (Fin n) => π i = a) =
      prU (fun π : Equiv.Perm (Fin n) => π i = a') := by
  have h := prU_mul_left (Equiv.swap a a') (fun π : Equiv.Perm (Fin n) => π i = a')
  rw [← h]
  congr 1
  ext π
  rw [Equiv.Perm.mul_apply]
  constructor
  · intro hc
    have h2 := congrArg (Equiv.swap a a') hc
    simpa [Equiv.swap_apply_self] using h2
  · intro hc
    have h2 := congrArg (Equiv.swap a a') hc
    simpa [Equiv.swap_apply_self] using h2

lemma sum_prU_pos {n : ℕ} (i : Fin n) :
    ∑ a : Fin n, prU (fun π : Equiv.Perm (Fin n) => π i = a) = 1 := by
  have h : ∑ a : Fin n, prU (fun π : Equiv.Perm (Fin n) => π i = a)
      = expU (fun π : Equiv.Perm (Fin n) => ∑ a : Fin n, if π i = a then (1:ℝ) else 0) := by
    rw [expU_sum_finset]
    exact Finset.sum_congr rfl fun a _ => (expU_indicator _).symm
  rw [h]
  have hpt : ∀ π : Equiv.Perm (Fin n),
      (∑ a : Fin n, if π i = a then (1:ℝ) else 0) = 1 := by
    intro π
    rw [Finset.sum_ite_eq]
    simp
  rw [show (fun π : Equiv.Perm (Fin n) => ∑ a : Fin n, if π i = a then (1:ℝ) else 0)
      = fun _ => (1:ℝ) from funext hpt, expU_const]

lemma prU_pos {n : ℕ} (hn : 0 < n) (i a : Fin n) :
    prU (fun π : Equiv.Perm (Fin n) => π i = a) = 1 / (n : ℝ) := by
  have hall : ∀ a' : Fin n, prU (fun π : Equiv.Perm (Fin n) => π i = a') =
      prU (fun π : Equiv.Perm (Fin n) => π i = a) := fun a' => prU_pos_eq i a' a
  have hsum : ∑ a' : Fin n, prU (fun π : Equiv.Perm (Fin n) => π i = a') = 1 := sum_prU_pos i
  rw [Finset.sum_congr rfl fun a' _ => hall a', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  linarith

lemma prU_pos_mem {n : ℕ} (hn : 0 < n) (i : Fin n) (S : Finset (Fin n)) :
    prU (fun π : Equiv.Perm (Fin n) => π i ∈ S) = (S.card : ℝ) / n := by
  have hpt : ∀ π : Equiv.Perm (Fin n),
      (∑ a ∈ S, if π i = a then (1:ℝ) else 0) = if π i ∈ S then (1:ℝ) else 0 := by
    intro π
    rw [Finset.sum_ite_eq]
  have h1 : prU (fun π : Equiv.Perm (Fin n) => π i ∈ S)
      = ∑ a ∈ S, prU (fun π : Equiv.Perm (Fin n) => π i = a) := by
    rw [← expU_indicator (fun π : Equiv.Perm (Fin n) => π i ∈ S)]
    rw [show (fun π : Equiv.Perm (Fin n) => if π i ∈ S then (1:ℝ) else 0)
        = fun π => ∑ a ∈ S, if π i = a then (1:ℝ) else 0 from (funext hpt).symm]
    rw [expU_sum_finset]
    exact Finset.sum_congr rfl fun a _ => (expU_indicator _)
  rw [h1, Finset.sum_congr rfl fun a _ => prU_pos hn i a, ← Finset.sum_div, Finset.sum_const]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

lemma prU_congr {α : Type} [Fintype α] {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    prU P = prU Q := by
  unfold prU
  have h2 : (univ.filter P).card = (univ.filter Q).card :=
    congrArg Finset.card (Finset.filter_congr (fun x _ => h x))
  rw [h2]

lemma prU_false {α : Type} [Fintype α] : prU (fun _ : α => False) = 0 := by
  unfold prU
  simp

lemma prU_pair_eq_zero {n : ℕ} {i i' : Fin n} (hii : i ≠ i') (a : Fin n) :
    prU (fun π : Equiv.Perm (Fin n) => π i = a ∧ π i' = a) = 0 := by
  rw [prU_congr (Q := fun _ : Equiv.Perm (Fin n) => False) (fun π => ?_), prU_false]
  constructor
  · rintro ⟨h1, h2⟩
    exact absurd (π.injective (h1.trans h2.symm)) hii
  · intro h; exact absurd h (by simp)

lemma prU_pair_eq {n : ℕ} {i i' : Fin n} (hii : i ≠ i') {a b a' b' : Fin n}
    (hab : a ≠ b) (hab' : a' ≠ b') :
    prU (fun π : Equiv.Perm (Fin n) => π i = a ∧ π i' = b) =
      prU (fun π : Equiv.Perm (Fin n) => π i = a' ∧ π i' = b') := by
  obtain ⟨τ, hτa, hτb⟩ := exists_perm_pair (a := a) (b := b) (a' := a') (b' := b') hab hab'
  have h := prU_mul_left τ (fun π : Equiv.Perm (Fin n) => π i = a' ∧ π i' = b')
  rw [← h]
  congr 1
  ext π
  simp only [Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, hτa], by rw [h2, hτb]⟩
  · rintro ⟨h1, h2⟩
    have e1 : π i = a := by
      apply τ.injective
      rw [h1, hτa]
    have e2 : π i' = b := by
      apply τ.injective
      rw [h2, hτb]
    exact ⟨e1, e2⟩

lemma sum_prU_pair {n : ℕ} {i i' : Fin n} (hii : i ≠ i') :
    ∑ a : Fin n, ∑ b : Fin n,
      prU (fun π : Equiv.Perm (Fin n) => π i = a ∧ π i' = b) = 1 := by
  have hpt : ∀ π : Equiv.Perm (Fin n),
      (∑ a : Fin n, ∑ b : Fin n,
        if (π i = a ∧ π i' = b) then (1:ℝ) else 0) = 1 := by
    intro π
    rw [Finset.sum_eq_single (π i)]
    · rw [Finset.sum_eq_single (π i')]
      · simp
      · intro b _ hb
        rw [if_neg]
        intro h
        exact hb h.2.symm
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg]
      intro h
      exact ha h.1.symm
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  have h1 : ∑ a : Fin n, ∑ b : Fin n,
      prU (fun π : Equiv.Perm (Fin n) => π i = a ∧ π i' = b)
      = expU (fun π : Equiv.Perm (Fin n) => ∑ a : Fin n, ∑ b : Fin n,
        if (π i = a ∧ π i' = b) then (1:ℝ) else 0) := by
    rw [expU_sum_finset]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [expU_sum_finset]
    exact Finset.sum_congr rfl fun b _ => (expU_indicator _).symm
  rw [h1, show (fun π : Equiv.Perm (Fin n) => ∑ a : Fin n, ∑ b : Fin n,
        if (π i = a ∧ π i' = b) then (1:ℝ) else 0) = fun _ => (1:ℝ) from funext hpt,
    expU_const]

lemma prU_pair {n : ℕ} (hn : 2 ≤ n) {i i' : Fin n} (hii : i ≠ i') {a b : Fin n}
    (hab : a ≠ b) :
    prU (fun π : Equiv.Perm (Fin n) => π i = a ∧ π i' = b) =
      1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hC : ∀ a' b' : Fin n, a' ≠ b' →
      prU (fun π : Equiv.Perm (Fin n) => π i = a' ∧ π i' = b') =
        prU (fun π : Equiv.Perm (Fin n) => π i = a ∧ π i' = b) := by
    intro a' b' hab'
    exact prU_pair_eq hii hab' hab
  have hzero : ∀ a' : Fin n, prU (fun π : Equiv.Perm (Fin n) => π i = a' ∧ π i' = a') = 0 :=
    fun a' => prU_pair_eq_zero hii a'
  have hinner : ∀ a' : Fin n, (∑ b' : Fin n,
      prU (fun π : Equiv.Perm (Fin n) => π i = a' ∧ π i' = b')) =
      ((n : ℝ) - 1) * prU (fun π : Equiv.Perm (Fin n) => π i = a ∧ π i' = b) := by
    intro a'
    have hsplit : (∑ b' : Fin n, prU (fun π : Equiv.Perm (Fin n) => π i = a' ∧ π i' = b'))
        = ∑ b' ∈ (univ : Finset (Fin n)).erase a',
            prU (fun π : Equiv.Perm (Fin n) => π i = a' ∧ π i' = b') := by
      have h := Finset.sum_erase_add (s := (univ : Finset (Fin n)))
        (f := fun b' => prU (fun π : Equiv.Perm (Fin n) => π i = a' ∧ π i' = b'))
        (a := a') (Finset.mem_univ a')
      rw [hzero a', add_zero] at h
      exact h.symm
    rw [hsplit, Finset.sum_congr rfl fun b' hb' =>
      hC a' b' (Ne.symm (Finset.ne_of_mem_erase hb')), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ a'), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    ring
  have hsum := sum_prU_pair (i := i) (i' := i') hii
  rw [Finset.sum_congr rfl fun a' _ => hinner a', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have h1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (1:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hn' : (n : ℝ) ≠ 0 := by
    have : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    linarith
  field_simp
  field_simp at hsum
  linarith

lemma prU_pair_mem {n : ℕ} (hn : 2 ≤ n) {i i' : Fin n} (hii : i ≠ i')
    (S : Finset (Fin n)) :
    prU (fun π : Equiv.Perm (Fin n) => π i ∈ S ∧ π i' ∈ S) =
      (S.card : ℝ) * ((S.card : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hpt : ∀ π : Equiv.Perm (Fin n),
      (∑ a ∈ S, ∑ b ∈ S, if (π i = a ∧ π i' = b) then (1:ℝ) else 0)
        = if (π i ∈ S ∧ π i' ∈ S) then (1:ℝ) else 0 := by
    intro π
    by_cases h1 : π i ∈ S
    · by_cases h2 : π i' ∈ S
      · rw [if_pos ⟨h1, h2⟩, Finset.sum_eq_single (π i)]
        · rw [Finset.sum_eq_single (π i')]
          · simp
          · intro b _ hb
            split_ifs with h
            · exact absurd h.2.symm hb
            · rfl
          · intro hnot; exact absurd h2 hnot
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ => ?_
          split_ifs with h
          · exact absurd h.1.symm ha
          · rfl
        · intro hnot; exact absurd h1 hnot
      · rw [if_neg (fun h => h2 h.2)]
        refine Finset.sum_eq_zero fun a _ => ?_
        refine Finset.sum_eq_zero fun b hb => ?_
        split_ifs with h
        · exact absurd (by rw [h.2]; exact hb) h2
        · rfl
    · rw [if_neg (fun h => h1 h.1)]
      refine Finset.sum_eq_zero fun a ha => ?_
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with h
      · exact absurd (by rw [h.1]; exact ha) h1
      · rfl
  have h1 : prU (fun π : Equiv.Perm (Fin n) => π i ∈ S ∧ π i' ∈ S)
      = ∑ a ∈ S, ∑ b ∈ S,
          prU (fun π : Equiv.Perm (Fin n) => π i = a ∧ π i' = b) := by
    rw [← expU_indicator (fun π : Equiv.Perm (Fin n) => π i ∈ S ∧ π i' ∈ S)]
    rw [show (fun π : Equiv.Perm (Fin n) => if (π i ∈ S ∧ π i' ∈ S) then (1:ℝ) else 0)
        = fun π => ∑ a ∈ S, ∑ b ∈ S, if (π i = a ∧ π i' = b) then (1:ℝ) else 0
        from (funext hpt).symm]
    rw [expU_sum_finset]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [expU_sum_finset]
    exact Finset.sum_congr rfl fun b _ => (expU_indicator _)
  have hdiag : ∀ a ∈ S, (∑ b ∈ S,
      prU (fun π : Equiv.Perm (Fin n) => π i = a ∧ π i' = b)) = ((S.card : ℝ) - 1) *
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) := by
    intro a ha
    have hsplit : (∑ b ∈ S, prU (fun π : Equiv.Perm (Fin n) => π i = a ∧ π i' = b))
        = ∑ b ∈ S.erase a, prU (fun π : Equiv.Perm (Fin n) => π i = a ∧ π i' = b) := by
      have h := Finset.sum_erase_add (s := S)
        (f := fun b => prU (fun π : Equiv.Perm (Fin n) => π i = a ∧ π i' = b))
        (a := a) ha
      rw [prU_pair_eq_zero hii a, add_zero] at h
      exact h.symm
    rw [hsplit, Finset.sum_congr rfl fun b hb =>
      prU_pair (n := n) hn (i := i) (i' := i') hii (a := a) (b := b)
        (Ne.symm (Finset.ne_of_mem_erase hb)), Finset.sum_const,
      Finset.card_erase_of_mem ha, nsmul_eq_mul]
    push_cast [Finset.one_le_card.mpr ⟨a, ha⟩]
    ring
  rw [h1, Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by
    have : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    linarith
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (1:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  field_simp




/-! ## Parts 2 and 3: the word distribution -/

lemma two_mul_sum_range (t : ℕ) :
    2 * (∑ a ∈ range t, (a:ℝ)) = (t:ℝ) * ((t:ℝ) - 1) := by
  induction t with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

section Part23

variable (P : TopParams)

lemma Pn_pos (hargs : P.Args) : 0 < P.n := by
  have h1 := hargs.1; have h2 := hargs.2.1; omega

lemma Pd_pos (hargs : P.Args) : 0 < P.d := by have h1 := hargs.1; omega

lemma Pd_two (hargs : P.Args) : 2 ≤ P.d := hargs.1

lemma Pd_le_n (hargs : P.Args) : P.d ≤ P.n := hargs.2.1

lemma Pn_two (hargs : P.Args) : 2 ≤ P.n := by
  have h1 := hargs.1; have h2 := hargs.2.1; omega

/-- The positions of row `j` inside `Fin N`. -/
def rowSet (N d j : ℕ) : Finset (Fin N) := univ.filter (fun p : Fin N => p.val % d = j)

lemma mem_rowSet {N d j : ℕ} {p : Fin N} : p ∈ rowSet N d j ↔ p.val % d = j := by
  simp [rowSet]

lemma card_rowSet {N d j : ℕ} : (rowSet N d j).card = rowLen N d j := by
  have h : (rowSet N d j).image (fun p : Fin N => p.val) =
      (range N).filter (fun p => p % d = j) := by
    ext x
    simp only [rowSet, mem_image, mem_filter, mem_univ, mem_range, true_and]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p.isLt, hp⟩
    · rintro ⟨hx, hxj⟩; exact ⟨⟨x, hx⟩, hxj, rfl⟩
  rw [rowLen, ← h, Finset.card_image_of_injOn]
  intro a _ b _ hab
  exact Fin.ext hab

lemma card_fin_filter_lt {n d : ℕ} (hdn : d ≤ n) :
    (univ.filter fun i : Fin n => i.val < d).card = d := by
  have h5 : (univ.filter fun i : Fin n => i.val < d).card = (univ : Finset (Fin d)).card := by
    refine Finset.card_bij (fun (a : Fin n)
      (ha : a ∈ univ.filter fun i : Fin n => i.val < d) =>
      (⟨a.val, by simpa using ha⟩ : Fin d)) ?_ ?_ ?_
    · intro a ha; simp
    · intro a1 ha1 a2 ha2 h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro b _; exact ⟨⟨b.val, b.isLt.trans_le hdn⟩, by simp [b.isLt], by simp⟩
  rw [h5]
  simp

lemma refLoad_le (hargs : P.Args) (π : Equiv.Perm (Fin P.n)) (j : ℕ) : P.refLoad π j ≤ P.d := by
  have hdn : P.d ≤ P.n := Pd_le_n P hargs
  have hinj : Set.InjOn (fun i : Fin P.n => (π i).val / P.d)
      ↑(univ.filter fun i : Fin P.n => i.val ∈ range P.d ∧ (π i).val % P.d = j) := by
    intro a ha b hb hab
    simp only [mem_coe, mem_filter, mem_univ, true_and] at ha hb
    have hab' : (π a).val / P.d = (π b).val / P.d := hab
    have h1 : (π a).val = (π b).val := by
      calc (π a).val = P.d * ((π a).val / P.d) + (π a).val % P.d := (Nat.div_add_mod _ _).symm
        _ = P.d * ((π b).val / P.d) + (π b).val % P.d := by rw [hab', ha.2, hb.2]
        _ = (π b).val := Nat.div_add_mod _ _
    exact π.injective (Fin.ext h1)
  have hcard : P.refLoad π j =
      (univ.filter fun i : Fin P.n => i.val ∈ range P.d ∧ (π i).val % P.d = j).card := by
    show (rowImage P.n P.d π j (range P.d)).card = _
    rw [rowImage, Finset.card_image_of_injOn (f := fun i : Fin P.n => (π i).val / P.d)]
    exact hinj
  rw [hcard]
  calc (univ.filter fun i : Fin P.n => i.val ∈ range P.d ∧ (π i).val % P.d = j).card
      ≤ (univ.filter fun i : Fin P.n => i.val < P.d).card := by
        refine Finset.card_le_card ?_
        intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        simpa using hi.1
    _ = P.d := card_fin_filter_lt hdn

lemma q_nonneg (a : ℕ) : 0 ≤ P.q a :=
  Finset.sum_nonneg fun j _ => prU_nonneg _

lemma q_zero_of_gt (hargs : P.Args) {a : ℕ} (ha : P.d < a) : P.q a = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have h : (fun π : Equiv.Perm (Fin P.n) => a ≤ P.refLoad π j) = fun _ => False := by
    funext π
    simp only [eq_iff_iff, iff_false]
    intro hle
    have := refLoad_le P hargs π j
    omega
  rw [h, prU_false]

lemma sum_indicator_le' {t n : ℕ} (ht : t ≤ n) :
    (∑ a ∈ range n, if a + 1 ≤ t then (1:ℝ) else 0) = (t : ℝ) := by
  rw [Finset.sum_boole]
  have h : (range n).filter (fun a => a + 1 ≤ t) = range t := by
    ext a; simp only [mem_filter, mem_range]; omega
  rw [h, card_range]

lemma sum_indicator_mul_two {t n : ℕ} (ht : t ≤ n) :
    2 * (∑ a ∈ range n, (a:ℝ) * (if a + 1 ≤ t then (1:ℝ) else 0)) =
      (t:ℝ) * ((t:ℝ) - 1) := by
  have h : (range n).filter (fun a => a + 1 ≤ t) = range t := by
    ext a; simp only [mem_filter, mem_range]; omega
  have h1 : ∀ a ∈ range n,
      (a:ℝ) * (if a + 1 ≤ t then (1:ℝ) else 0) = (if a + 1 ≤ t then (a:ℝ) else 0) := by
    intro a _; split_ifs <;> ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, h]
  exact two_mul_sum_range t

lemma rowLen_le {N m j : ℕ} (hm : 0 < m) : m * rowLen N m j ≤ N + m := by
  rcases Nat.eq_zero_or_pos (rowLen N m j) with h0 | hpos
  · rw [h0]; omega
  · have hinj : Set.InjOn (fun p : ℕ => p / m)
        ↑((range N).filter (fun p => p % m = j)) := by
      intro a ha b hb hab
      simp only [mem_coe, mem_filter, mem_range] at ha hb
      have hab' : a / m = b / m := hab
      have h1 : a = b := by
        calc a = m * (a / m) + a % m := (Nat.div_add_mod _ _).symm
          _ = m * (b / m) + b % m := by rw [hab', ha.2, hb.2]
          _ = b := Nat.div_add_mod _ _
      exact h1
    have himg : ((range N).filter (fun p => p % m = j)).image (fun p => p / m) =
        range (rowLen N m j) := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro y hy
        rw [mem_image] at hy
        obtain ⟨p, hp, rfl⟩ := hy
        rw [mem_range]
        rw [← (mem_filter.mp hp).2]
        exact div_lt_rowLen hm (by simpa using (mem_filter.mp hp).1)
      · rw [Finset.card_image_of_injOn hinj, rowLen, card_range]
    have hlast : rowLen N m j - 1 ∈ ((range N).filter (fun p => p % m = j)).image
        (fun p => p / m) := by
      rw [himg]
      exact mem_range.mpr (by omega)
    rw [mem_image] at hlast
    obtain ⟨p, hp, hpv⟩ := hlast
    rw [mem_filter, mem_range] at hp
    have hpe : p = m * (rowLen N m j - 1) + j := by
      rw [← hpv, ← hp.2]
      exact (Nat.div_add_mod p m).symm
    have hrow : rowLen N m j = (rowLen N m j - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    have hmul : m * (rowLen N m j - 1) = p - j := by
      rw [hpe, Nat.add_sub_cancel]
    calc m * rowLen N m j = m * ((rowLen N m j - 1) + 1) := by congr 1
      _ = m * (rowLen N m j - 1) + m := by ring
      _ = (p - j) + m := by rw [hmul]
      _ ≤ N + m := by omega

lemma sum_rowLen {N d : ℕ} (hd : 0 < d) : ∑ j ∈ range d, rowLen N d j = N := by
  have h : (∑ j ∈ range d, rowLen N d j)
      = ∑ j ∈ range d, ((range N).filter (fun p => p % d = j)).card := rfl
  rw [h, ← Finset.card_eq_sum_card_fiberwise (s := range N) (t := range d)
    (f := fun p => p % d) (fun p hp => mem_range.mpr (Nat.mod_lt _ hd))]
  simp

lemma sum_rowLen_sq_le {n d : ℕ} (hd : 0 < d) :
    (∑ j ∈ range d, (rowLen n d j : ℝ) * (rowLen n d j : ℝ)) ≤ ((n:ℝ) / d + 1) * n := by
  have hd' : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hb : ∀ j, (rowLen n d j : ℝ) ≤ (n:ℝ) / d + 1 := by
    intro j
    have h := rowLen_le (N := n) (m := d) (j := j) hd
    have h2 : (d:ℝ) * (rowLen n d j : ℝ) ≤ (n:ℝ) + d := by exact_mod_cast h
    have he : (n:ℝ) / d + 1 = ((n:ℝ) + d) / d := by field_simp
    rw [he, le_div_iff₀ hd']
    linarith
  calc (∑ j ∈ range d, (rowLen n d j : ℝ) * (rowLen n d j : ℝ))
      ≤ ∑ j ∈ range d, (rowLen n d j : ℝ) * ((n:ℝ) / d + 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (hb j) (Nat.cast_nonneg _)
    _ = ((n:ℝ) / d + 1) * ∑ j ∈ range d, (rowLen n d j : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ((n:ℝ) / d + 1) * n := by
        rw [← Nat.cast_sum, sum_rowLen hd]

lemma sum_rowLen_mul_pred_le {n d : ℕ} (hd : 0 < d) :
    (∑ j ∈ range d, (rowLen n d j : ℝ) * ((rowLen n d j : ℝ) - 1)) ≤ (n:ℝ) * n / d := by
  have h1 : (∑ j ∈ range d, (rowLen n d j : ℝ) * ((rowLen n d j : ℝ) - 1))
      = (∑ j ∈ range d, (rowLen n d j : ℝ) * (rowLen n d j : ℝ))
        - (∑ j ∈ range d, (rowLen n d j : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : (∑ j ∈ range d, (rowLen n d j : ℝ)) = (n:ℝ) := by
    rw [← Nat.cast_sum, sum_rowLen hd]
  have h3 := sum_rowLen_sq_le (n := n) (d := d) hd
  rw [h1, h2]
  have : ((n:ℝ) / d + 1) * n - n = (n:ℝ) * n / d := by field_simp; ring
  linarith

end Part23

section Moments

variable (P : TopParams)

lemma expU_refLoad (hargs : P.Args) (j : ℕ) :
    expU (fun π : Equiv.Perm (Fin P.n) => (P.refLoad π j : ℝ)) =
      (P.d : ℝ) * (rowLen P.n P.d j : ℝ) / (P.n : ℝ) := by
  have hd : 0 < P.d := Pd_pos P hargs
  have hdn : P.d ≤ P.n := Pd_le_n P hargs
  have hn : 0 < P.n := Pn_pos P hargs
  have hfun : (fun π : Equiv.Perm (Fin P.n) => (P.refLoad π j : ℝ)) =
      fun π => ∑ i : Fin P.n, (if (i.val < P.d ∧ (π i).val % P.d = j) then (1:ℝ) else 0) := by
    funext π
    have hT : P.refLoad π j = (rowImage P.n P.d π j (range P.d)).card := rfl
    rw [hT, rowImage_card_eq_sum hd π j (range P.d), Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mem_range]
    split_ifs <;> simp
  rw [hfun, expU_sum_finset]
  have hterm : ∀ i : Fin P.n, expU (fun π : Equiv.Perm (Fin P.n) =>
      (if (i.val < P.d ∧ (π i).val % P.d = j) then (1:ℝ) else 0)) =
      if i.val < P.d then (rowLen P.n P.d j : ℝ) / (P.n : ℝ) else 0 := by
    intro i
    by_cases hi : i.val < P.d
    · rw [if_pos hi]
      have hfun2 : (fun π : Equiv.Perm (Fin P.n) =>
          (if (i.val < P.d ∧ (π i).val % P.d = j) then (1:ℝ) else 0)) =
          fun π => (if π i ∈ rowSet P.n P.d j then (1:ℝ) else 0) := by
        funext π
        simp only [hi, true_and]
        congr 1
        exact propext (mem_rowSet (N := P.n) (d := P.d) (j := j) (p := π i)).symm
      rw [hfun2, expU_indicator, prU_pos_mem hn i (rowSet P.n P.d j), card_rowSet]
    · rw [if_neg hi]
      have h0 : (fun π : Equiv.Perm (Fin P.n) =>
          (if (i.val < P.d ∧ (π i).val % P.d = j) then (1:ℝ) else 0)) = fun _ => (0:ℝ) := by
        funext π
        rw [if_neg]
        intro h
        exact hi h.1
      rw [h0, expU_const]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  rw [← Finset.sum_filter, Finset.sum_const, card_fin_filter_lt hdn, nsmul_eq_mul]
  ring

lemma sum_prU_le_expU_refLoad (hargs : P.Args) (j : ℕ) :
    ∑ a ∈ range P.n, prU (fun π : Equiv.Perm (Fin P.n) => a + 1 ≤ P.refLoad π j) =
      expU (fun π : Equiv.Perm (Fin P.n) => (P.refLoad π j : ℝ)) := by
  have hdn : P.d ≤ P.n := Pd_le_n P hargs
  have hfun : ∀ a, prU (fun π : Equiv.Perm (Fin P.n) => a + 1 ≤ P.refLoad π j)
      = expU (fun π : Equiv.Perm (Fin P.n) =>
          (if a + 1 ≤ P.refLoad π j then (1:ℝ) else 0)) :=
    fun a => (expU_indicator _).symm
  rw [Finset.sum_congr rfl fun a _ => hfun a, ← expU_sum_finset]
  congr 1
  funext π
  rw [sum_indicator_le' (le_trans (refLoad_le P hargs π j) hdn)]

end Moments

/-- The indicator that position `i` sits in row `j` of the reference placement. -/
def rowInd (P : TopParams) (j : ℕ) (π : Equiv.Perm (Fin P.n)) (i : Fin P.n) : ℝ :=
  if (i.val < P.d ∧ (π i).val % P.d = j) then 1 else 0


end LinearSetReconciliation327.Main.Upstream6165
end
end S_Upstream616520261123


