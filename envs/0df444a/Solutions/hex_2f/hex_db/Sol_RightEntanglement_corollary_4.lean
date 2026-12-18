-- Prove2me | solution 1 for RightEntanglement.corollary_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:54:12.268985+00:00
-- url     : https://prove2.me/submissions/f6f85681-2a78-4323-a980-16647818e081

import Definitions.hex_b0.hex_02.Def_RightEntanglement_FMS
import Definitions.hex_f2.hex_54.Def_RightEntanglement_Tracial

open scoped ComplexOrder

namespace RightEntanglement
namespace W56

variable {𝔄 : Type*} [CStarAlgebra 𝔄]

/-- the null predicate of a functional -/
def Nul (τ : 𝔄 →ₗ[ℂ] ℂ) (a : 𝔄) : Prop := τ (star a * a) = 0

/-- equality modulo the null ideal -/
def Eqv (τ : 𝔄 →ₗ[ℂ] ℂ) (a b : 𝔄) : Prop := Nul τ (a - b)

section basic
variable {τ : 𝔄 →ₗ[ℂ] ℂ} (hτ : IsTracialState τ)
include hτ

lemma tau_pos (a : 𝔄) : 0 ≤ (τ (star a * a)).re ∧ (τ (star a * a)).im = 0 := by
  have := hτ.1 a
  rw [Complex.nonneg_iff] at this
  exact ⟨this.1, this.2.symm⟩

lemma tau_star (x : 𝔄) : τ (star x) = star (τ x) := by
  have h1 := (tau_pos hτ (1 + x)).2
  have h2 := (tau_pos hτ (1 + Complex.I • x)).2
  have h0 := (tau_pos hτ x).2
  have h3 := (tau_pos hτ (1 : 𝔄)).2
  simp only [star_add, star_one, star_smul, add_mul, mul_add, one_mul, mul_one, map_add,
    Complex.add_im, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, smul_add,
    smul_smul] at h1 h2
  simp only [star_one, one_mul] at h3
  have hI : star Complex.I = -Complex.I := by simp [Complex.star_def]
  rw [hI] at h2
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im, zero_mul, one_mul, zero_sub, sub_zero, mul_zero, neg_mul, neg_zero,
    zero_add, add_zero, neg_neg, mul_one] at h2
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re]
    nlinarith [h0, h3, h2]
  · simp only [Complex.star_def, Complex.conj_im]
    linarith

lemma tau_conj_symm (a b : 𝔄) : star (τ (star b * a)) = τ (star a * b) := by
  rw [← tau_star hτ]; simp [star_mul]

/-- Cauchy–Schwarz for the trace form. -/
lemma tau_cs (a b : 𝔄) :
    ‖τ (star a * b)‖ * ‖τ (star b * a)‖ ≤ (τ (star a * a)).re * (τ (star b * b)).re := by
  let c : PreInnerProductSpace.Core ℂ 𝔄 :=
    { inner := fun x y => τ (star x * y)
      conj_inner_symm := fun x y => by
        simpa using tau_conj_symm hτ x y
      re_inner_nonneg := fun x => (tau_pos hτ x).1
      add_left := fun x y z => by simp [star_add, add_mul]
      smul_left := fun x y r => by simp [star_smul, smul_mul_assoc] }
  exact @InnerProductSpace.Core.inner_mul_inner_self_le ℂ 𝔄 _ _ _ c a b

lemma tau_star_mul_eq_zero {a : 𝔄} (ha : Nul τ a) (w : 𝔄) : τ (star a * w) = 0 := by
  have h := tau_cs hτ a w
  rw [ha] at h
  simp only [Complex.zero_re, zero_mul] at h
  have h2 : ‖τ (star w * a)‖ = ‖τ (star a * w)‖ := by
    rw [← tau_conj_symm hτ a w, norm_star]
  rw [h2] at h
  have : ‖τ (star a * w)‖ = 0 := by nlinarith [norm_nonneg (τ (star a * w))]
  exact norm_eq_zero.mp this

lemma tau_mul_eq_zero {a : 𝔄} (ha : Nul τ a) (w : 𝔄) : τ (w * a) = 0 := by
  have := tau_star_mul_eq_zero hτ ha (star w)
  have h2 : τ (w * a) = star (τ (star a * star w)) := by
    rw [← tau_star hτ]; simp [star_mul]
  rw [h2, this, star_zero]

lemma tau_eq_zero_of_nul {a : 𝔄} (ha : Nul τ a) : τ a = 0 := by
  simpa using tau_mul_eq_zero hτ ha 1

lemma nul_mul_left {a : 𝔄} (ha : Nul τ a) (c : 𝔄) : Nul τ (c * a) := by
  unfold Nul
  rw [star_mul, show star a * star c * (c * a) = star a * (star c * c * a) by noncomm_ring]
  exact tau_star_mul_eq_zero hτ ha _

lemma nul_mul_right {a : 𝔄} (ha : Nul τ a) (c : 𝔄) : Nul τ (a * c) := by
  unfold Nul
  rw [star_mul, show star c * star a * (a * c) = star c * (star a * a * c) by noncomm_ring,
    hτ.2.2, show star a * a * c * star c = star a * (a * c * star c) by noncomm_ring]
  exact tau_star_mul_eq_zero hτ ha _

lemma nul_add {a b : 𝔄} (ha : Nul τ a) (hb : Nul τ b) : Nul τ (a + b) := by
  unfold Nul
  rw [star_add, add_mul, mul_add, mul_add, map_add, map_add, map_add]
  simp only [tau_star_mul_eq_zero hτ ha, tau_star_mul_eq_zero hτ hb, add_zero]

lemma nul_smul {a : 𝔄} (ha : Nul τ a) (r : ℂ) : Nul τ (r • a) := by
  unfold Nul
  rw [star_smul, smul_mul_assoc, mul_smul_comm, map_smul, map_smul, ha]; simp

lemma nul_neg {a : 𝔄} (ha : Nul τ a) : Nul τ (-a) := by
  have := nul_smul hτ ha (-1); simpa using this

lemma nul_zero : Nul τ (0 : 𝔄) := by simp [Nul]

lemma nul_sub {a b : 𝔄} (ha : Nul τ a) (hb : Nul τ b) : Nul τ (a - b) := by
  rw [sub_eq_add_neg]; exact nul_add hτ ha (nul_neg hτ hb)

lemma nul_star {a : 𝔄} (ha : Nul τ a) : Nul τ (star a) := by
  unfold Nul; rw [star_star, hτ.2.2]; exact ha

lemma nul_sum {ι : Type*} (s : Finset ι) (f : ι → 𝔄) (h : ∀ i ∈ s, Nul τ (f i)) :
    Nul τ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nul_zero hτ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact nul_add hτ (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ### the congruence -/

lemma eqv_refl (a : 𝔄) : Eqv τ a a := by simpa [Eqv] using nul_zero hτ

lemma eqv_symm {a b : 𝔄} (h : Eqv τ a b) : Eqv τ b a := by
  unfold Eqv; rw [← neg_sub]; exact nul_neg hτ h

lemma eqv_trans {a b c : 𝔄} (h1 : Eqv τ a b) (h2 : Eqv τ b c) : Eqv τ a c := by
  unfold Eqv; rw [show a - c = (a - b) + (b - c) by abel]; exact nul_add hτ h1 h2

lemma eqv_add {a b c d : 𝔄} (h1 : Eqv τ a b) (h2 : Eqv τ c d) : Eqv τ (a + c) (b + d) := by
  unfold Eqv; rw [show a + c - (b + d) = (a - b) + (c - d) by abel]; exact nul_add hτ h1 h2

lemma eqv_sub {a b c d : 𝔄} (h1 : Eqv τ a b) (h2 : Eqv τ c d) : Eqv τ (a - c) (b - d) := by
  unfold Eqv; rw [show a - c - (b - d) = (a - b) - (c - d) by abel]; exact nul_sub hτ h1 h2

lemma eqv_neg {a b : 𝔄} (h1 : Eqv τ a b) : Eqv τ (-a) (-b) := by
  unfold Eqv; rw [show -a - -b = -(a - b) by abel]; exact nul_neg hτ h1

lemma eqv_mul_left {a b : 𝔄} (h : Eqv τ a b) (c : 𝔄) : Eqv τ (c * a) (c * b) := by
  unfold Eqv; rw [← mul_sub]; exact nul_mul_left hτ h c

lemma eqv_mul_right {a b : 𝔄} (h : Eqv τ a b) (c : 𝔄) : Eqv τ (a * c) (b * c) := by
  unfold Eqv; rw [← sub_mul]; exact nul_mul_right hτ h c

lemma eqv_mul {a b c d : 𝔄} (h1 : Eqv τ a b) (h2 : Eqv τ c d) : Eqv τ (a * c) (b * d) :=
  eqv_trans hτ (eqv_mul_right hτ h1 c) (eqv_mul_left hτ h2 b)

lemma eqv_smul {a b : 𝔄} (h : Eqv τ a b) (r : ℂ) : Eqv τ (r • a) (r • b) := by
  unfold Eqv; rw [← smul_sub]; exact nul_smul hτ h r

lemma eqv_star {a b : 𝔄} (h : Eqv τ a b) : Eqv τ (star a) (star b) := by
  unfold Eqv; rw [← star_sub]; exact nul_star hτ h

lemma eqv_of_eq {a b : 𝔄} (h : a = b) : Eqv τ a b := h ▸ eqv_refl hτ a

lemma eqv_sum {ι : Type*} (s : Finset ι) (f g : ι → 𝔄) (h : ∀ i ∈ s, Eqv τ (f i) (g i)) :
    Eqv τ (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  unfold Eqv; rw [← Finset.sum_sub_distrib]; exact nul_sum hτ s _ h

lemma tau_congr {a b : 𝔄} (h : Eqv τ a b) : τ a = τ b := by
  have := tau_eq_zero_of_nul hτ h
  rw [map_sub, sub_eq_zero] at this; exact this

lemma eqv_zero_iff (a : 𝔄) : Eqv τ a 0 ↔ Nul τ a := by simp [Eqv]

end basic

/-- squared trace 2-norm -/
noncomputable def N2 (τ : 𝔄 →ₗ[ℂ] ℂ) (z : 𝔄) : ℝ := (τ (star z * z)).re

section pos
variable {τ : 𝔄 →ₗ[ℂ] ℂ} (hτ : IsTracialState τ)
attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

omit [CStarAlgebra 𝔄] in
lemma effect_nonneg' {𝔅 : Type*} [CStarAlgebra 𝔅] [PartialOrder 𝔅] [StarOrderedRing 𝔅]
    {b e : 𝔅} (h : e = star b * b) : 0 ≤ e := h ▸ star_mul_self_nonneg b

lemma effect_nonneg {α : Type*} [Fintype α] {E : α → 𝔄} (hE : IsPOVMIn E) (a : α) :
    0 ≤ E a := by
  obtain ⟨b, hb⟩ := hE.1 a; exact hb ▸ star_mul_self_nonneg b

lemma effect_le_one {α : Type*} [Fintype α] [DecidableEq α] {E : α → 𝔄} (hE : IsPOVMIn E)
    (a : α) : E a ≤ 1 := by
  rw [← hE.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => effect_nonneg hE i)

lemma effect_pair_le_one {α : Type*} [Fintype α] [DecidableEq α] {E : α → 𝔄} (hE : IsPOVMIn E)
    (a b : α) (hab : a ≠ b) : E a + E b ≤ 1 := by
  rw [← hE.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩), ← add_assoc]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => effect_nonneg hE i)

lemma effect_selfAdjoint {α : Type*} [Fintype α] {E : α → 𝔄} (hE : IsPOVMIn E) (a : α) :
    star (E a) = E a := by
  obtain ⟨b, hb⟩ := hE.1 a; rw [hb]; simp [star_mul]

lemma sq_le_self_of {e : 𝔄} (h0 : 0 ≤ e) (h1 : e ≤ 1) : e * e ≤ e := by
  have := CStarAlgebra.pow_antitone h0 h1 (show 1 ≤ 2 by norm_num)
  simpa [pow_two] using this

lemma sq_le_one_of_effect {e : 𝔄} (h0 : 0 ≤ e) (h1 : e ≤ 1) : star e * e ≤ 1 := by
  have hs : star e = e := (IsSelfAdjoint.of_nonneg h0).star_eq
  rw [hs]; exact (sq_le_self_of h0 h1).trans h1

lemma sq_le_one_of_diff {e1 e2 : 𝔄} (h1 : 0 ≤ e1) (h2 : 0 ≤ e2) (h12 : e1 + e2 ≤ 1) :
    star (e1 - e2) * (e1 - e2) ≤ 1 := by
  have hs1 : star e1 = e1 := (IsSelfAdjoint.of_nonneg h1).star_eq
  have hs2 : star e2 = e2 := (IsSelfAdjoint.of_nonneg h2).star_eq
  have h1' : e1 ≤ 1 := le_trans (le_add_of_nonneg_right h2) h12
  have h2' : e2 ≤ 1 := le_trans (le_add_of_nonneg_left h1) h12
  have q1 := sq_le_self_of h1 h1'
  have q2 := sq_le_self_of h2 h2'
  rw [star_sub, hs1, hs2]
  have hns : 0 ≤ star (1 - (e1 + e2)) * (1 - (e1 + e2)) := star_mul_self_nonneg _
  have hst : star (1 - (e1 + e2)) = 1 - (e1 + e2) := by simp [star_sub, star_add, hs1, hs2]
  rw [hst] at hns
  calc (e1 - e2) * (e1 - e2)
      = e1 * e1 + e1 * e1 + e2 * e2 + e2 * e2 - (e1 + e2) * (e1 + e2) := by noncomm_ring
    _ ≤ e1 + e1 + e2 + e2 - (e1 + e2) * (e1 + e2) := by
        gcongr
    _ = 1 - (1 - (e1 + e2)) * (1 - (e1 + e2)) := by noncomm_ring
    _ ≤ 1 := sub_le_self _ hns

include hτ

lemma tau_nonneg_of_nonneg {y : 𝔄} (hy : 0 ≤ y) : 0 ≤ τ y := by
  rw [StarOrderedRing.nonneg_iff] at hy
  induction hy using AddSubmonoid.closure_induction with
  | mem x hx => obtain ⟨s, rfl⟩ := hx; exact hτ.1 s
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_nonneg hx hy

lemma tau_mono {a b : 𝔄} (h : a ≤ b) : τ a ≤ τ b := by
  have := tau_nonneg_of_nonneg hτ (sub_nonneg.mpr h)
  rw [map_sub, sub_nonneg] at this; exact this

lemma n2_mul_le {x : 𝔄} (hx : star x * x ≤ 1) (z : 𝔄) : N2 τ (x * z) ≤ N2 τ z := by
  unfold N2
  have h1 : star z * (star x * x) * z ≤ star z * 1 * z := star_left_conjugate_le_conjugate hx z
  have h2 := tau_mono hτ h1
  have : star (x * z) * (x * z) = star z * (star x * x) * z := by rw [star_mul]; noncomm_ring
  rw [this]; simpa using (Complex.le_def.mp h2).1

end pos

section n2
variable {τ : 𝔄 →ₗ[ℂ] ℂ} (hτ : IsTracialState τ)
include hτ

lemma n2_nonneg (z : 𝔄) : 0 ≤ N2 τ z := (tau_pos hτ z).1

lemma n2_congr {z w : 𝔄} (h : Eqv τ z w) : N2 τ z = N2 τ w := by
  unfold N2; rw [tau_congr hτ (eqv_mul (hτ := hτ) (eqv_star hτ h) h)]

lemma nul_of_n2 {z : 𝔄} (h : N2 τ z = 0) : Nul τ z := by
  unfold Nul; apply Complex.ext
  · simpa [N2] using h
  · simpa using (tau_pos hτ z).2

/-- Cauchy–Schwarz in squared form. -/
lemma cs_sq (u v : 𝔄) : ‖τ (star u * v)‖ ^ 2 ≤ N2 τ u * N2 τ v := by
  have h := tau_cs hτ u v
  have h2 : ‖τ (star v * u)‖ = ‖τ (star u * v)‖ := by
    rw [← tau_conj_symm hτ u v, norm_star]
  rw [h2] at h; unfold N2; nlinarith [h]

end n2

section generic
variable {τ : 𝔄 →ₗ[ℂ] ℂ} (hτ : IsTracialState τ)

instance instTransEqv [h : Fact (IsTracialState τ)] : Trans (Eqv τ) (Eqv τ) (Eqv τ) :=
  ⟨fun h1 h2 => eqv_trans h.out h1 h2⟩

include hτ

lemma L9a {β : Type*} [Fintype β] [DecidableEq β] {f : β → 𝔄} (hf : ∑ b, f b = 1) (x : 𝔄)
    (T : Finset β) (h : ∀ b ∉ T, Nul τ (x * f b)) : Eqv τ x (x * ∑ b ∈ T, f b) := by
  have h1 : x = x * ∑ b ∈ T, f b + x * ∑ b ∈ Tᶜ, f b := by
    rw [← mul_add, Finset.sum_add_sum_compl, hf, mul_one]
  unfold Eqv
  rw [sub_eq_of_eq_add' h1, Finset.mul_sum]
  exact nul_sum hτ _ _ fun b hb => h b (Finset.mem_compl.mp hb)

lemma L9b {α : Type*} [Fintype α] [DecidableEq α] {e : α → 𝔄} (he : ∑ a, e a = 1) (y : 𝔄)
    (S : Finset α) (h : ∀ a ∉ S, Nul τ (e a * y)) : Eqv τ y ((∑ a ∈ S, e a) * y) := by
  have h1 : y = (∑ a ∈ S, e a) * y + (∑ a ∈ Sᶜ, e a) * y := by
    rw [← add_mul, Finset.sum_add_sum_compl, he, one_mul]
  unfold Eqv
  rw [sub_eq_of_eq_add' h1, Finset.sum_mul]
  exact nul_sum hτ _ _ fun a ha => h a (Finset.mem_compl.mp ha)

/-- component matching modulo the null ideal (Lemma 9). -/
lemma L9 {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {e : α → 𝔄} {f : β → 𝔄} (he : ∑ a, e a = 1) (hf : ∑ b, f b = 1)
    (S : Finset α) (T : Finset β)
    (h : ∀ a b, (a ∈ S ∧ b ∉ T) ∨ (a ∉ S ∧ b ∈ T) → Nul τ (e a * f b)) :
    Eqv τ (∑ a ∈ S, e a) (∑ b ∈ T, f b) := by
  have h1 := L9a hτ hf (∑ a ∈ S, e a) T (fun b hb => by
    rw [Finset.sum_mul]; exact nul_sum hτ _ _ fun a ha => h a b (Or.inl ⟨ha, hb⟩))
  have h2 := L9b hτ he (∑ b ∈ T, f b) S (fun a ha => by
    rw [Finset.mul_sum]; exact nul_sum hτ _ _ fun b hb => h a b (Or.inr ⟨ha, hb⟩))
  exact eqv_trans hτ h1 (eqv_symm hτ h2)

/-- orthogonality through a third POVM. -/
lemma ortho_via {β : Type*} [Fintype β] {f : β → 𝔄} (hf : ∑ b, f b = 1)
    (hfs : ∀ b, star (f b) = f b) {x y : 𝔄} (hy : star y = y)
    (h : ∀ b, Nul τ (x * f b) ∨ Nul τ (y * f b)) : Nul τ (x * y) := by
  have : x * y = ∑ b, x * f b * y := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hf, mul_one]
  rw [this]
  refine nul_sum hτ _ _ fun b _ => ?_
  rcases h b with hb | hb
  · exact nul_mul_right hτ hb y
  · have := nul_star hτ hb
    rw [star_mul, hy, hfs] at this
    rw [mul_assoc]; exact nul_mul_left hτ this x

/-- a POVM whose effects are pairwise orthogonal mod N is projective mod N. -/
lemma idem_of_ortho {α : Type*} [Fintype α] [DecidableEq α] {e : α → 𝔄} (he : ∑ a, e a = 1)
    (h : ∀ a b, a ≠ b → Nul τ (e a * e b)) (a : α) : Eqv τ (e a * e a) (e a) := by
  have := L9a hτ he (e a) {a} (fun b hb => h a b (fun hab => hb (by simp [hab])))
  rw [Finset.sum_singleton] at this
  exact eqv_symm hτ this

end generic

/-- the perfect-play lemma: losing products are null. -/
lemma perfect_nul {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {τ : 𝔄 →ₗ[ℂ] ℂ} (hτ : IsTracialState τ) (G : Game X Y A B) (hG : G.Valid)
    {E : X → A → 𝔄} {F : Y → B → 𝔄} (hE : ∀ x, IsPOVMIn (E x)) (hF : ∀ y, IsPOVMIn (F y))
    (hwin : tracialWinOf G τ E F = 1) :
    ∀ x y a b, G.V x y a b = false → Nul τ (E x a * F y b) := by
  classical
  -- each term is a squared 2-norm
  have key : ∀ x y a b, ∃ w : 𝔄, True ∧
      τ (E x a * F y b) = τ (star w * w) := by
    intro x y a b
    obtain ⟨e, he⟩ := (hE x).1 a
    obtain ⟨f, hf⟩ := (hF y).1 b
    refine ⟨e * star f, trivial, ?_⟩
    · rw [he, hf, show star e * e * (star f * f) = (star e * e * star f) * f by noncomm_ring,
        hτ.2.2, star_mul, star_star]; congr 1; noncomm_ring
  have tnn : ∀ x y a b, 0 ≤ (τ (E x a * F y b)).re := by
    intro x y a b; obtain ⟨w, -, hw⟩ := key x y a b; rw [hw]; exact (tau_pos hτ w).1
  have tsum : ∀ x y, ∑ a, ∑ b, (τ (E x a * F y b)).re = 1 := by
    intro x y
    have : ∑ a, ∑ b, τ (E x a * F y b) = 1 := by
      rw [show ∑ a, ∑ b, τ (E x a * F y b) = τ ((∑ a, E x a) * (∑ b, F y b)) by
        rw [Finset.sum_mul_sum]; simp only [map_sum], (hE x).2, (hF y).2, mul_one, hτ.2.1]
    have h2 := congrArg Complex.re this
    simpa [Complex.re_sum] using h2
  -- the losing mass vanishes
  have hlose : ∑ x, ∑ y, G.π x y * ∑ a, ∑ b,
      (if G.V x y a b then 0 else (τ (E x a * F y b)).re) = 0 := by
    have h1 : ∀ x y, ∑ a, ∑ b, (if G.V x y a b then 0 else (τ (E x a * F y b)).re) =
        1 - ∑ a, ∑ b, (if G.V x y a b then (τ (E x a * F y b)).re else 0) := by
      intro x y; rw [← tsum x y, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp
    simp_rw [h1, mul_sub, mul_one, Finset.sum_sub_distrib]
    unfold tracialWinOf at hwin
    rw [hwin, hG.2, sub_self]
  intro x y a b hv
  have hx : ∀ x y, 0 ≤ G.π x y * ∑ a, ∑ b,
      (if G.V x y a b then 0 else (τ (E x a * F y b)).re) := fun x y =>
    mul_nonneg (hG.1 x y).le (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
      split_ifs
      · exact le_rfl
      · exact tnn _ _ _ _)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Finset.sum_nonneg fun y _ => hx x y)).mp
    hlose x (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hx x y)).mp h1 y (Finset.mem_univ _)
  have h3 := (mul_eq_zero.mp h2).resolve_left (hG.1 x y).ne'
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun b _ => by
      split_ifs
      · exact le_rfl
      · exact tnn _ _ _ _)).mp h3 a (Finset.mem_univ _)
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => by
      split_ifs
      · exact le_rfl
      · exact tnn _ _ _ _)).mp h4 b (Finset.mem_univ _)
  rw [hv] at h5
  rw [if_neg (by simp)] at h5
  obtain ⟨w, hw1, hw2⟩ := key x y a b
  rw [hw2] at h5
  have hn : Nul τ w := nul_of_n2 hτ h5
  obtain ⟨e, he⟩ := (hE x).1 a
  obtain ⟨f, hf⟩ := (hF y).1 b
  have : E x a * F y b = star e * (e * star f) * f := by rw [he, hf]; noncomm_ring
  rw [this]
  -- e * star f is null
  have hw : Nul τ (e * star f) := by
    have h6 : τ (E x a * F y b) = τ (star (e * star f) * (e * star f)) := by
      rw [he, hf, show star e * e * (star f * f) = (star e * e * star f) * f by noncomm_ring,
        hτ.2.2, star_mul, star_star]; congr 1; noncomm_ring
    unfold Nul; rw [← h6, hw2]; exact hn
  exact nul_mul_right hτ (nul_mul_left hτ hw _) f

/-! ## observables of a five-outcome measurement (outcome 0 = flag) -/

/-- `∑_l s_l A_{l+1}` -/
def obs4 (A : Fin 5 → 𝔄) (s : Fin 4 → ℂ) : 𝔄 := ∑ l : Fin 4, s l • A l.succ

lemma obs4_eq (A : Fin 5 → 𝔄) (s : Fin 4 → ℂ) :
    obs4 A s = s 0 • A 1 + s 1 • A 2 + s 2 • A 3 + s 3 • A 4 := by
  simp [obs4, Fin.sum_univ_four]

lemma obs4_add (A : Fin 5 → 𝔄) (s t : Fin 4 → ℂ) : obs4 A (s + t) = obs4 A s + obs4 A t := by
  simp [obs4, add_smul, Finset.sum_add_distrib]

lemma obs4_smul (A : Fin 5 → 𝔄) (c : ℂ) (s : Fin 4 → ℂ) : obs4 A (c • s) = c • obs4 A s := by
  simp [obs4, Finset.smul_sum, smul_smul]

lemma obs4_neg (A : Fin 5 → 𝔄) (s : Fin 4 → ℂ) : obs4 A (-s) = -obs4 A s := by
  simp [obs4, neg_smul, Finset.sum_neg_distrib]

lemma obs4_star (A : Fin 5 → 𝔄) (hA : ∀ k, star (A k) = A k) (s : Fin 4 → ℝ) :
    star (obs4 A (fun l => (s l : ℂ))) = obs4 A (fun l => (s l : ℂ)) := by
  simp [obs4, star_sum, star_smul, hA]

section obsmul
variable {τ : 𝔄 →ₗ[ℂ] ℂ} (hτ : IsTracialState τ)
include hτ

lemma obs4_mul {A : Fin 5 → 𝔄} (horth : ∀ k l, k ≠ l → Nul τ (A k * A l))
    (hidem : ∀ k, Eqv τ (A k * A k) (A k)) (s t : Fin 4 → ℂ) :
    Eqv τ (obs4 A s * obs4 A t) (obs4 A (s * t)) := by
  classical
  have h1 : obs4 A s * obs4 A t = ∑ l : Fin 4, ∑ m : Fin 4, (s l * t m) • (A l.succ * A m.succ) := by
    simp only [obs4, Finset.sum_mul_sum, smul_mul_smul_comm]
  have h2 : obs4 A (s * t) = ∑ l : Fin 4, ∑ m : Fin 4,
      (if l = m then (s l * t m) • A l.succ else 0) := by
    simp [obs4, Finset.sum_ite_eq]
  rw [h1, h2]
  refine eqv_sum hτ _ _ _ fun l _ => eqv_sum hτ _ _ _ fun m _ => ?_
  by_cases hlm : l = m
  · subst hlm; simp only [if_true]; exact eqv_smul hτ (hidem _) _
  · rw [if_neg hlm]
    have : Nul τ (A l.succ * A m.succ) := horth _ _ (fun h => hlm (Fin.succ_injective _ h))
    exact (eqv_zero_iff hτ _).mpr (nul_smul hτ this _)

end obsmul

/-! ## the Flagged Magic-Square game -/

section fms
variable {τ : 𝔄 →ₗ[ℂ] ℂ} (hτ : IsTracialState τ)
  {E : QA → Fin 5 → 𝔄} {F : QB → Fin 5 → 𝔄}
  (hE : ∀ q, IsPOVMIn (E q)) (hF : ∀ r, IsPOVMIn (F r))
  (hl : ∀ q r a b, gFMS.V q r a b = false → Nul τ (E q a * F r b))
include hτ hE hF hl

lemma nulBA {q r a b} (h : gFMS.V q r a b = false) : Nul τ (F r b * E q a) := by
  have := nul_star hτ (hl q r a b h)
  rwa [star_mul, effect_selfAdjoint (hE q), effect_selfAdjoint (hF r)] at this

lemma cell (q : QA) (r : QB) (S T : Finset (Fin 5))
    (hd : ∀ a b, (a ∈ S ∧ b ∉ T) ∨ (a ∉ S ∧ b ∈ T) → gFMS.V q r a b = false) :
    Eqv τ (∑ a ∈ S, E q a) (∑ b ∈ T, F r b) :=
  L9 hτ (hE q).2 (hF r).2 S T fun a b h => hl q r a b (hd a b h)

lemma rowA_ortho (i : Fin 3) (k l : Fin 5) (hkl : k ≠ l) : Nul τ (E (.R i) k * E (.R i) l) := by
  have hd : ∀ i : Fin 3, ∀ k l : Fin 5, k ≠ l → ∃ j : Fin 3, ∀ b : Fin 5,
      gFMS.V (.R i) (.C j) k b = false ∨ gFMS.V (.R i) (.C j) l b = false := by decide
  obtain ⟨j, hj⟩ := hd i k l hkl
  refine ortho_via hτ (hF (.C j)).2 (effect_selfAdjoint (hF _)) (effect_selfAdjoint (hE _) l)
    fun b => ?_
  rcases hj b with h | h
  · exact Or.inl (hl _ _ _ _ h)
  · exact Or.inr (hl _ _ _ _ h)

lemma colB_ortho (j : Fin 3) (k l : Fin 5) (hkl : k ≠ l) : Nul τ (F (.C j) k * F (.C j) l) := by
  have hd : ∀ j : Fin 3, ∀ k l : Fin 5, k ≠ l → ∃ i : Fin 3, ∀ a : Fin 5,
      gFMS.V (.R i) (.C j) a k = false ∨ gFMS.V (.R i) (.C j) a l = false := by decide
  obtain ⟨i, hi⟩ := hd j k l hkl
  refine ortho_via hτ (hE (.R i)).2 (effect_selfAdjoint (hE _)) (effect_selfAdjoint (hF _) l)
    fun a => ?_
  rcases hi a with h | h
  · exact Or.inl (nulBA hτ hE hF hl h)
  · exact Or.inr (nulBA hτ hE hF hl h)

lemma rowA_idem (i : Fin 3) (k : Fin 5) : Eqv τ (E (.R i) k * E (.R i) k) (E (.R i) k) :=
  idem_of_ortho hτ (hE _).2 (rowA_ortho hτ hE hF hl i) k

lemma colB_idem (j : Fin 3) (k : Fin 5) : Eqv τ (F (.C j) k * F (.C j) k) (F (.C j) k) :=
  idem_of_ortho hτ (hF _).2 (colB_ortho hτ hE hF hl j) k

lemma flag_eqv (i j : Fin 3) : Eqv τ (E (.R i) 0) (F (.C j) 0) := by
  have := cell hτ hE hF hl (.R i) (.C j) {0} {0} (by revert i j; decide)
  simpa using this

end fms

def sv0 : Fin 4 → ℂ := ![1, 1, -1, -1]
def sv1 : Fin 4 → ℂ := ![1, -1, 1, -1]
def sv2 : Fin 4 → ℂ := ![1, -1, -1, 1]
def u4 : Fin 4 → ℂ := ![1, 1, 1, 1]

lemma sv01 : sv0 * sv1 = sv2 := by ext i; fin_cases i <;> simp [sv0, sv1, sv2]
lemma sv10 : sv1 * sv0 = sv2 := by ext i; fin_cases i <;> simp [sv0, sv1, sv2]
lemma sv00 : sv0 * sv0 = u4 := by ext i; fin_cases i <;> simp [sv0, u4]
lemma sv11 : sv1 * sv1 = u4 := by ext i; fin_cases i <;> simp [sv1, u4]
lemma svn01 : (-sv0) * (-sv1) = sv2 := by ext i; fin_cases i <;> simp [sv0, sv1, sv2]

section fms2
variable {τ : 𝔄 →ₗ[ℂ] ℂ} (hτ : IsTracialState τ)
  {E : QA → Fin 5 → 𝔄} {F : QB → Fin 5 → 𝔄}
  (hE : ∀ q, IsPOVMIn (E q)) (hF : ∀ r, IsPOVMIn (F r))
  (hl : ∀ q r a b, gFMS.V q r a b = false → Nul τ (E q a * F r b))
include hτ hE hF hl

lemma OA_mul (i : Fin 3) (s t : Fin 4 → ℂ) :
    Eqv τ (obs4 (E (.R i)) s * obs4 (E (.R i)) t) (obs4 (E (.R i)) (s * t)) :=
  obs4_mul hτ (rowA_ortho hτ hE hF hl i) (rowA_idem hτ hE hF hl i) s t

lemma OB_mul (j : Fin 3) (s t : Fin 4 → ℂ) :
    Eqv τ (obs4 (F (.C j)) s * obs4 (F (.C j)) t) (obs4 (F (.C j)) (s * t)) :=
  obs4_mul hτ (colB_ortho hτ hE hF hl j) (colB_idem hτ hE hF hl j) s t

lemma obs_cell (q : QA) (r : QB) (Sp Sm Tp Tm : Finset (Fin 5)) (s t : Fin 4 → ℂ)
    (hs : obs4 (E q) s = ∑ a ∈ Sp, E q a - ∑ a ∈ Sm, E q a)
    (ht : obs4 (F r) t = ∑ b ∈ Tp, F r b - ∑ b ∈ Tm, F r b)
    (hdp : ∀ a b, (a ∈ Sp ∧ b ∉ Tp) ∨ (a ∉ Sp ∧ b ∈ Tp) → gFMS.V q r a b = false)
    (hdm : ∀ a b, (a ∈ Sm ∧ b ∉ Tm) ∨ (a ∉ Sm ∧ b ∈ Tm) → gFMS.V q r a b = false) :
    Eqv τ (obs4 (E q) s) (obs4 (F r) t) := by
  rw [hs, ht]
  exact eqv_sub hτ (cell hτ hE hF hl q r Sp Tp hdp) (cell hτ hE hF hl q r Sm Tm hdm)

omit hτ hE hF hl in
lemma obs_sv0 (A : Fin 5 → 𝔄) : obs4 A sv0 = ∑ a ∈ ({1, 2} : Finset (Fin 5)), A a -
    ∑ a ∈ ({3, 4} : Finset (Fin 5)), A a := by
  rw [obs4_eq, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; simp [sv0]; abel
omit hτ hE hF hl in
lemma obs_sv1 (A : Fin 5 → 𝔄) : obs4 A sv1 = ∑ a ∈ ({1, 3} : Finset (Fin 5)), A a -
    ∑ a ∈ ({2, 4} : Finset (Fin 5)), A a := by
  rw [obs4_eq, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; simp [sv1]; abel
omit hτ hE hF hl in
lemma obs_sv2 (A : Fin 5 → 𝔄) : obs4 A sv2 = ∑ a ∈ ({1, 4} : Finset (Fin 5)), A a -
    ∑ a ∈ ({2, 3} : Finset (Fin 5)), A a := by
  rw [obs4_eq, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; simp [sv2]; abel
omit hτ hE hF hl in
lemma obs_nsv0 (A : Fin 5 → 𝔄) : obs4 A (-sv0) = ∑ a ∈ ({3, 4} : Finset (Fin 5)), A a -
    ∑ a ∈ ({1, 2} : Finset (Fin 5)), A a := by
  rw [obs4_neg, obs_sv0]; abel
omit hτ hE hF hl in
lemma obs_nsv1 (A : Fin 5 → 𝔄) : obs4 A (-sv1) = ∑ a ∈ ({2, 4} : Finset (Fin 5)), A a -
    ∑ a ∈ ({1, 3} : Finset (Fin 5)), A a := by
  rw [obs4_neg, obs_sv1]; abel
omit hτ hE hF hl in
lemma obs_nsv2 (A : Fin 5 → 𝔄) : obs4 A (-sv2) = ∑ a ∈ ({2, 3} : Finset (Fin 5)), A a -
    ∑ a ∈ ({1, 4} : Finset (Fin 5)), A a := by
  rw [obs4_neg, obs_sv2]; abel

lemma cell00 : Eqv τ (obs4 (E (.R 0)) sv0) (obs4 (F (.C 0)) sv0) :=
  obs_cell hτ hE hF hl _ _ _ _ _ _ _ _ (obs_sv0 _) (obs_sv0 _) (by decide) (by decide)
lemma cell01 : Eqv τ (obs4 (E (.R 0)) sv1) (obs4 (F (.C 1)) sv0) :=
  obs_cell hτ hE hF hl _ _ _ _ _ _ _ _ (obs_sv1 _) (obs_sv0 _) (by decide) (by decide)
lemma cell10 : Eqv τ (obs4 (E (.R 1)) sv0) (obs4 (F (.C 0)) sv1) :=
  obs_cell hτ hE hF hl _ _ _ _ _ _ _ _ (obs_sv0 _) (obs_sv1 _) (by decide) (by decide)
lemma cell11 : Eqv τ (obs4 (E (.R 1)) sv1) (obs4 (F (.C 1)) sv1) :=
  obs_cell hτ hE hF hl _ _ _ _ _ _ _ _ (obs_sv1 _) (obs_sv1 _) (by decide) (by decide)
lemma cell20 : Eqv τ (obs4 (E (.R 2)) sv0) (obs4 (F (.C 0)) sv2) :=
  obs_cell hτ hE hF hl _ _ _ _ _ _ _ _ (obs_sv0 _) (obs_sv2 _) (by decide) (by decide)
lemma cell21 : Eqv τ (obs4 (E (.R 2)) sv1) (obs4 (F (.C 1)) sv2) :=
  obs_cell hτ hE hF hl _ _ _ _ _ _ _ _ (obs_sv1 _) (obs_sv2 _) (by decide) (by decide)
lemma cell02 : Eqv τ (obs4 (E (.R 0)) sv2) (obs4 (F (.C 2)) (-sv0)) :=
  obs_cell hτ hE hF hl _ _ _ _ _ _ _ _ (obs_sv2 _) (obs_nsv0 _) (by decide) (by decide)
lemma cell12 : Eqv τ (obs4 (E (.R 1)) sv2) (obs4 (F (.C 2)) (-sv1)) :=
  obs_cell hτ hE hF hl _ _ _ _ _ _ _ _ (obs_sv2 _) (obs_nsv1 _) (by decide) (by decide)
lemma cell22 : Eqv τ (obs4 (E (.R 2)) sv2) (obs4 (F (.C 2)) (-sv2)) :=
  obs_cell hτ hE hF hl _ _ _ _ _ _ _ _ (obs_sv2 _) (obs_nsv2 _) (by decide) (by decide)

/-- the flag `p` and the nonflag unit of a row -/
lemma OA_u4 (i : Fin 3) : Eqv τ (obs4 (E (.R i)) u4) (1 - E (.R 0) 0) := by
  have h1 : obs4 (E (.R i)) u4 = 1 - E (.R i) 0 := by
    rw [obs4_eq, ← (hE (.R i)).2, Fin.sum_univ_five]; simp [u4]; abel
  rw [h1]
  exact eqv_sub hτ (eqv_refl hτ 1)
    (eqv_trans hτ (flag_eqv hτ hE hF hl i 0) (eqv_symm hτ (flag_eqv hτ hE hF hl 0 0)))

lemma OB_u4 (j : Fin 3) : Eqv τ (obs4 (F (.C j)) u4) (1 - E (.R 0) 0) := by
  have h1 : obs4 (F (.C j)) u4 = 1 - F (.C j) 0 := by
    rw [obs4_eq, ← (hF (.C j)).2, Fin.sum_univ_five]; simp [u4]; abel
  rw [h1]
  exact eqv_sub hτ (eqv_refl hτ 1) (eqv_symm hτ (flag_eqv hτ hE hF hl 0 j))

lemma p_OA (i : Fin 3) (s : Fin 4 → ℂ) : Nul τ (E (.R 0) 0 * obs4 (E (.R i)) s) := by
  have h1 : Eqv τ (E (.R 0) 0 * obs4 (E (.R i)) s) (E (.R i) 0 * obs4 (E (.R i)) s) :=
    eqv_mul_right hτ (eqv_trans hτ (flag_eqv hτ hE hF hl 0 0)
      (eqv_symm hτ (flag_eqv hτ hE hF hl i 0))) _
  have h2 : Nul τ (E (.R i) 0 * obs4 (E (.R i)) s) := by
    unfold obs4; rw [Finset.mul_sum]
    refine nul_sum hτ _ _ fun l _ => ?_
    rw [mul_smul_comm]
    exact nul_smul hτ (rowA_ortho hτ hE hF hl i 0 l.succ (Fin.succ_ne_zero l).symm) _
  have := eqv_trans hτ h1 ((eqv_zero_iff hτ _).mpr h2)
  exact (eqv_zero_iff hτ _).mp this

lemma OA_p (i : Fin 3) (s : Fin 4 → ℝ) :
    Nul τ (obs4 (E (.R i)) (fun l => (s l : ℂ)) * E (.R 0) 0) := by
  have := nul_star hτ (p_OA hτ hE hF hl i (fun l => (s l : ℂ)))
  rwa [star_mul, obs4_star _ (effect_selfAdjoint (hE _)), effect_selfAdjoint (hE _)] at this

lemma p_OB (j : Fin 3) (s : Fin 4 → ℂ) : Nul τ (E (.R 0) 0 * obs4 (F (.C j)) s) := by
  have h1 : Eqv τ (E (.R 0) 0 * obs4 (F (.C j)) s) (F (.C j) 0 * obs4 (F (.C j)) s) :=
    eqv_mul_right hτ (flag_eqv hτ hE hF hl 0 j) _
  have h2 : Nul τ (F (.C j) 0 * obs4 (F (.C j)) s) := by
    unfold obs4; rw [Finset.mul_sum]
    refine nul_sum hτ _ _ fun l _ => ?_
    rw [mul_smul_comm]
    exact nul_smul hτ (colB_ortho hτ hE hF hl j 0 l.succ (Fin.succ_ne_zero l).symm) _
  have := eqv_trans hτ h1 ((eqv_zero_iff hτ _).mpr h2)
  exact (eqv_zero_iff hτ _).mp this

end fms2

section ringlemmas
variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- the product of two `±1`-eigenprojections of anticommuting symmetries -/
lemma fgf (P B C : R) (hPP : P * P = P) (hPB : P * B = B) (hBP : B * P = B)
    (hPC : P * C = C) (hCP : C * P = C) (hCC : C * C = P) (hBC : B * C = -(C * B))
    (ε δ : ℂ) (hε : ε * ε = 1) :
    ((1/2:ℂ) • (P + ε • C)) * ((1/2:ℂ) • (P + δ • B)) * ((1/2:ℂ) • (P + ε • C)) =
      (1/2 : ℂ) • ((1/2:ℂ) • (P + ε • C)) := by
  have hCBC : C * B * C = -B := by
    rw [mul_assoc, hBC, mul_neg, ← mul_assoc, hCC, hPB]
  have e1 : (P + ε • C) * (P + δ • B) * (P + ε • C) =
      P * P * P + ε • (P * P * C) + δ • (P * B * P) + (δ * ε) • (P * B * C) +
      ε • (C * P * P) + (ε * ε) • (C * P * C) + (ε * δ) • (C * B * P) +
      (ε * δ * ε) • (C * B * C) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    module
  have hCBP : C * B * P = C * B := by rw [mul_assoc, hBP]
  have e2 : (P + ε • C) * (P + δ • B) * (P + ε • C) = (2:ℂ) • (P + ε • C) := by
    rw [e1]
    simp only [hPP, hPB, hBP, hPC, hCP, hCC, hCBC, hCBP, hBC]
    rw [show ε * δ * ε = δ * (ε * ε) by ring, hε]
    module
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [e2]
  module


lemma half_cancel {X : R} (h : X = -X) : X = 0 := by
  have h2 : (2:ℂ) • X = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
  have := congrArg (fun Y => (1/2:ℂ) • Y) h2
  simpa [smul_smul] using this

/-- Step 3 of the paper, ring part. -/
lemma step3_ring (p c0 c1 r0 r1 Ep0 Em0 Ep1 Em1 Fp0 Fm0 Fp1 Fm1 : R)
    (hpp : p * p = p)
    (hS0 : Ep0 + Em0 = p + c0) (hS1 : Ep1 + Em1 = p + c1)
    (hT0 : Fp0 + Fm0 = p + r0) (hT1 : Fp1 + Fm1 = p + r1)
    (hpc0 : p * c0 = 0) (hpc1 : p * c1 = 0) (hr0p : r0 * p = 0) (hr1p : r1 * p = 0)
    (hsE0 : (Ep0 - Em0) * (p + c0) = Ep0 - Em0)
    (hsF0 : (p + r0) * (Fp0 - Fm0) = Fp0 - Fm0)
    (l1 : Ep0 * Fm0 = 0) (l2 : Em0 * Fp0 = 0) (l3 : Ep0 * Fm1 = 0) (l4 : Em0 * Fp1 = 0)
    (l5 : Ep1 * Fm0 = 0) (l6 : Em1 * Fp0 = 0) (l7 : Ep1 * Fp1 = 0) (l8 : Em1 * Fm1 = 0)
    (hcc : c0 * c0 = c0) :
    p = p * (Ep0 - Em0) * c0 * c0 * r0 * (Fp0 - Fm0) * p := by
  -- (23) in the four sign cells
  have hTp : ∀ r : R, r * p = 0 → (p + r) * p = p := fun r hr => by rw [add_mul, hpp, hr, add_zero]
  have hpS : ∀ c : R, p * c = 0 → p * (p + c) = p := fun c hc => by rw [mul_add, hpp, hc, add_zero]
  have c23 : ∀ (Ep Em Fp Fm c r : R), Ep + Em = p + c → Fp + Fm = p + r → p * c = 0 → r * p = 0 →
      Ep * Fm = 0 → Em * Fp = 0 → p * (Ep - Em) * p = p * (Fp - Fm) * p := by
    intro Ep Em Fp Fm c r hS hT hc hr la lb
    have : (Ep - Em) * (Fp + Fm) = (Ep + Em) * (Fp - Fm) := by
      have e1 : (Ep - Em) * (Fp + Fm) = Ep * Fp + Ep * Fm - Em * Fp - Em * Fm := by noncomm_ring
      have e2 : (Ep + Em) * (Fp - Fm) = Ep * Fp - Ep * Fm + Em * Fp - Em * Fm := by noncomm_ring
      rw [e1, e2, la, lb]; abel
    rw [hS, hT] at this
    calc p * (Ep - Em) * p = p * (Ep - Em) * ((p + r) * p) := by rw [hTp r hr]
      _ = p * ((Ep - Em) * (p + r)) * p := by noncomm_ring
      _ = p * ((p + c) * (Fp - Fm)) * p := by rw [this]
      _ = (p * (p + c)) * (Fp - Fm) * p := by noncomm_ring
      _ = p * (Fp - Fm) * p := by rw [hpS c hc]
  have c23' : ∀ (Ep Em Fp Fm c r : R), Ep + Em = p + c → Fp + Fm = p + r → p * c = 0 →
      r * p = 0 → Ep * Fp = 0 → Em * Fm = 0 → p * (Ep - Em) * p = -(p * (Fp - Fm) * p) := by
    intro Ep Em Fp Fm c r hS hT hc hr la lb
    have : (Ep - Em) * (Fp + Fm) = -((Ep + Em) * (Fp - Fm)) := by
      have e1 : (Ep - Em) * (Fp + Fm) = Ep * Fp + Ep * Fm - Em * Fp - Em * Fm := by noncomm_ring
      have e2 : (Ep + Em) * (Fp - Fm) = Ep * Fp - Ep * Fm + Em * Fp - Em * Fm := by noncomm_ring
      rw [e1, e2, la, lb]; abel
    rw [hS, hT] at this
    calc p * (Ep - Em) * p = p * (Ep - Em) * ((p + r) * p) := by rw [hTp r hr]
      _ = p * ((Ep - Em) * (p + r)) * p := by noncomm_ring
      _ = p * (-((p + c) * (Fp - Fm))) * p := by rw [this]
      _ = -((p * (p + c)) * (Fp - Fm) * p) := by noncomm_ring
      _ = -(p * (Fp - Fm) * p) := by rw [hpS c hc]
  have e00 := c23 _ _ _ _ _ _ hS0 hT0 hpc0 hr0p l1 l2
  have e01 := c23 _ _ _ _ _ _ hS0 hT1 hpc0 hr1p l3 l4
  have e10 := c23 _ _ _ _ _ _ hS1 hT0 hpc1 hr0p l5 l6
  have e11 := c23' _ _ _ _ _ _ hS1 hT1 hpc1 hr1p l7 l8
  have hB1 : p * (Fp1 - Fm1) * p = 0 := by
    apply half_cancel
    exact e01.symm.trans (e00.trans (e10.symm.trans e11))
  have hA0 : p * (Ep0 - Em0) * p = 0 := by rw [e01, hB1]
  have hB0 : p * (Fp0 - Fm0) * p = 0 := by rw [← e00, hA0]
  -- (22) in the cell (0,0)
  have h22 : (Ep0 - Em0) * (Fp0 - Fm0) = (Ep0 + Em0) * (Fp0 + Fm0) := by
    have e1 : (Ep0 - Em0) * (Fp0 - Fm0) = Ep0 * Fp0 - Ep0 * Fm0 - Em0 * Fp0 + Em0 * Fm0 := by
      noncomm_ring
    have e2 : (Ep0 + Em0) * (Fp0 + Fm0) = Ep0 * Fp0 + Ep0 * Fm0 + Em0 * Fp0 + Em0 * Fm0 := by
      noncomm_ring
    rw [e1, e2, l1, l2]; abel
  have h25 : p * (Ep0 - Em0) * (Fp0 - Fm0) * p = p := by
    calc p * (Ep0 - Em0) * (Fp0 - Fm0) * p = p * ((Ep0 - Em0) * (Fp0 - Fm0)) * p := by
          noncomm_ring
      _ = (p * (p + c0)) * ((p + r0) * p) := by rw [h22, hS0, hT0]; noncomm_ring
      _ = p := by rw [hpS c0 hpc0, hTp r0 hr0p, hpp]
  have hpA : p * (Ep0 - Em0) = p * (Ep0 - Em0) * c0 := by
    calc p * (Ep0 - Em0) = p * ((Ep0 - Em0) * (p + c0)) := by rw [hsE0]
      _ = p * (Ep0 - Em0) * p + p * (Ep0 - Em0) * c0 := by noncomm_ring
      _ = p * (Ep0 - Em0) * c0 := by rw [hA0, zero_add]
  have hBp : (Fp0 - Fm0) * p = r0 * (Fp0 - Fm0) * p := by
    calc (Fp0 - Fm0) * p = ((p + r0) * (Fp0 - Fm0)) * p := by rw [hsF0]
      _ = p * (Fp0 - Fm0) * p + r0 * (Fp0 - Fm0) * p := by noncomm_ring
      _ = r0 * (Fp0 - Fm0) * p := by rw [hB0, zero_add]
  calc p = p * (Ep0 - Em0) * (Fp0 - Fm0) * p := h25.symm
    _ = (p * (Ep0 - Em0)) * ((Fp0 - Fm0) * p) := by noncomm_ring
    _ = (p * (Ep0 - Em0) * c0) * (r0 * (Fp0 - Fm0) * p) := by rw [← hpA, ← hBp]
    _ = p * (Ep0 - Em0) * (c0 * c0) * r0 * (Fp0 - Fm0) * p := by rw [hcc]; noncomm_ring
    _ = p * (Ep0 - Em0) * c0 * c0 * r0 * (Fp0 - Fm0) * p := by noncomm_ring


lemma claimA (E Ee F Fo c r : R) (hEc : E * c = E) (hS : E + Ee = c) (hT : F + Fo = r)
    (hcrc : c * r * c = (1/2:ℂ) • c) (h1 : E * Fo = 0) (h2 : Ee * F = 0) :
    E = (2:ℂ) • (c * F * c) := by
  have hc : c = (2:ℂ) • (c * r * c) := by rw [hcrc, smul_smul]; norm_num
  have e1 : E = (2:ℂ) • (E * F * c) := by
    calc E = E * c := hEc.symm
      _ = (2:ℂ) • (E * c * r * c) := by
          conv_lhs => rw [hc]
          rw [mul_smul_comm]; try noncomm_ring
      _ = (2:ℂ) • (E * (F + Fo) * c) := by rw [hEc, hT]; try noncomm_ring
      _ = (2:ℂ) • (E * F * c) := by rw [mul_add, h1, add_zero]
  have e2 : c * F * c = E * F * c := by
    rw [← hS, add_mul, add_mul, h2, zero_mul, add_zero]
  rw [e2]; exact e1

lemma claimB (r c Z : R) (hZ : r * Z * r = Z) (hrcr : r * c * r = (1/2:ℂ) • r) :
    r * c * Z * c * r = (1/4:ℂ) • Z := by
  calc r * c * Z * c * r = r * c * (r * Z * r) * c * r := by rw [hZ]
    _ = (r * c * r) * Z * (r * c * r) := by noncomm_ring
    _ = (1/4:ℂ) • (r * Z * r) := by
        rw [hrcr, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num
    _ = (1/4:ℂ) • Z := by rw [hZ]

lemma step4_ring (c0 c1 r0 r1 Ep0 Em0 Ep1 Em1 Fp0 Fm0 Fp1 Fm1 : R)
    (hS0 : Ep0 + Em0 = c0) (hS1 : Ep1 + Em1 = c1) (hS1' : Em1 + Ep1 = c1)
    (hT0 : Fp0 + Fm0 = r0) (hT1 : Fp1 + Fm1 = r1) (hT1' : Fm1 + Fp1 = r1)
    (sEp0 : Ep0 * c0 = Ep0) (sEp1 : Ep1 * c1 = Ep1) (sEm1 : Em1 * c1 = Em1)
    (sFp0 : r0 * Fp0 = Fp0) (sFp0' : Fp0 * r0 = Fp0)
    (sFp1 : r1 * Fp1 = Fp1) (sFp1' : Fp1 * r1 = Fp1)
    (sFm1 : r1 * Fm1 = Fm1) (sFm1' : Fm1 * r1 = Fm1)
    (crc00 : c0 * r0 * c0 = (1/2:ℂ) • c0) (crc01 : c0 * r1 * c0 = (1/2:ℂ) • c0)
    (crc10 : c1 * r0 * c1 = (1/2:ℂ) • c1) (crc11 : c1 * r1 * c1 = (1/2:ℂ) • c1)
    (rcr00 : r0 * c0 * r0 = (1/2:ℂ) • r0)
    (rcr10 : r1 * c0 * r1 = (1/2:ℂ) • r1) (rcr11 : r1 * c1 * r1 = (1/2:ℂ) • r1)
    (l1 : Ep0 * Fm0 = 0) (l2 : Em0 * Fp0 = 0) (l3 : Ep0 * Fm1 = 0) (l4 : Em0 * Fp1 = 0)
    (l5 : Ep1 * Fm0 = 0) (l6 : Em1 * Fp0 = 0) (l7 : Ep1 * Fp1 = 0) (l8 : Em1 * Fm1 = 0)
    (hr10 : r1 * r0 = 0) (hr01 : r0 * r1 = 0) (hcr : c0 + c1 = r0 + r1) :
    c0 = 0 ∧ c1 = 0 ∧ r0 = 0 ∧ r1 = 0 := by
  have a00 := claimA Ep0 Em0 Fp0 Fm0 c0 r0 sEp0 hS0 hT0 crc00 l1 l2
  have a01 := claimA Ep0 Em0 Fp1 Fm1 c0 r1 sEp0 hS0 hT1 crc01 l3 l4
  have a10 := claimA Ep1 Em1 Fp0 Fm0 c1 r0 sEp1 hS1 hT0 crc10 l5 l6
  have a11 := claimA Ep1 Em1 Fm1 Fp1 c1 r1 sEp1 hS1 hT1' crc11 l7 l8
  have a11' := claimA Em1 Ep1 Fp1 Fm1 c1 r1 sEm1 hS1' hT1 crc11 l8 l7
  have hZp1 : r1 * Fp1 * r1 = Fp1 := by rw [sFp1, sFp1']
  have hZm1 : r1 * Fm1 * r1 = Fm1 := by rw [sFm1, sFm1']
  have hZp0 : r0 * Fp0 * r0 = Fp0 := by rw [sFp0, sFp0']
  have k1 : c0 * Fp1 * c0 = c0 * Fp0 * c0 := by
    have := a01.symm.trans a00
    have h2 := congrArg (fun Y => (1/2:ℂ) • Y) this
    simpa [smul_smul] using h2
  have k2 : c1 * Fm1 * c1 = c1 * Fp0 * c1 := by
    have := a11.symm.trans a10
    have h2 := congrArg (fun Y => (1/2:ℂ) • Y) this
    simpa [smul_smul] using h2
  have t1 : (1/4:ℂ) • Fp1 = (r1 * c0 * r0) * Fp0 * (r0 * c0 * r1) := by
    rw [← claimB r1 c0 Fp1 hZp1 rcr10]
    calc r1 * c0 * Fp1 * c0 * r1 = r1 * (c0 * Fp1 * c0) * r1 := by noncomm_ring
      _ = r1 * (c0 * (r0 * Fp0 * r0) * c0) * r1 := by rw [k1, hZp0]
      _ = (r1 * c0 * r0) * Fp0 * (r0 * c0 * r1) := by noncomm_ring
  have t2 : (1/4:ℂ) • Fm1 = (r1 * c1 * r0) * Fp0 * (r0 * c1 * r1) := by
    rw [← claimB r1 c1 Fm1 hZm1 rcr11]
    calc r1 * c1 * Fm1 * c1 * r1 = r1 * (c1 * Fm1 * c1) * r1 := by noncomm_ring
      _ = r1 * (c1 * (r0 * Fp0 * r0) * c1) * r1 := by rw [k2, hZp0]
      _ = (r1 * c1 * r0) * Fp0 * (r0 * c1 * r1) := by noncomm_ring
  have u1 : r1 * c1 * r0 = -(r1 * c0 * r0) := by
    have : r1 * (c0 + c1) * r0 = 0 := by
      rw [hcr, mul_add, add_mul, hr10, zero_mul, zero_add, mul_assoc, hr10, mul_zero]
    rw [eq_neg_iff_add_eq_zero, ← this]; noncomm_ring
  have u2 : r0 * c1 * r1 = -(r0 * c0 * r1) := by
    have : r0 * (c0 + c1) * r1 = 0 := by
      rw [hcr, mul_add, add_mul, hr01, zero_mul, add_zero, mul_assoc, hr01, mul_zero]
    rw [eq_neg_iff_add_eq_zero, ← this]; noncomm_ring
  have hFF : Fm1 = Fp1 := by
    have : (1/4:ℂ) • Fm1 = (1/4:ℂ) • Fp1 := by rw [t2, t1, u1, u2]; noncomm_ring
    have h2 := congrArg (fun Y => (4:ℂ) • Y) this
    simpa [smul_smul] using h2
  have hEE : Ep1 = Em1 := by rw [a11, a11', hFF]
  have hE1 : Ep1 = (1/2:ℂ) • c1 := by
    rw [← hS1, ← hEE, ← two_smul ℂ, smul_smul]; norm_num
  have hF1 : Fp1 = (1/2:ℂ) • r1 := by
    rw [← hT1, hFF, ← two_smul ℂ, smul_smul]; norm_num
  have hc1r1 : c1 * r1 = 0 := by
    have := l7
    rw [hE1, hF1, smul_mul_assoc, mul_smul_comm, smul_smul] at this
    have h2 := congrArg (fun Y => (4:ℂ) • Y) this
    simpa [smul_smul] using h2
  have hc1 : c1 = 0 := by
    have := crc11
    rw [hc1r1, zero_mul] at this
    have h2 := congrArg (fun Y => (2:ℂ) • Y) this
    simpa [smul_smul] using h2.symm
  have hr1 : r1 = 0 := by
    have := rcr11
    rw [hc1, mul_zero, zero_mul] at this
    have h2 := congrArg (fun Y => (2:ℂ) • Y) this
    simpa [smul_smul] using h2.symm
  have hc0 : c0 = 0 := by
    have := crc01
    rw [hr1, mul_zero, zero_mul] at this
    have h2 := congrArg (fun Y => (2:ℂ) • Y) this
    simpa [smul_smul] using h2.symm
  have hr0 : r0 = 0 := by
    have := rcr00
    rw [hc0, mul_zero, zero_mul] at this
    have h2 := congrArg (fun Y => (2:ℂ) • Y) this
    simpa [smul_smul] using h2.symm
  exact ⟨hc0, hc1, hr0, hr1⟩


lemma ms_anticomm (P a b c d : R)
    (hPa : P * a = a) (hPb : P * b = b) (hPc : P * c = c) (hPd : P * d = d)
    (haP : a * P = a) (hbP : b * P = b) (hcP : c * P = c) (hdP : d * P = d)
    (hbb : b * b = P) (hcc : c * c = P) (hdd : d * d = P) (haa : a * a = P)
    (hab : a * b = b * a) (hcd : c * d = d * c)
    (h2 : a * c * (b * d) = -(a * b * (c * d))) (h3 : a * c * (b * d) = b * d * (a * c)) :
    b * c = -(c * b) ∧ a * d = -(d * a) := by
  have k1 : c * b * d = -(b * c * d) := by
    calc c * b * d = (a * a) * (c * b * d) := by rw [haa, ← mul_assoc, ← mul_assoc, hPc]
      _ = a * (a * c * (b * d)) := by noncomm_ring
      _ = a * -(a * b * (c * d)) := by rw [h2]
      _ = -((a * a) * (b * c * d)) := by noncomm_ring
      _ = -(b * c * d) := by rw [haa, ← mul_assoc, ← mul_assoc, hPb]
  have k1' : b * c * d = -(c * b * d) := by rw [k1, neg_neg]
  have hbc : b * c = -(c * b) := by
    calc b * c = b * c * (d * d) := by rw [hdd, mul_assoc, hcP]
      _ = (b * c * d) * d := by noncomm_ring
      _ = -(c * b * d) * d := by rw [k1']
      _ = -(c * b * (d * d)) := by noncomm_ring
      _ = -(c * b) := by rw [hdd, mul_assoc, hbP]
  have k2 : b * d * (a * c) = -(b * a * (d * c)) := by
    rw [← h3, h2, hab, hcd]
  have k3 : d * a * c = -(a * d * c) := by
    calc d * a * c = (b * b) * (d * a * c) := by rw [hbb, ← mul_assoc, ← mul_assoc, hPd]
      _ = b * (b * d * (a * c)) := by noncomm_ring
      _ = b * -(b * a * (d * c)) := by rw [k2]
      _ = -((b * b) * (a * d * c)) := by noncomm_ring
      _ = -(a * d * c) := by rw [hbb, ← mul_assoc, ← mul_assoc, hPa]
  have had : d * a = -(a * d) := by
    calc d * a = d * a * (c * c) := by rw [hcc, mul_assoc, haP]
      _ = (d * a * c) * c := by noncomm_ring
      _ = -(a * d * c) * c := by rw [k3]
      _ = -(a * d * (c * c)) := by noncomm_ring
      _ = -(a * d) := by rw [hcc, mul_assoc, hdP]
  exact ⟨hbc, by rw [had, neg_neg]⟩

lemma proj_comm (P x y : R) (hPP : P * P = P) (hPx : P * x = x) (hxP : x * P = x)
    (hPy : P * y = y) (hyP : y * P = y) (hxy : x * y = y * x) (α β : ℂ) :
    ((1/2:ℂ) • (P + α • x)) * ((1/2:ℂ) • (P + β • y)) =
      ((1/2:ℂ) • (P + β • y)) * ((1/2:ℂ) • (P + α • x)) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hPP, hPx, hxP,
    hPy, hyP, hxy]
  module

lemma proj_idem (P x : R) (hPP : P * P = P) (hPx : P * x = x) (hxP : x * P = x)
    (hxx : x * x = P) (α : ℂ) (hα : α * α = 1) :
    ((1/2:ℂ) • (P + α • x)) * ((1/2:ℂ) • (P + α • x)) = (1/2:ℂ) • (P + α • x) := by
  have hy : (α • x) * (α • x) = P := by rw [smul_mul_smul_comm, hα, hxx, one_smul]
  have hPy : P * (α • x) = α • x := by rw [mul_smul_comm, hPx]
  have hyP : (α • x) * P = α • x := by rw [smul_mul_assoc, hxP]
  generalize α • x = y at hy hPy hyP ⊢
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hPP, hPy, hyP, hy]
  module

lemma crc_lemma (e f g : R) (hef : e * f = f * e) (heg : e * g = g * e) (hee : e * e = e)
    (hfgf : f * g * f = (1/2:ℂ) • f) :
    (e * f) * (e * g) * (e * f) = (1/2:ℂ) • (e * f) := by
  calc (e * f) * (e * g) * (e * f) = e * (f * e) * g * (e * f) := by noncomm_ring
    _ = e * (e * f) * g * (e * f) := by rw [← hef]
    _ = (e * e) * f * (g * e) * f := by noncomm_ring
    _ = e * f * (e * g) * f := by rw [hee, ← heg]
    _ = e * (f * e) * g * f := by noncomm_ring
    _ = e * (e * f) * g * f := by rw [← hef]
    _ = (e * e) * (f * g * f) := by noncomm_ring
    _ = (1/2:ℂ) • (e * f) := by rw [hee, hfgf, mul_smul_comm]

end ringlemmas

def cI (x : Fin 2) : Fin 5 := ⟨x.val + 1, by omega⟩

lemma cI_ne_zero (x : Fin 2) : (0 : Fin 5) ≠ cI x := by fin_cases x <;> decide

section fms3
variable {τ : 𝔄 →ₗ[ℂ] ℂ} (hτ : IsTracialState τ)
  {E : QA → Fin 5 → 𝔄} {F : QB → Fin 5 → 𝔄}
  (hE : ∀ q, IsPOVMIn (E q)) (hF : ∀ r, IsPOVMIn (F r))
  (hl : ∀ q r a b, gFMS.V q r a b = false → Nul τ (E q a * F r b))
include hτ hE hF hl

lemma bridgeA (x : Fin 2) :
    Eqv τ (E (.T x) 0 + E (.T x) 1) (E (.R 0) 0 + F (.C 0) (cI x)) := by
  have h := cell hτ hE hF hl (.T x) (.C 0) {0, 1} {0, cI x} (by revert x; decide)
  rw [Finset.sum_pair (by decide), Finset.sum_pair (cI_ne_zero x)] at h
  exact eqv_trans hτ h (eqv_add hτ (eqv_symm hτ (flag_eqv hτ hE hF hl 0 0)) (eqv_refl hτ _))

lemma bridgeB (y : Fin 2) :
    Eqv τ (F (.U y) 0 + F (.U y) 1) (E (.R 0) 0 + E (.R 0) (cI y)) := by
  have h := cell hτ hE hF hl (.R 0) (.U y) {0, cI y} {0, 1} (by revert y; decide)
  rw [Finset.sum_pair (cI_ne_zero y), Finset.sum_pair (by decide)] at h
  exact eqv_symm hτ h

lemma suppA (x : Fin 2) (a : Fin 5) (ha : a.val < 2) :
    Eqv τ (E (.T x) a) (E (.T x) a * (E (.R 0) 0 + F (.C 0) (cI x))) := by
  have h := L9a hτ (hF (.C 0)).2 (E (.T x) a) {0, cI x} (fun b hb => hl _ _ _ _ (by
    revert x a b; decide))
  rw [Finset.sum_pair (cI_ne_zero x)] at h
  exact eqv_trans hτ h (eqv_mul_left hτ (eqv_add hτ (eqv_symm hτ (flag_eqv hτ hE hF hl 0 0))
    (eqv_refl hτ _)) _)

lemma suppA' (x : Fin 2) (a : Fin 5) (ha : a.val < 2) :
    Eqv τ (E (.T x) a) ((E (.R 0) 0 + F (.C 0) (cI x)) * E (.T x) a) := by
  have := eqv_star hτ (suppA hτ hE hF hl x a ha)
  rwa [star_mul, star_add, effect_selfAdjoint (hE _), effect_selfAdjoint (hE _),
    effect_selfAdjoint (hF _)] at this

lemma suppB (y : Fin 2) (b : Fin 5) (hb : b.val < 2) :
    Eqv τ (F (.U y) b) ((E (.R 0) 0 + E (.R 0) (cI y)) * F (.U y) b) := by
  have h := L9b hτ (hE (.R 0)).2 (F (.U y) b) {0, cI y} (fun a ha => hl _ _ _ _ (by
    revert y a b; decide))
  rwa [Finset.sum_pair (cI_ne_zero y)] at h

lemma suppB' (y : Fin 2) (b : Fin 5) (hb : b.val < 2) :
    Eqv τ (F (.U y) b) (F (.U y) b * (E (.R 0) 0 + E (.R 0) (cI y))) := by
  have := eqv_star hτ (suppB hτ hE hF hl y b hb)
  rwa [star_mul, star_add, effect_selfAdjoint (hE _), effect_selfAdjoint (hE _),
    effect_selfAdjoint (hF _)] at this

end fms3

/-- the null congruence of a tracial state -/
def nulCon {τ : 𝔄 →ₗ[ℂ] ℂ} (hτ : IsTracialState τ) : RingCon 𝔄 where
  r := Eqv τ
  iseqv := ⟨eqv_refl hτ, eqv_symm hτ, eqv_trans hτ⟩
  mul' := fun h1 h2 => eqv_mul hτ h1 h2
  add' := fun h1 h2 => eqv_add hτ h1 h2

noncomputable def ve : Fin 4 → ℂ := (1/2:ℂ) • (u4 + sv0)
noncomputable def vf (ε : ℂ) : Fin 4 → ℂ := (1/2:ℂ) • (u4 + ε • sv1)
lemma ve_vf1 : ve * vf 1 = ![1, 0, 0, 0] := by
  ext i; fin_cases i <;> simp [ve, vf, u4, sv0, sv1] <;> norm_num
lemma ve_vfm1 : ve * vf (-1) = ![0, 1, 0, 0] := by
  ext i; fin_cases i <;> simp [ve, vf, u4, sv0, sv1] <;> norm_num
lemma obs4_e1 (A : Fin 5 → 𝔄) : obs4 A ![1, 0, 0, 0] = A 1 := by simp [obs4_eq]
lemma obs4_e2 (A : Fin 5 → 𝔄) : obs4 A ![0, 1, 0, 0] = A 2 := by simp [obs4_eq]

def qa (C : RingCon 𝔄) (E : QA → Fin 5 → 𝔄) (i : Fin 3) (s : Fin 4 → ℂ) : C.Quotient :=
  ((obs4 (E (.R i)) s : 𝔄) : C.Quotient)
def qb (C : RingCon 𝔄) (F : QB → Fin 5 → 𝔄) (j : Fin 3) (s : Fin 4 → ℂ) : C.Quotient :=
  ((obs4 (F (.C j)) s : 𝔄) : C.Quotient)
def qP (C : RingCon 𝔄) (E : QA → Fin 5 → 𝔄) : C.Quotient := ((1 - E (.R 0) 0 : 𝔄) : C.Quotient)

lemma qa_smul (C : RingCon 𝔄) (E : QA → Fin 5 → 𝔄) (i : Fin 3) (k : ℂ) (s : Fin 4 → ℂ) :
    qa C E i (k • s) = k • qa C E i s := by
  unfold qa; rw [obs4_smul, RingCon.coe_smul]
lemma qa_add (C : RingCon 𝔄) (E : QA → Fin 5 → 𝔄) (i : Fin 3) (s t : Fin 4 → ℂ) :
    qa C E i (s + t) = qa C E i s + qa C E i t := by
  unfold qa; rw [obs4_add, RingCon.coe_add]
lemma qb_smul (C : RingCon 𝔄) (F : QB → Fin 5 → 𝔄) (j : Fin 3) (k : ℂ) (s : Fin 4 → ℂ) :
    qb C F j (k • s) = k • qb C F j s := by
  unfold qb; rw [obs4_smul, RingCon.coe_smul]
lemma qb_add (C : RingCon 𝔄) (F : QB → Fin 5 → 𝔄) (j : Fin 3) (s t : Fin 4 → ℂ) :
    qb C F j (s + t) = qb C F j s + qb C F j t := by
  unfold qb; rw [obs4_add, RingCon.coe_add]

section final
variable {τ : 𝔄 →ₗ[ℂ] ℂ} (hτ : IsTracialState τ)
  {E : QA → Fin 5 → 𝔄} {F : QB → Fin 5 → 𝔄}
  (hE : ∀ q, IsPOVMIn (E q)) (hF : ∀ r, IsPOVMIn (F r))
  (hl : ∀ q r a b, gFMS.V q r a b = false → Nul τ (E q a * F r b))
include hτ hE hF hl

lemma OA_p' (i : Fin 3) (s : Fin 4 → ℂ) : Nul τ (obs4 (E (.R i)) s * E (.R 0) 0) := by
  have h1 : Eqv τ (obs4 (E (.R i)) s * E (.R 0) 0) (obs4 (E (.R i)) s * E (.R i) 0) :=
    eqv_mul_left hτ (eqv_trans hτ (flag_eqv hτ hE hF hl 0 0)
      (eqv_symm hτ (flag_eqv hτ hE hF hl i 0))) _
  have h2 : Nul τ (obs4 (E (.R i)) s * E (.R i) 0) := by
    unfold obs4; rw [Finset.sum_mul]
    refine nul_sum hτ _ _ fun l _ => ?_
    rw [smul_mul_assoc]
    exact nul_smul hτ (rowA_ortho hτ hE hF hl i l.succ 0 (Fin.succ_ne_zero l)) _
  exact (eqv_zero_iff hτ _).mp (eqv_trans hτ h1 ((eqv_zero_iff hτ _).mpr h2))

lemma OB_p' (j : Fin 3) (s : Fin 4 → ℂ) : Nul τ (obs4 (F (.C j)) s * E (.R 0) 0) := by
  have h1 : Eqv τ (obs4 (F (.C j)) s * E (.R 0) 0) (obs4 (F (.C j)) s * F (.C j) 0) :=
    eqv_mul_left hτ (flag_eqv hτ hE hF hl 0 j) _
  have h2 : Nul τ (obs4 (F (.C j)) s * F (.C j) 0) := by
    unfold obs4; rw [Finset.sum_mul]
    refine nul_sum hτ _ _ fun l _ => ?_
    rw [smul_mul_assoc]
    exact nul_smul hτ (colB_ortho hτ hE hF hl j l.succ 0 (Fin.succ_ne_zero l)) _
  exact (eqv_zero_iff hτ _).mp (eqv_trans hτ h1 ((eqv_zero_iff hτ _).mpr h2))

theorem fms_contra : False := by
  classical
  have hq : ∀ {x y : 𝔄}, Eqv τ x y → (x : (nulCon hτ).Quotient) = y :=
    fun h => (RingCon.eq _).mpr h
  have hq' : ∀ {x y : 𝔄}, (x : (nulCon hτ).Quotient) = y → Eqv τ x y :=
    fun h => (RingCon.eq _).mp h
  have hz : ∀ {x : 𝔄}, Nul τ x → (x : (nulCon hτ).Quotient) = 0 := fun h => by
    rw [← RingCon.coe_zero]; exact hq ((eqv_zero_iff hτ _).mpr h)
  have cm : ∀ x y : 𝔄, ((x * y : 𝔄) : (nulCon hτ).Quotient) = x * y :=
    fun x y => RingCon.coe_mul _ _ _
  have qA : ∀ i s t, qa (nulCon hτ) E i s * qa (nulCon hτ) E i t = qa (nulCon hτ) E i (s * t) :=
    fun i s t => by unfold qa; rw [← cm]; exact hq (OA_mul hτ hE hF hl i s t)
  have qB : ∀ j s t, qb (nulCon hτ) F j s * qb (nulCon hτ) F j t = qb (nulCon hτ) F j (s * t) :=
    fun j s t => by unfold qb; rw [← cm]; exact hq (OB_mul hτ hE hF hl j s t)
  have uA : ∀ i, qa (nulCon hτ) E i u4 = qP (nulCon hτ) E := fun i => hq (OA_u4 hτ hE hF hl i)
  have uB : ∀ j, qb (nulCon hτ) F j u4 = qP (nulCon hτ) E := fun j => hq (OB_u4 hτ hE hF hl j)
  have PA : ∀ i s, qP (nulCon hτ) E * qa (nulCon hτ) E i s = qa (nulCon hτ) E i s :=
    fun i s => by
      unfold qP qa
      rw [← cm, sub_mul, one_mul, RingCon.coe_sub, hz (p_OA hτ hE hF hl i s), sub_zero]
  have AP : ∀ i s, qa (nulCon hτ) E i s * qP (nulCon hτ) E = qa (nulCon hτ) E i s :=
    fun i s => by
      unfold qP qa
      rw [← cm, mul_sub, mul_one, RingCon.coe_sub, hz (OA_p' hτ hE hF hl i s), sub_zero]
  have PB : ∀ j s, qP (nulCon hτ) E * qb (nulCon hτ) F j s = qb (nulCon hτ) F j s :=
    fun j s => by
      unfold qP qb
      rw [← cm, sub_mul, one_mul, RingCon.coe_sub, hz (p_OB hτ hE hF hl j s), sub_zero]
  have BP : ∀ j s, qb (nulCon hτ) F j s * qP (nulCon hτ) E = qb (nulCon hτ) F j s :=
    fun j s => by
      unfold qP qb
      rw [← cm, mul_sub, mul_one, RingCon.coe_sub, hz (OB_p' hτ hE hF hl j s), sub_zero]
  have hPP : qP (nulCon hτ) E * qP (nulCon hτ) E = qP (nulCon hτ) E := by
    have := PA 0 u4; rwa [uA 0] at this
  -- cells
  have ha' : qa (nulCon hτ) E 0 sv0 = qb (nulCon hτ) F 0 sv0 := hq (cell00 hτ hE hF hl)
  have hb' : qa (nulCon hτ) E 0 sv1 = qb (nulCon hτ) F 1 sv0 := hq (cell01 hτ hE hF hl)
  have hc' : qa (nulCon hτ) E 1 sv0 = qb (nulCon hτ) F 0 sv1 := hq (cell10 hτ hE hF hl)
  have hd' : qa (nulCon hτ) E 1 sv1 = qb (nulCon hτ) F 1 sv1 := hq (cell11 hτ hE hF hl)
  have hac2 : qa (nulCon hτ) E 0 sv0 * qa (nulCon hτ) E 1 sv0 = qa (nulCon hτ) E 2 sv0 := by
    rw [ha', hc', qB, sv01]; exact (hq (cell20 hτ hE hF hl)).symm
  have hbd2 : qa (nulCon hτ) E 0 sv1 * qa (nulCon hτ) E 1 sv1 = qa (nulCon hτ) E 2 sv1 := by
    rw [hb', hd', qB, sv01]; exact (hq (cell21 hτ hE hF hl)).symm
  have h3 : qa (nulCon hτ) E 0 sv0 * qa (nulCon hτ) E 1 sv0 *
      (qa (nulCon hτ) E 0 sv1 * qa (nulCon hτ) E 1 sv1) =
      qa (nulCon hτ) E 0 sv1 * qa (nulCon hτ) E 1 sv1 *
      (qa (nulCon hτ) E 0 sv0 * qa (nulCon hτ) E 1 sv0) := by
    rw [hac2, hbd2, qA, qA, mul_comm sv0]
  have h2 : qa (nulCon hτ) E 0 sv0 * qa (nulCon hτ) E 1 sv0 *
      (qa (nulCon hτ) E 0 sv1 * qa (nulCon hτ) E 1 sv1) =
      -(qa (nulCon hτ) E 0 sv0 * qa (nulCon hτ) E 0 sv1 *
      (qa (nulCon hτ) E 1 sv0 * qa (nulCon hτ) E 1 sv1)) := by
    have e1 : qa (nulCon hτ) E 0 sv0 * qa (nulCon hτ) E 1 sv0 *
        (qa (nulCon hτ) E 0 sv1 * qa (nulCon hτ) E 1 sv1) = qb (nulCon hτ) F 2 (-sv2) := by
      rw [hac2, hbd2, qA, sv01]; exact hq (cell22 hτ hE hF hl)
    have e2 : qa (nulCon hτ) E 0 sv0 * qa (nulCon hτ) E 0 sv1 = qb (nulCon hτ) F 2 (-sv0) := by
      rw [qA, sv01]; exact hq (cell02 hτ hE hF hl)
    have e3 : qa (nulCon hτ) E 1 sv0 * qa (nulCon hτ) E 1 sv1 = qb (nulCon hτ) F 2 (-sv1) := by
      rw [qA, sv01]; exact hq (cell12 hτ hE hF hl)
    rw [e1, e2, e3, qB, svn01]
    unfold qb
    rw [← RingCon.coe_neg, obs4_neg]
  obtain ⟨hbc, had⟩ := ms_anticomm (qP (nulCon hτ) E) (qa (nulCon hτ) E 0 sv0)
    (qa (nulCon hτ) E 0 sv1) (qa (nulCon hτ) E 1 sv0) (qa (nulCon hτ) E 1 sv1)
    (PA 0 sv0) (PA 0 sv1) (PA 1 sv0) (PA 1 sv1) (AP 0 sv0) (AP 0 sv1) (AP 1 sv0) (AP 1 sv1)
    (by rw [qA, sv11, uA]) (by rw [qA, sv00, uA]) (by rw [qA, sv11, uA]) (by rw [qA, sv00, uA])
    (by rw [qA, qA, mul_comm sv0]) (by rw [qA, qA, mul_comm sv0]) h2 h3
  have hcb : qa (nulCon hτ) E 1 sv0 * qa (nulCon hτ) E 0 sv1 =
      -(qa (nulCon hτ) E 0 sv1 * qa (nulCon hτ) E 1 sv0) := by rw [hbc, neg_neg]
  -- the projections
  have hPP' := hPP
  have hfgf : ∀ ε δ : ℂ, ε * ε = 1 →
      ((1/2:ℂ) • (qP (nulCon hτ) E + ε • qa (nulCon hτ) E 1 sv0)) *
      ((1/2:ℂ) • (qP (nulCon hτ) E + δ • qa (nulCon hτ) E 0 sv1)) *
      ((1/2:ℂ) • (qP (nulCon hτ) E + ε • qa (nulCon hτ) E 1 sv0)) =
      (1/2:ℂ) • ((1/2:ℂ) • (qP (nulCon hτ) E + ε • qa (nulCon hτ) E 1 sv0)) :=
    fun ε δ hε => fgf _ _ _ hPP (PA 0 sv1) (AP 0 sv1) (PA 1 sv0) (AP 1 sv0)
      (by rw [qA, sv00, uA]) hbc ε δ hε
  have hgfg : ∀ ε δ : ℂ, δ * δ = 1 →
      ((1/2:ℂ) • (qP (nulCon hτ) E + δ • qa (nulCon hτ) E 0 sv1)) *
      ((1/2:ℂ) • (qP (nulCon hτ) E + ε • qa (nulCon hτ) E 1 sv0)) *
      ((1/2:ℂ) • (qP (nulCon hτ) E + δ • qa (nulCon hτ) E 0 sv1)) =
      (1/2:ℂ) • ((1/2:ℂ) • (qP (nulCon hτ) E + δ • qa (nulCon hτ) E 0 sv1)) :=
    fun ε δ hδ => fgf _ _ _ hPP (PA 1 sv0) (AP 1 sv0) (PA 0 sv1) (AP 0 sv1)
      (by rw [qA, sv11, uA]) hcb δ ε hδ
  have hee : ((1/2:ℂ) • (qP (nulCon hτ) E + qa (nulCon hτ) E 0 sv0)) *
      ((1/2:ℂ) • (qP (nulCon hτ) E + qa (nulCon hτ) E 0 sv0)) =
      (1/2:ℂ) • (qP (nulCon hτ) E + qa (nulCon hτ) E 0 sv0) := by
    have := proj_idem _ _ hPP (PA 0 sv0) (AP 0 sv0) (by rw [qA, sv00, uA]) 1 (by norm_num)
    simpa using this
  have hef : ∀ ε : ℂ, ((1/2:ℂ) • (qP (nulCon hτ) E + qa (nulCon hτ) E 0 sv0)) *
      ((1/2:ℂ) • (qP (nulCon hτ) E + ε • qa (nulCon hτ) E 1 sv0)) =
      ((1/2:ℂ) • (qP (nulCon hτ) E + ε • qa (nulCon hτ) E 1 sv0)) *
      ((1/2:ℂ) • (qP (nulCon hτ) E + qa (nulCon hτ) E 0 sv0)) := fun ε => by
    have := proj_comm _ _ _ hPP (PA 0 sv0) (AP 0 sv0) (PA 1 sv0) (AP 1 sv0)
      (by rw [ha', hc', qB, qB, mul_comm sv0]) 1 ε
    simpa using this
  have heg : ∀ δ : ℂ, ((1/2:ℂ) • (qP (nulCon hτ) E + qa (nulCon hτ) E 0 sv0)) *
      ((1/2:ℂ) • (qP (nulCon hτ) E + δ • qa (nulCon hτ) E 0 sv1)) =
      ((1/2:ℂ) • (qP (nulCon hτ) E + δ • qa (nulCon hτ) E 0 sv1)) *
      ((1/2:ℂ) • (qP (nulCon hτ) E + qa (nulCon hτ) E 0 sv0)) := fun δ => by
    have := proj_comm _ _ _ hPP (PA 0 sv0) (AP 0 sv0) (PA 0 sv1) (AP 0 sv1)
      (by rw [qA, qA, mul_comm sv0]) 1 δ
    simpa using this
  -- the distinguished outcomes as products of spectral projections
  have hcx : ∀ (x : Fin 2) (ε : ℂ), ε = (if x = 0 then 1 else -1) →
      ((F (.C 0) (cI x) : 𝔄) : (nulCon hτ).Quotient) =
      ((1/2:ℂ) • (qP (nulCon hτ) E + qa (nulCon hτ) E 0 sv0)) *
      ((1/2:ℂ) • (qP (nulCon hτ) E + ε • qa (nulCon hτ) E 1 sv0)) := by
    intro x ε hε
    have h1 : qb (nulCon hτ) F 0 ve = (1/2:ℂ) • (qP (nulCon hτ) E + qa (nulCon hτ) E 0 sv0) := by
      rw [ve, qb_smul, qb_add, uB, ← ha']
    have h2 : qb (nulCon hτ) F 0 (vf ε) =
        (1/2:ℂ) • (qP (nulCon hτ) E + ε • qa (nulCon hτ) E 1 sv0) := by
      rw [vf, qb_smul, qb_add, qb_smul, uB, ← hc']
    rw [← h1, ← h2, qB]
    fin_cases x
    · simp only [Fin.zero_eta, Fin.isValue, if_true] at hε; subst hε
      rw [ve_vf1]; unfold qb; rw [obs4_e1]; rfl
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, if_false] at hε; subst hε
      rw [ve_vfm1]; unfold qb; rw [obs4_e2]; rfl
  have hry : ∀ (y : Fin 2) (δ : ℂ), δ = (if y = 0 then 1 else -1) →
      ((E (.R 0) (cI y) : 𝔄) : (nulCon hτ).Quotient) =
      ((1/2:ℂ) • (qP (nulCon hτ) E + qa (nulCon hτ) E 0 sv0)) *
      ((1/2:ℂ) • (qP (nulCon hτ) E + δ • qa (nulCon hτ) E 0 sv1)) := by
    intro y δ hδ
    have h1 : qa (nulCon hτ) E 0 ve = (1/2:ℂ) • (qP (nulCon hτ) E + qa (nulCon hτ) E 0 sv0) := by
      rw [ve, qa_smul, qa_add, uA]
    have h2 : qa (nulCon hτ) E 0 (vf δ) =
        (1/2:ℂ) • (qP (nulCon hτ) E + δ • qa (nulCon hτ) E 0 sv1) := by
      rw [vf, qa_smul, qa_add, qa_smul, uA]
    rw [← h1, ← h2, qA]
    fin_cases y
    · simp only [Fin.zero_eta, Fin.isValue, if_true] at hδ; subst hδ
      rw [ve_vf1]; unfold qa; rw [obs4_e1]; rfl
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, if_false] at hδ; subst hδ
      rw [ve_vfm1]; unfold qa; rw [obs4_e2]; rfl
  have hsq : ∀ x : Fin 2, (if x = 0 then (1:ℂ) else -1) * (if x = 0 then (1:ℂ) else -1) = 1 := by
    intro x; split_ifs <;> norm_num
  have crc : ∀ x y : Fin 2,
      ((F (.C 0) (cI x) : 𝔄) : (nulCon hτ).Quotient) * ((E (.R 0) (cI y) : 𝔄)) *
        ((F (.C 0) (cI x) : 𝔄)) = (1/2:ℂ) • ((F (.C 0) (cI x) : 𝔄) : (nulCon hτ).Quotient) := by
    intro x y
    rw [hcx x _ rfl, hry y _ rfl]
    exact crc_lemma _ _ _ (hef _) (heg _) hee (hfgf _ _ (hsq x))
  have rcr : ∀ x y : Fin 2,
      ((E (.R 0) (cI y) : 𝔄) : (nulCon hτ).Quotient) * ((F (.C 0) (cI x) : 𝔄)) *
        ((E (.R 0) (cI y) : 𝔄)) = (1/2:ℂ) • ((E (.R 0) (cI y) : 𝔄) : (nulCon hτ).Quotient) := by
    intro x y
    rw [hcx x _ rfl, hry y _ rfl]
    exact crc_lemma _ _ _ (heg _) (hef _) hee (hgfg _ _ (hsq y))
  have hesum : ((E (.R 0) 1 : 𝔄) : (nulCon hτ).Quotient) + ((E (.R 0) 2 : 𝔄)) =
      (1/2:ℂ) • (qP (nulCon hτ) E + qa (nulCon hτ) E 0 sv0) := by
    rw [← uA 0, ← qa_add, ← qa_smul]
    unfold qa; rw [← RingCon.coe_add]; congr 1
    rw [obs4_eq]; simp [u4, sv0]; norm_num
  -- Step 3: the flag sector vanishes
  have hpp : ((E (.R 0) 0 : 𝔄) : (nulCon hτ).Quotient) * ((E (.R 0) 0 : 𝔄)) =
      ((E (.R 0) 0 : 𝔄) : (nulCon hτ).Quotient) := by
    rw [← cm]; exact hq (rowA_idem hτ hE hF hl 0 0)
  have hS : ∀ x : Fin 2, ((E (.T x) 0 : 𝔄) : (nulCon hτ).Quotient) + ((E (.T x) 1 : 𝔄)) =
      ((E (.R 0) 0 : 𝔄) : (nulCon hτ).Quotient) + ((F (.C 0) (cI x) : 𝔄)) := fun x => by
    rw [← RingCon.coe_add, ← RingCon.coe_add]; exact hq (bridgeA hτ hE hF hl x)
  have hT : ∀ y : Fin 2, ((F (.U y) 0 : 𝔄) : (nulCon hτ).Quotient) + ((F (.U y) 1 : 𝔄)) =
      ((E (.R 0) 0 : 𝔄) : (nulCon hτ).Quotient) + ((E (.R 0) (cI y) : 𝔄)) := fun y => by
    rw [← RingCon.coe_add, ← RingCon.coe_add]; exact hq (bridgeB hτ hE hF hl y)
  have hpc : ∀ x : Fin 2, ((E (.R 0) 0 : 𝔄) : (nulCon hτ).Quotient) * ((F (.C 0) (cI x) : 𝔄)) = 0 :=
    fun x => by
      rw [hq (flag_eqv hτ hE hF hl 0 0), ← cm]
      exact hz (colB_ortho hτ hE hF hl 0 0 (cI x) (cI_ne_zero x))
  have hrp : ∀ y : Fin 2, ((E (.R 0) (cI y) : 𝔄) : (nulCon hτ).Quotient) * ((E (.R 0) 0 : 𝔄)) = 0 :=
    fun y => by rw [← cm]; exact hz (rowA_ortho hτ hE hF hl 0 (cI y) 0 (cI_ne_zero y).symm)
  have sA : ∀ (x : Fin 2) (a : Fin 5), a.val < 2 → ((E (.T x) a : 𝔄) : (nulCon hτ).Quotient) *
      (((E (.R 0) 0 : 𝔄) : (nulCon hτ).Quotient) + ((F (.C 0) (cI x) : 𝔄))) =
      ((E (.T x) a : 𝔄) : (nulCon hτ).Quotient) := fun x a ha => by
    rw [← RingCon.coe_add, ← cm]; exact (hq (suppA hτ hE hF hl x a ha)).symm
  have sB : ∀ (y : Fin 2) (b : Fin 5), b.val < 2 →
      (((E (.R 0) 0 : 𝔄) : (nulCon hτ).Quotient) + ((E (.R 0) (cI y) : 𝔄))) *
      ((F (.U y) b : 𝔄) : (nulCon hτ).Quotient) = ((F (.U y) b : 𝔄) : (nulCon hτ).Quotient) :=
    fun y b hb => by
      rw [← RingCon.coe_add, ← cm]; exact (hq (suppB hτ hE hF hl y b hb)).symm
  have sB' : ∀ (y : Fin 2) (b : Fin 5), b.val < 2 → ((F (.U y) b : 𝔄) : (nulCon hτ).Quotient) *
      (((E (.R 0) 0 : 𝔄) : (nulCon hτ).Quotient) + ((E (.R 0) (cI y) : 𝔄))) =
      ((F (.U y) b : 𝔄) : (nulCon hτ).Quotient) := fun y b hb => by
    rw [← RingCon.coe_add, ← cm]; exact (hq (suppB' hτ hE hF hl y b hb)).symm
  have lose : ∀ (x y : Fin 2) (a b : Fin 5), gFMS.V (.T x) (.U y) a b = false →
      ((E (.T x) a : 𝔄) : (nulCon hτ).Quotient) * ((F (.U y) b : 𝔄)) = 0 :=
    fun x y a b h => by rw [← cm]; exact hz (hl _ _ _ _ h)
  have hccx : ∀ x : Fin 2, ((F (.C 0) (cI x) : 𝔄) : (nulCon hτ).Quotient) *
      ((F (.C 0) (cI x) : 𝔄)) = ((F (.C 0) (cI x) : 𝔄) : (nulCon hτ).Quotient) :=
    fun x => by rw [← cm]; exact hq (colB_idem hτ hE hF hl 0 (cI x))
  have hrry : ∀ y : Fin 2, ((E (.R 0) (cI y) : 𝔄) : (nulCon hτ).Quotient) *
      ((E (.R 0) (cI y) : 𝔄)) = ((E (.R 0) (cI y) : 𝔄) : (nulCon hτ).Quotient) :=
    fun y => by rw [← cm]; exact hq (rowA_idem hτ hE hF hl 0 (cI y))
  have hsE0 := sA 0 0 (by decide)
  have hsE0' := sA 0 1 (by decide)
  have hsF0 := sB 0 0 (by decide)
  have hsF0' := sB 0 1 (by decide)
  have st3 := step3_ring _ _ _ _ _ _ _ _ _ _ _ _ _ hpp (hS 0) (hS 1) (hT 0) (hT 1) (hpc 0) (hpc 1)
    (hrp 0) (hrp 1) (by rw [sub_mul, hsE0, hsE0']) (by rw [mul_sub, hsF0, hsF0'])
    (lose 0 0 0 1 (by decide)) (lose 0 0 1 0 (by decide)) (lose 0 1 0 1 (by decide))
    (lose 0 1 1 0 (by decide)) (lose 1 0 0 1 (by decide)) (lose 1 0 1 0 (by decide))
    (lose 1 1 0 0 (by decide)) (lose 1 1 1 1 (by decide)) (hccx 0)
  have key3 : Eqv τ (E (.R 0) 0) (E (.R 0) 0 * (E (.T 0) 0 - E (.T 0) 1) * F (.C 0) (cI 0) *
      F (.C 0) (cI 0) * E (.R 0) (cI 0) * (F (.U 0) 0 - F (.U 0) 1) * E (.R 0) 0) :=
    hq' (by simp only [RingCon.coe_mul, RingCon.coe_sub]; exact st3)
  have key4 : Eqv τ (E (.R 0) 0 * (F (.U 0) 0 - F (.U 0) 1) * E (.R 0) (cI 0) * F (.C 0) (cI 0) *
      F (.C 0) (cI 0) * E (.R 0) (cI 0) * (F (.U 0) 0 - F (.U 0) 1) * E (.R 0) 0)
      ((1/2:ℂ) • (E (.R 0) 0 * (F (.U 0) 0 - F (.U 0) 1) * E (.R 0) (cI 0) *
      E (.R 0) (cI 0) * (F (.U 0) 0 - F (.U 0) 1) * E (.R 0) 0)) := by
    apply hq'
    simp only [RingCon.coe_mul, RingCon.coe_sub, RingCon.coe_smul]
    have hr := rcr 0 0
    have hc2 := hccx 0
    have hr2 := hrry 0
    generalize ((F (.U 0) 0 : 𝔄) : (nulCon hτ).Quotient) - ((F (.U 0) 1 : 𝔄)) = BB
    generalize ((E (.R 0) 0 : 𝔄) : (nulCon hτ).Quotient) = pp
    generalize ((E (.R 0) (cI 0) : 𝔄) : (nulCon hτ).Quotient) = rr at hr hr2 ⊢
    generalize ((F (.C 0) (cI 0) : 𝔄) : (nulCon hτ).Quotient) = cc at hr hc2 ⊢
    calc pp * BB * rr * cc * cc * rr * BB * pp = pp * BB * (rr * (cc * cc) * rr) * BB * pp := by
          noncomm_ring
      _ = (1/2:ℂ) • (pp * BB * rr * BB * pp) := by
          rw [hc2, hr]; simp only [mul_smul_comm, smul_mul_assoc]
      _ = (1/2:ℂ) • (pp * BB * (rr * rr) * BB * pp) := by rw [hr2]
      _ = (1/2:ℂ) • (pp * BB * rr * rr * BB * pp) := by noncomm_ring
  -- the trace inequality
  have saE : ∀ q a, star (E q a) = E q a := fun q a => effect_selfAdjoint (hE q) a
  have saF : ∀ r b, star (F r b) = F r b := fun r b => effect_selfAdjoint (hF r) b
  have hnulp : Nul τ (E (.R 0) 0) := by
    letI := CStarAlgebra.spectralOrder 𝔄
    haveI := CStarAlgebra.spectralOrderedRing 𝔄
    set p0 := E (.R 0) 0 with hp0
    set Aop := E (.T 0) 0 - E (.T 0) 1 with hAop
    set cc := F (.C 0) (cI 0) with hcc
    set rr := E (.R 0) (cI 0) with hrr
    set Bop := F (.U 0) 0 - F (.U 0) 1 with hBop
    have sp : star p0 = p0 := saE _ _
    have sA' : star Aop = Aop := by rw [hAop, star_sub, saE, saE]
    have sc : star cc = cc := saF _ _
    have sr : star rr = rr := saE _ _
    have sB'' : star Bop = Bop := by rw [hBop, star_sub, saF, saF]
    have huv : star (cc * (Aop * p0)) * (cc * (rr * (Bop * p0))) =
        p0 * Aop * cc * cc * rr * Bop * p0 := by
      simp only [star_mul, sp, sA', sc]; noncomm_ring
    have hvv : star (cc * (rr * (Bop * p0))) * (cc * (rr * (Bop * p0))) =
        p0 * Bop * rr * cc * cc * rr * Bop * p0 := by
      simp only [star_mul, sp, sB'', sc, sr]; noncomm_ring
    have hww : star (rr * (Bop * p0)) * (rr * (Bop * p0)) = p0 * Bop * rr * rr * Bop * p0 := by
      simp only [star_mul, sp, sB'', sr]; noncomm_ring
    have hcA : star cc * cc ≤ 1 := sq_le_one_of_effect (effect_nonneg (hF _) _)
      (effect_le_one (hF _) _)
    have hrA : star rr * rr ≤ 1 := sq_le_one_of_effect (effect_nonneg (hE _) _)
      (effect_le_one (hE _) _)
    have hAA : star Aop * Aop ≤ 1 := sq_le_one_of_diff (effect_nonneg (hE _) _)
      (effect_nonneg (hE _) _) (effect_pair_le_one (hE _) 0 1 (by decide))
    have hBB : star Bop * Bop ≤ 1 := sq_le_one_of_diff (effect_nonneg (hF _) _)
      (effect_nonneg (hF _) _) (effect_pair_le_one (hF _) 0 1 (by decide))
    have nu : N2 τ (cc * (Aop * p0)) ≤ N2 τ p0 :=
      (n2_mul_le hτ hcA _).trans (n2_mul_le hτ hAA _)
    have nw : N2 τ (rr * (Bop * p0)) ≤ N2 τ p0 :=
      (n2_mul_le hτ hrA _).trans (n2_mul_le hτ hBB _)
    have nv : N2 τ (cc * (rr * (Bop * p0))) = (1/2) * N2 τ (rr * (Bop * p0)) := by
      unfold N2
      rw [hvv, hww, tau_congr hτ key4, map_smul, smul_eq_mul, Complex.mul_re]
      simp
    have hpp' : τ p0 = τ (star p0 * p0) := by
      rw [sp]; exact (tau_congr hτ (rowA_idem hτ hE hF hl 0 0)).symm
    have ht : τ p0 = (N2 τ p0 : ℂ) := by
      apply Complex.ext
      · simp [N2, hpp']
      · simp only [Complex.ofReal_im]; rw [hpp']; exact (tau_pos hτ p0).2
    have hcs := cs_sq hτ (cc * (Aop * p0)) (cc * (rr * (Bop * p0)))
    rw [huv, ← tau_congr hτ key3, ht, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hcs
    have h0 := n2_nonneg hτ p0
    have h1 := n2_nonneg hτ (cc * (Aop * p0))
    have h2 := n2_nonneg hτ (rr * (Bop * p0))
    have : N2 τ p0 = 0 := by
      rw [nv] at hcs
      nlinarith [mul_le_mul nu nw h2 h0]
    exact nul_of_n2 hτ this
  have hp0z : ((E (.R 0) 0 : 𝔄) : (nulCon hτ).Quotient) = 0 := hz hnulp
  -- Step 4: the Magic-Square sector vanishes
  have hS' : ∀ x : Fin 2, ((E (.T x) 0 : 𝔄) : (nulCon hτ).Quotient) + ((E (.T x) 1 : 𝔄)) =
      ((F (.C 0) (cI x) : 𝔄) : (nulCon hτ).Quotient) := fun x => by
    rw [hS x, hp0z, zero_add]
  have hT' : ∀ y : Fin 2, ((F (.U y) 0 : 𝔄) : (nulCon hτ).Quotient) + ((F (.U y) 1 : 𝔄)) =
      ((E (.R 0) (cI y) : 𝔄) : (nulCon hτ).Quotient) := fun y => by
    rw [hT y, hp0z, zero_add]
  have sA0 : ∀ (x : Fin 2) (a : Fin 5), a.val < 2 → ((E (.T x) a : 𝔄) : (nulCon hτ).Quotient) *
      ((F (.C 0) (cI x) : 𝔄)) = ((E (.T x) a : 𝔄) : (nulCon hτ).Quotient) := fun x a ha => by
    have := sA x a ha; rwa [hp0z, zero_add] at this
  have sB0 : ∀ (y : Fin 2) (b : Fin 5), b.val < 2 → ((E (.R 0) (cI y) : 𝔄) : (nulCon hτ).Quotient) *
      ((F (.U y) b : 𝔄)) = ((F (.U y) b : 𝔄) : (nulCon hτ).Quotient) := fun y b hb => by
    have := sB y b hb; rwa [hp0z, zero_add] at this
  have sB0' : ∀ (y : Fin 2) (b : Fin 5), b.val < 2 → ((F (.U y) b : 𝔄) : (nulCon hτ).Quotient) *
      ((E (.R 0) (cI y) : 𝔄)) = ((F (.U y) b : 𝔄) : (nulCon hτ).Quotient) := fun y b hb => by
    have := sB' y b hb; rwa [hp0z, zero_add] at this
  have hr10 : ((E (.R 0) (cI 1) : 𝔄) : (nulCon hτ).Quotient) * ((E (.R 0) (cI 0) : 𝔄)) = 0 := by
    rw [← cm]; exact hz (rowA_ortho hτ hE hF hl 0 (cI 1) (cI 0) (by decide))
  have hr01 : ((E (.R 0) (cI 0) : 𝔄) : (nulCon hτ).Quotient) * ((E (.R 0) (cI 1) : 𝔄)) = 0 := by
    rw [← cm]; exact hz (rowA_ortho hτ hE hF hl 0 (cI 0) (cI 1) (by decide))
  have hcr : ((F (.C 0) (cI 0) : 𝔄) : (nulCon hτ).Quotient) + ((F (.C 0) (cI 1) : 𝔄)) =
      ((E (.R 0) (cI 0) : 𝔄) : (nulCon hτ).Quotient) + ((E (.R 0) (cI 1) : 𝔄)) := by
    have h := cell hτ hE hF hl (.R 0) (.C 0) {1, 2} {1, 2} (by decide)
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at h
    rw [← RingCon.coe_add, ← RingCon.coe_add]; exact (hq h).symm
  obtain ⟨-, -, hr0z, hr1z⟩ := step4_ring _ _ _ _ _ _ _ _ _ _ _ _ (hS' 0) (hS' 1)
    (by rw [add_comm]; exact hS' 1) (hT' 0) (hT' 1) (by rw [add_comm]; exact hT' 1)
    (sA0 0 0 (by decide)) (sA0 1 0 (by decide)) (sA0 1 1 (by decide))
    (sB0 0 0 (by decide)) (sB0' 0 0 (by decide)) (sB0 1 0 (by decide)) (sB0' 1 0 (by decide))
    (sB0 1 1 (by decide)) (sB0' 1 1 (by decide))
    (crc 0 0) (crc 0 1) (crc 1 0) (crc 1 1) (rcr 0 0) (rcr 0 1) (rcr 1 1)
    (lose 0 0 0 1 (by decide)) (lose 0 0 1 0 (by decide)) (lose 0 1 0 1 (by decide))
    (lose 0 1 1 0 (by decide)) (lose 1 0 0 1 (by decide)) (lose 1 0 1 0 (by decide))
    (lose 1 1 0 0 (by decide)) (lose 1 1 1 1 (by decide)) hr10 hr01 hcr
  have he0 : (1/2:ℂ) • (qP (nulCon hτ) E + qa (nulCon hτ) E 0 sv0) = 0 := by
    rw [← hesum]; exact (congrArg₂ (· + ·) hr0z hr1z).trans (add_zero 0)
  have hPa0 : qP (nulCon hτ) E + qa (nulCon hτ) E 0 sv0 = 0 := by
    have := congrArg (fun Y => (2:ℂ) • Y) he0
    simpa [smul_smul] using this
  -- the final trace computation
  have k1 : Eqv τ (1 - E (.R 0) 0 + obs4 (E (.R 0)) sv0) 0 := by
    apply hq'; rw [RingCon.coe_add, RingCon.coe_zero]; exact hPa0
  have k2 : Eqv τ (obs4 (E (.R 0)) sv0) (obs4 (E (.R 0)) sv0 *
      (obs4 (E (.R 1)) sv1 * obs4 (E (.R 1)) sv1)) := by
    apply hq'; simp only [RingCon.coe_mul]
    have h1 : qa (nulCon hτ) E 1 sv1 * qa (nulCon hτ) E 1 sv1 = qP (nulCon hτ) E := by
      rw [qA, sv11, uA]
    have := AP 0 sv0
    unfold qa at h1 this
    rw [h1, this]
  have k3 : Eqv τ (obs4 (E (.R 0)) sv0 * obs4 (E (.R 1)) sv1)
      (-(obs4 (E (.R 1)) sv1 * obs4 (E (.R 0)) sv0)) := by
    apply hq'; simp only [RingCon.coe_mul, RingCon.coe_neg]
    unfold qa at had; exact had
  have hta : τ (obs4 (E (.R 0)) sv0) = 0 := by
    have e1 := tau_congr hτ k2
    have e2 : τ (obs4 (E (.R 0)) sv0 * (obs4 (E (.R 1)) sv1 * obs4 (E (.R 1)) sv1)) =
        -τ (obs4 (E (.R 0)) sv0 * (obs4 (E (.R 1)) sv1 * obs4 (E (.R 1)) sv1)) := by
      calc τ (obs4 (E (.R 0)) sv0 * (obs4 (E (.R 1)) sv1 * obs4 (E (.R 1)) sv1))
          = τ (obs4 (E (.R 0)) sv0 * obs4 (E (.R 1)) sv1 * obs4 (E (.R 1)) sv1) := by
            rw [mul_assoc]
        _ = τ (-(obs4 (E (.R 1)) sv1 * obs4 (E (.R 0)) sv0) * obs4 (E (.R 1)) sv1) :=
            tau_congr hτ (eqv_mul_right hτ k3 _)
        _ = -τ (obs4 (E (.R 1)) sv1 * (obs4 (E (.R 0)) sv0 * obs4 (E (.R 1)) sv1)) := by
            rw [neg_mul, map_neg, mul_assoc]
        _ = -τ (obs4 (E (.R 0)) sv0 * (obs4 (E (.R 1)) sv1 * obs4 (E (.R 1)) sv1)) := by
            rw [hτ.2.2, mul_assoc]
    rw [e1]
    have := e2; linear_combination (1/2:ℂ) * this
  have ht1 := tau_congr hτ k1
  rw [map_add, map_sub, hτ.2.1, tau_eq_zero_of_nul hτ hnulp, hta, map_zero] at ht1
  norm_num at ht1

end final

section attain
open Filter Topology
open scoped ENNReal

/-- tracial states are contractive -/
lemma tau_norm_le {𝔅 : Type*} [CStarAlgebra 𝔅] {τ : 𝔅 →ₗ[ℂ] ℂ} (hτ : IsTracialState τ)
    (a : 𝔅) : ‖τ a‖ ≤ ‖a‖ := by
  letI := CStarAlgebra.spectralOrder 𝔅
  haveI := CStarAlgebra.spectralOrderedRing 𝔅
  have h1 := cs_sq hτ 1 a
  rw [star_one, one_mul] at h1
  have hN1 : N2 τ (1 : 𝔅) = 1 := by simp [N2, hτ.2.1]
  have hNa : N2 τ a ≤ ‖a‖ ^ 2 := by
    have h := tau_mono hτ (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := a))
    have h2 : τ (algebraMap ℝ 𝔅 (‖a‖ ^ 2)) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul, hτ.2.1, smul_eq_mul,
        mul_one]
    rw [h2] at h
    have := (Complex.le_def.mp h).1
    rw [Complex.ofReal_re] at this
    exact this
  rw [hN1, one_mul] at h1
  nlinarith [norm_nonneg (τ a), norm_nonneg a]

lemma nonneg_of_tendsto {f : ℕ → ℂ} {l : Filter ℕ} [l.NeBot] {z : ℂ} (hf : Tendsto f l (𝓝 z))
    (h : ∀ n, 0 ≤ f n) : 0 ≤ z := by
  rw [Complex.nonneg_iff]
  constructor
  · exact ge_of_tendsto ((Complex.continuous_re.tendsto z).comp hf)
      (Eventually.of_forall fun n => (Complex.nonneg_iff.mp (h n)).1)
  · have h1 := (Complex.continuous_im.tendsto z).comp hf
    have h2 : (Complex.im ∘ f) = fun _ => 0 := funext fun n => (Complex.nonneg_iff.mp (h n)).2.symm
    rw [h2] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1

/-- the set of tracial winning probabilities -/
def trSet {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) : Set ℝ :=
  {p : ℝ | ∃ (𝔄 : Type) (_ : CStarAlgebra 𝔄) (τ : 𝔄 →ₗ[ℂ] ℂ) (E : X → A → 𝔄)
    (F : Y → B → 𝔄), IsTracialState τ ∧ (∀ x, IsPOVMIn (E x)) ∧ (∀ y, IsPOVMIn (F y)) ∧
    tracialWinOf G τ E F = p}

/-- attainment of the tracial value (ultraproduct-type limit in `ℓ^∞`). -/
theorem tracial_attained {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) (hne : (trSet G).Nonempty) (hbdd : BddAbove (trSet G)) :
    sSup (trSet G) ∈ trSet G := by
  classical
  obtain ⟨u, -, hu, hmem⟩ := exists_seq_tendsto_sSup hne hbdd
  choose 𝔄 inst τ E F hτ hE hF hwin using hmem
  letI : ∀ n, CStarAlgebra (𝔄 n) := inst
  haveI : ∀ n, Nontrivial (𝔄 n) := fun n => by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have := (hτ n).2.1
    rw [← h, map_zero] at this
    exact zero_ne_one this
  letI : CStarAlgebra (lp 𝔄 ∞) := {}
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hUle : (U : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hlim : ∀ a : lp 𝔄 ∞, ∃ z : ℂ, Tendsto (fun n => τ n (a n)) (U : Filter ℕ) (𝓝 z) := by
    intro a
    have hK : IsCompact (Metric.closedBall (0:ℂ) ‖a‖) := isCompact_closedBall 0 _
    have hU : ((Ultrafilter.map (fun n => τ n (a n)) U : Ultrafilter ℂ) : Filter ℂ) ≤
        𝓟 (Metric.closedBall 0 ‖a‖) := by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
      apply Filter.univ_mem'
      intro n
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      exact (tau_norm_le (hτ n) (a n)).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero a n)
    obtain ⟨z, -, hz⟩ := hK.ultrafilter_le_nhds _ hU
    exact ⟨z, by rw [Ultrafilter.coe_map] at hz; exact hz⟩
  have hT : ∀ a : lp 𝔄 ∞, Tendsto (fun n => τ n (a n)) (U : Filter ℕ)
      (𝓝 (limUnder (U : Filter ℕ) (fun n => τ n (a n)))) := fun a => tendsto_nhds_limUnder (hlim a)
  let τω : lp 𝔄 ∞ →ₗ[ℂ] ℂ :=
    { toFun := fun a => limUnder (U : Filter ℕ) (fun n => τ n (a n))
      map_add' := fun a b => by
        apply tendsto_nhds_unique (hT (a + b))
        have := (hT a).add (hT b)
        simpa [lp.coeFn_add, map_add] using this
      map_smul' := fun c a => by
        apply tendsto_nhds_unique (hT (c • a))
        have := (hT a).const_mul c
        simpa [lp.coeFn_smul, map_smul] using this }
  have hτω : ∀ a, Tendsto (fun n => τ n (a n)) (U : Filter ℕ) (𝓝 (τω a)) := hT
  -- the limit POVMs
  have hEb : ∀ n x a, ‖E n x a‖ ≤ 1 := fun n x a => by
    letI := CStarAlgebra.spectralOrder (𝔄 n)
    haveI := CStarAlgebra.spectralOrderedRing (𝔄 n)
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (effect_nonneg (hE n x) a)).mpr
      (effect_le_one (hE n x) a)
  have hFb : ∀ n y b, ‖F n y b‖ ≤ 1 := fun n y b => by
    letI := CStarAlgebra.spectralOrder (𝔄 n)
    haveI := CStarAlgebra.spectralOrderedRing (𝔄 n)
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (effect_nonneg (hF n y) b)).mpr
      (effect_le_one (hF n y) b)
  choose bE hbE using fun n x a => (hE n x).1 a
  choose bF hbF using fun n y b => (hF n y).1 b
  have sqb : ∀ {𝔇 : Type} [CStarAlgebra 𝔇] (b : 𝔇), ‖star b * b‖ ≤ 1 → ‖b‖ ≤ 1 := by
    intro 𝔇 _ b hb
    rw [CStarRing.norm_star_mul_self] at hb
    nlinarith [norm_nonneg b]
  have hbEb : ∀ n x a, ‖bE n x a‖ ≤ 1 := fun n x a => sqb _ (by rw [← hbE]; exact hEb n x a)
  have hbFb : ∀ n y b, ‖bF n y b‖ ≤ 1 := fun n y b => sqb _ (by rw [← hbF]; exact hFb n y b)
  have mem : ∀ f : ∀ n, 𝔄 n, (∀ n, ‖f n‖ ≤ 1) → Memℓp f ∞ := fun f hf =>
    memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; exact hf n⟩
  let Eω : X → A → lp 𝔄 ∞ := fun x a => ⟨fun n => E n x a, mem _ fun n => hEb n x a⟩
  let Fω : Y → B → lp 𝔄 ∞ := fun y b => ⟨fun n => F n y b, mem _ fun n => hFb n y b⟩
  have povm : ∀ {Z C : Type} [Fintype C] (e : ℕ → Z → C → ∀ n, 𝔄 n)
      (G' : ∀ n, Z → C → 𝔄 n) (bb : ∀ n, Z → C → 𝔄 n)
      (hG' : ∀ n z c, ‖G' n z c‖ ≤ 1) (hbb : ∀ n z c, ‖bb n z c‖ ≤ 1)
      (hGb : ∀ n z c, G' n z c = star (bb n z c) * bb n z c)
      (hsum : ∀ n z, ∑ c, G' n z c = 1) (z : Z),
      IsPOVMIn (fun c => (⟨fun n => G' n z c, mem _ fun n => hG' n z c⟩ : lp 𝔄 ∞)) := by
    intro Z C _ _ G' bb hG' hbb hGb hsum z
    refine ⟨fun c => ⟨⟨fun n => bb n z c, mem _ fun n => hbb n z c⟩, ?_⟩, ?_⟩
    · apply lp.ext; funext n
      rw [lp.infty_coeFn_mul, lp.coeFn_star]
      exact hGb n z c
    · apply lp.ext; funext n
      rw [lp.coeFn_sum, Finset.sum_apply, lp.infty_coeFn_one]
      exact hsum n z
  have hEω : ∀ x, IsPOVMIn (Eω x) := povm (fun _ _ _ n => 0) E bE hEb hbEb hbE
    (fun n x => (hE n x).2)
  have hFω : ∀ y, IsPOVMIn (Fω y) := povm (fun _ _ _ n => 0) F bF hFb hbFb hbF
    (fun n y => (hF n y).2)
  have htr : IsTracialState τω := by
    refine ⟨fun a => ?_, ?_, fun a b => ?_⟩
    · apply nonneg_of_tendsto (hτω (star a * a))
      intro n
      rw [lp.infty_coeFn_mul, lp.coeFn_star]
      exact (hτ n).1 (a n)
    · apply tendsto_nhds_unique (hτω 1)
      simp only [lp.infty_coeFn_one, Pi.one_apply, (hτ _).2.1]
      exact tendsto_const_nhds
    · apply tendsto_nhds_unique (hτω (a * b))
      have := hτω (b * a)
      simp only [lp.infty_coeFn_mul, Pi.mul_apply] at this ⊢
      simpa [(hτ _).2.2] using this
  refine ⟨lp 𝔄 ∞, inferInstance, τω, Eω, Fω, htr, hEω, hFω, ?_⟩
  have hconv : Tendsto (fun n => tracialWinOf G (τ n) (E n) (F n)) (U : Filter ℕ)
      (𝓝 (tracialWinOf G τω Eω Fω)) := by
    unfold tracialWinOf
    refine tendsto_finset_sum _ fun x _ => tendsto_finset_sum _ fun y _ =>
      Tendsto.const_mul _ (tendsto_finset_sum _ fun a _ => tendsto_finset_sum _ fun b _ => ?_)
    split_ifs
    · have := hτω (Eω x a * Fω y b)
      simp only [lp.infty_coeFn_mul, Pi.mul_apply] at this
      exact (Complex.continuous_re.tendsto _).comp this
    · exact tendsto_const_nhds
  have h2 : Tendsto u (U : Filter ℕ) (𝓝 (sSup (trSet G))) := hu.mono_left hUle
  have h3 : (fun n => tracialWinOf G (τ n) (E n) (F n)) = u := funext hwin
  rw [h3] at hconv
  exact tendsto_nhds_unique hconv h2

end attain

section trbound
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

lemma tr_term_nonneg {𝔅 : Type*} [CStarAlgebra 𝔅] {τ : 𝔅 →ₗ[ℂ] ℂ} (hτ : IsTracialState τ)
    {α β : Type*} [Fintype α] [Fintype β] {E : α → 𝔅} {F : β → 𝔅}
    (hE : IsPOVMIn E) (hF : IsPOVMIn F) (a : α) (b : β) : 0 ≤ (τ (E a * F b)).re := by
  obtain ⟨e, he⟩ := hE.1 a
  obtain ⟨f, hf⟩ := hF.1 b
  have : τ (E a * F b) = τ (star (e * star f) * (e * star f)) := by
    rw [he, hf, show star e * e * (star f * f) = (star e * e * star f) * f by noncomm_ring,
      hτ.2.2, star_mul, star_star]; congr 1; noncomm_ring
  rw [this]; exact (tau_pos hτ _).1

lemma tr_sum_one {𝔅 : Type*} [CStarAlgebra 𝔅] {τ : 𝔅 →ₗ[ℂ] ℂ} (hτ : IsTracialState τ)
    {α β : Type*} [Fintype α] [Fintype β] {E : α → 𝔅} {F : β → 𝔅}
    (hE : IsPOVMIn E) (hF : IsPOVMIn F) : ∑ a, ∑ b, (τ (E a * F b)).re = 1 := by
  have : ∑ a, ∑ b, τ (E a * F b) = 1 := by
    rw [show ∑ a, ∑ b, τ (E a * F b) = τ ((∑ a, E a) * (∑ b, F b)) by
      rw [Finset.sum_mul_sum]; simp only [map_sum], hE.2, hF.2, mul_one, hτ.2.1]
  have h2 := congrArg Complex.re this
  simpa [Complex.re_sum] using h2

lemma tr_win_le_one {𝔅 : Type*} [CStarAlgebra 𝔅] {τ : 𝔅 →ₗ[ℂ] ℂ} (hτ : IsTracialState τ)
    (G : Game X Y A B) (hG : G.Valid) {E : X → A → 𝔅} {F : Y → B → 𝔅}
    (hE : ∀ x, IsPOVMIn (E x)) (hF : ∀ y, IsPOVMIn (F y)) : tracialWinOf G τ E F ≤ 1 := by
  unfold tracialWinOf
  calc ∑ x, ∑ y, G.π x y * ∑ a, ∑ b, (if G.V x y a b then (τ (E x a * F y b)).re else 0)
      ≤ ∑ x, ∑ y, G.π x y * ∑ a, ∑ b, (τ (E x a * F y b)).re := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (hG.1 x y).le
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        split_ifs
        · exact le_rfl
        · exact tr_term_nonneg hτ (hE x) (hF y) a b
    _ = 1 := by simp_rw [tr_sum_one hτ (hE _) (hF _), mul_one]; exact hG.2

end trbound

lemma gFMS_valid : gFMS.Valid := by
  refine ⟨fun _ _ => by norm_num [gFMS], ?_⟩
  have hA : Fintype.card QA = 5 := rfl
  have hB : Fintype.card QB = 5 := rfl
  simp only [gFMS, Finset.sum_const, Finset.card_univ, hA, hB, nsmul_eq_mul]
  norm_num

theorem tracialValue_fms_lt_one : tracialValue gFMS < 1 := by
  classical
  show sSup (trSet gFMS) < 1
  by_cases hne : (trSet gFMS).Nonempty
  · have hbdd : BddAbove (trSet gFMS) := ⟨1, by
      rintro _ ⟨𝔄, _, τ, E, F, hτ, hE, hF, rfl⟩
      exact tr_win_le_one hτ gFMS gFMS_valid hE hF⟩
    have hle : sSup (trSet gFMS) ≤ 1 := csSup_le hne (by
      rintro _ ⟨𝔄, _, τ, E, F, hτ, hE, hF, rfl⟩
      exact tr_win_le_one hτ gFMS gFMS_valid hE hF)
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨𝔄, _, τ, E, F, hτ, hE, hF, hw⟩ := tracial_attained gFMS hne hbdd
      exact fms_contra hτ hE hF (perfect_nul hτ gFMS gFMS_valid hE hF (hw.trans h))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Real.sSup_empty]; norm_num

end W56
end RightEntanglement

open scoped ComplexOrder Matrix Kronecker

namespace RightEntanglement
namespace W56M

lemma corr_trace {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (ψ : ιA × ιB → ℂ) (E : Matrix ιA ιA ℂ) (F : Matrix ιB ιB ℂ) :
    star ψ ⬝ᵥ ((E ⊗ₖ F) *ᵥ ψ) = (E * coeffMat ψ * Fᵀ * (coeffMat ψ)ᴴ).trace := by
  simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, coeffMat,
    Matrix.of_apply, Fintype.sum_prod_type, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

section me
open scoped Matrix.Norms.L2Operator MatrixOrder

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem me_tracial (G : Game X Y A B) (dA dB : ℕ) (S : Strategy (Fin dA) (Fin dB) X Y A B)
    (hME : IsMaxEntangled S.ψ) :
    ∃ (𝔄 : Type) (_ : CStarAlgebra 𝔄) (τ : 𝔄 →ₗ[ℂ] ℂ) (E : X → A → 𝔄) (F : Y → B → 𝔄),
      IsTracialState τ ∧ (∀ x, IsPOVMIn (E x)) ∧ (∀ y, IsPOVMIn (F y)) ∧
      tracialWinOf G τ E F = winProb G S := by
  classical
  set Ψ := coeffMat S.ψ with hΨ
  have hρ' : reducedA S.ψ = Ψ * Ψᴴ := rfl
  have hρH : (reducedA S.ψ).IsHermitian := by
    rw [hρ']; exact Matrix.isHermitian_mul_conjTranspose_self Ψ
  have hρpsd : (reducedA S.ψ).PosSemidef := by
    rw [hρ']; exact Matrix.posSemidef_self_mul_conjTranspose Ψ
  set ρ := reducedA S.ψ with hρdef
  set T := (ρ * ρ).trace with hT
  have hME' : ρ * ρ = T • ρ := hME
  set U : Matrix (Fin dA) (Fin dA) ℂ := (hρH.eigenvectorUnitary : Matrix (Fin dA) (Fin dA) ℂ)
    with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set lam := hρH.eigenvalues with hlam
  have hD : star U * ρ * U = Matrix.diagonal (fun j => (lam j : ℂ)) := by
    have := hρH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    rw [this]; rfl
  have hρU : ρ = U * Matrix.diagonal (fun j => (lam j : ℂ)) * star U := by
    rw [← hD]
    calc ρ = (U * star U) * ρ * (U * star U) := by rw [hUU']; simp
      _ = U * (star U * ρ * U) * star U := by noncomm_ring
  -- eigenvalues are 0 or T
  have hlamT : ∀ j, (lam j : ℂ) * lam j = T * lam j := by
    intro j
    have h1 : Matrix.diagonal (fun j => (lam j : ℂ)) * Matrix.diagonal (fun j => (lam j : ℂ)) =
        T • Matrix.diagonal (fun j => (lam j : ℂ)) := by
      rw [← hD]
      calc star U * ρ * U * (star U * ρ * U) = star U * ρ * (U * star U) * ρ * U := by
            noncomm_ring
        _ = star U * (ρ * ρ) * U := by rw [hUU']; noncomm_ring
        _ = T • (star U * ρ * U) := by rw [hME']; simp [Matrix.mul_smul, Matrix.smul_mul]
    have := congrFun (congrFun h1 j) j
    simpa [Matrix.diagonal_mul_diagonal] using this
  -- the support
  let K := {j : Fin dA // lam j ≠ 0}
  have hlamK : ∀ k : K, (lam k.1 : ℂ) = T := fun k => by
    have h := hlamT k.1
    have hne : (lam k.1 : ℂ) ≠ 0 := by exact_mod_cast k.2
    exact mul_right_cancel₀ hne h
  let V : Matrix (Fin dA) K ℂ := fun i k => U i k.1
  have hVV : Vᴴ * V = 1 := by
    ext k l
    have := congrFun (congrFun hUU k.1) l.1
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.conjTranspose_apply] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]
    by_cases h : k = l
    · subst h; simp
    · have h' : k.1 ≠ l.1 := fun h'' => h (Subtype.ext h'')
      rw [if_neg h, if_neg h']
  have hρV : ρ = T • (V * Vᴴ) := by
    ext i i'
    rw [hρU]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.star_apply,
      Matrix.conjTranspose_apply, smul_eq_mul]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => lam j ≠ 0), Finset.mul_sum]
    have h0 : ∑ j : {j // ¬ lam j ≠ 0}, U i j.1 * (lam j.1 : ℂ) * star (U i' j.1) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have : lam j.1 = 0 := not_not.mp j.2
      simp [this]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hlamK k]; ring
  -- normalisation
  have htrρ : ρ.trace = 1 := by
    have h := S.ψ_unit
    unfold IsUnitVec at h
    rw [hρ']
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, hΨ,
      coeffMat, Matrix.of_apply]
    have : ∀ i j, S.ψ (i, j) * star (S.ψ (i, j)) = ((‖S.ψ (i, j)‖ ^ 2 : ℝ) : ℂ) := by
      intro i j
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [this]
    simp_rw [← Complex.ofReal_sum]
    rw [← Fintype.sum_prod_type' (fun i j => ‖S.ψ (i, j)‖ ^ 2), h, Complex.ofReal_one]
  have htrK : ρ.trace = T * (Fintype.card K : ℂ) := by
    rw [hρV, Matrix.trace_smul, Matrix.trace_mul_comm, hVV, Matrix.trace_one, smul_eq_mul]
  have hKne : Nonempty K := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [htrK, Fintype.card_eq_zero, Nat.cast_zero, mul_zero] at htrρ
    exact zero_ne_one htrρ
  obtain ⟨k0⟩ := hKne
  set t : ℝ := lam k0.1 with ht
  have hTt : T = (t : ℂ) := (hlamK k0).symm
  have htpos : 0 < t := lt_of_le_of_ne (hρpsd.eigenvalues_nonneg k0.1) (Ne.symm k0.2)
  have hTne : T ≠ 0 := by rw [hTt]; exact_mod_cast htpos.ne'
  -- the support condition
  have hQΨ : V * Vᴴ * Ψ = Ψ := by
    set Q := 1 - V * Vᴴ with hQ
    have hQV : Q * (V * Vᴴ) = 0 := by
      rw [hQ, sub_mul, one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc V, hVV, Matrix.mul_one,
        sub_self]
    have hQH : Qᴴ = Q := by
      rw [hQ, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    have h1 : (Q * Ψ) * (Q * Ψ)ᴴ = 0 := by
      rw [Matrix.conjTranspose_mul, hQH,
        show Q * Ψ * (Ψᴴ * Q) = Q * (Ψ * Ψᴴ) * Q by simp only [Matrix.mul_assoc]]
      rw [← hρ', hρV, Matrix.mul_smul, Matrix.smul_mul, hQV, Matrix.zero_mul, smul_zero]
    have h2 : (Q * Ψ)ᴴ = 0 := by
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [Matrix.conjTranspose_conjTranspose]; exact h1
    have h3 : Q * Ψ = 0 := by
      rw [← Matrix.conjTranspose_conjTranspose (Q * Ψ), h2, Matrix.conjTranspose_zero]
    rw [hQ, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h3
    exact h3.symm
  have hQΨ' : Ψᴴ * (V * Vᴴ) = Ψᴴ := by
    have := congrArg Matrix.conjTranspose hQΨ
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose] at this
  -- the tracial strategy on `M_K`
  let E' : X → A → Matrix K K ℂ := fun x a => Vᴴ * S.E x a * V
  let F' : Y → B → Matrix K K ℂ := fun y b => T⁻¹ • (Vᴴ * Ψ * (S.F y b)ᵀ * Ψᴴ * V)
  let τ : Matrix K K ℂ →ₗ[ℂ] ℂ := T • Matrix.traceLinearMap K ℂ ℂ
  have hτap : ∀ M, τ M = T * M.trace := fun M => rfl
  letI inst : CStarAlgebra (Matrix K K ℂ) := Matrix.instCStarAlgebra
  have hTnn : (0 : ℂ) ≤ T := by rw [hTt]; exact_mod_cast htpos.le
  have hTinv : (0 : ℂ) ≤ T⁻¹ := by
    rw [hTt, ← Complex.ofReal_inv]; exact_mod_cast (inv_pos.mpr htpos).le
  have hpovm : ∀ {α : Type} [Fintype α] (M : α → Matrix K K ℂ), (∀ a, (M a).PosSemidef) →
      ∑ a, M a = 1 → IsPOVMIn M := by
    intro α _ M hM hs
    refine ⟨fun a => ?_, hs⟩
    obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hM a).nonneg
    exact ⟨b, hb⟩
  refine ⟨Matrix K K ℂ, inst, τ, E', F', ⟨fun M => ?_, ?_, fun M N => ?_⟩, fun x => ?_,
    fun y => ?_, ?_⟩
  · rw [hτap, Matrix.star_eq_conjTranspose]
    exact mul_nonneg hTnn (Matrix.posSemidef_conjTranspose_mul_self M).trace_nonneg
  · rw [hτap, Matrix.trace_one, ← htrK, htrρ]
  · rw [hτap, hτap, Matrix.trace_mul_comm]
  · refine hpovm _ (fun a => ((S.E_povm x).1 a).conjTranspose_mul_mul_same V) ?_
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, (S.E_povm x).2, Matrix.mul_one, hVV]
  · refine hpovm _ (fun b => ?_) ?_
    · have h := ((S.F_povm y).1 b).transpose.conjTranspose_mul_mul_same (Ψᴴ * V)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
      have h2 : Vᴴ * Ψ * (S.F y b)ᵀ * Ψᴴ * V = Vᴴ * Ψ * (S.F y b)ᵀ * (Ψᴴ * V) := by
        simp only [Matrix.mul_assoc]
      exact (h2 ▸ h).smul hTinv
    · have hFT : ∑ b, (S.F y b)ᵀ = 1 := by
        rw [← Matrix.transpose_sum, (S.F_povm y).2, Matrix.transpose_one]
      rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum, hFT,
        Matrix.mul_one,
        show Vᴴ * Ψ * Ψᴴ * V = Vᴴ * (Ψ * Ψᴴ) * V by simp only [Matrix.mul_assoc],
        ← hρ', hρV, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hTne, one_smul]
      calc Vᴴ * (V * Vᴴ) * V = (Vᴴ * V) * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hVV, Matrix.one_mul]
  · unfold tracialWinOf winProb winProbOf
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · have key : τ (E' x a * F' y b) = (S.E x a * Ψ * (S.F y b)ᵀ * Ψᴴ).trace := by
        calc τ (E' x a * F' y b) = T * (Vᴴ * S.E x a * V *
              (T⁻¹ • (Vᴴ * Ψ * (S.F y b)ᵀ * Ψᴴ * V))).trace := hτap _
          _ = (Vᴴ * S.E x a * V * (Vᴴ * Ψ * (S.F y b)ᵀ * Ψᴴ * V)).trace := by
              rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
                mul_inv_cancel₀ hTne, one_mul]
          _ = (Vᴴ * (S.E x a * (V * Vᴴ * Ψ) * (S.F y b)ᵀ * Ψᴴ * V)).trace := by
              simp only [Matrix.mul_assoc]
          _ = (Vᴴ * (S.E x a * Ψ * (S.F y b)ᵀ * Ψᴴ * V)).trace := by rw [hQΨ]
          _ = (S.E x a * Ψ * (S.F y b)ᵀ * Ψᴴ * V * Vᴴ).trace := by rw [Matrix.trace_mul_comm]
          _ = (S.E x a * Ψ * (S.F y b)ᵀ * (Ψᴴ * (V * Vᴴ))).trace := by
              simp only [Matrix.mul_assoc]
          _ = (S.E x a * Ψ * (S.F y b)ᵀ * Ψᴴ).trace := by rw [hQΨ']
      unfold corr
      rw [corr_trace, key]
    · rfl

end me

end W56M
end RightEntanglement

namespace RightEntanglement
namespace W56C

lemma tr_win_nonneg {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {𝔅 : Type*} [CStarAlgebra 𝔅] {τ : 𝔅 →ₗ[ℂ] ℂ} (hτ : IsTracialState τ)
    (G : Game X Y A B) (hG : G.Valid) {E : X → A → 𝔅} {F : Y → B → 𝔅}
    (hE : ∀ x, IsPOVMIn (E x)) (hF : ∀ y, IsPOVMIn (F y)) : 0 ≤ tracialWinOf G τ E F := by
  unfold tracialWinOf
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  refine mul_nonneg (hG.1 x y).le (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_)
  split_ifs
  · exact W56.tr_term_nonneg hτ (hE x) (hF y) a b
  · exact le_rfl

end W56C
end RightEntanglement

open RightEntanglement

theorem solution :
    (∀ (dA dB : ℕ) (S : Strategy (Fin dA) (Fin dB) QA QB (Fin 5) (Fin 5)),
        IsMaxEntangled S.ψ → winProb gFMS S < 1) ∧
      meValue gFMS ≤ tracialValue gFMS ∧ tracialValue gFMS < 1 := by
  have hbdd : BddAbove (W56.trSet gFMS) := ⟨1, by
    rintro _ ⟨𝔄, _, τ, E, F, hτ, hE, hF, rfl⟩
    exact W56.tr_win_le_one hτ gFMS W56.gFMS_valid hE hF⟩
  refine ⟨fun dA dB S hME => ?_, ?_, W56.tracialValue_fms_lt_one⟩
  · obtain ⟨𝔄, _, τ, E, F, hτ, hE, hF, hw⟩ := W56M.me_tracial gFMS dA dB S hME
    have hle : winProb gFMS S ≤ 1 := hw ▸ W56.tr_win_le_one hτ gFMS W56.gFMS_valid hE hF
    refine lt_of_le_of_ne hle fun h => ?_
    exact W56.fms_contra hτ hE hF (W56.perfect_nul hτ gFMS W56.gFMS_valid hE hF (hw.trans h))
  · show sSup _ ≤ sSup (W56.trSet gFMS)
    by_cases hne : {p : ℝ | ∃ (dA dB : ℕ) (S : Strategy (Fin dA) (Fin dB) QA QB (Fin 5) (Fin 5)),
        IsMaxEntangled S.ψ ∧ winProb gFMS S = p}.Nonempty
    · refine csSup_le hne ?_
      rintro _ ⟨dA, dB, S, hME, rfl⟩
      obtain ⟨𝔄, inst, τ, E, F, hτ, hE, hF, hw⟩ := W56M.me_tracial gFMS dA dB S hME
      exact le_csSup hbdd ⟨𝔄, inst, τ, E, F, hτ, hE, hF, hw⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Real.sSup_empty]
      apply Real.sSup_nonneg
      rintro _ ⟨𝔄, _, τ, E, F, hτ, hE, hF, rfl⟩
      exact W56C.tr_win_nonneg hτ gFMS W56.gFMS_valid hE hF
