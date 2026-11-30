-- Prove2me | Definitions.hex_b1.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionPoints
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionPoints
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T11:58:51.949805+00:00
-- url     : https://prove2.me/theorems/b1d9d6e3-e9d9-5ba6-8698-e2bda7212eb4
-- title:
--   PTwin Restriction Points
-- statement:
--   Definitions and structural lemmas for PTwin Restriction Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionPoints.lean

import Mathlib
import Definitions.hex_43.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OfParts
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_ea.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resMap_algebraMap_1f732520c4b3
import Theorems.hex_bd.hex_03.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resMap_eq_zero_iff_9d241324e3c6
import Theorems.hex_d0.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resMap_of_mem_beb554c01caf
import Theorems.hex_0a.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_residue_of_mem_8b91a0a080f8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts modVec resImage residue ResField)
noncomputable section
namespace RestrictionPoints
section Proof
variable {S : Type*} [CommRing S] {Ω : Type*} [Field Ω] [Algebra S Ω] {K : Type} {ι : K → Type}
theorem ratio_mem (y : (Σ k, ι k) → Ω) (c₁ : ∀ k, ι k) (q : Σ k, ι k) :
    y q / y ⟨q.1, c₁ q.1⟩ ∈ chartRingOver S y c₁ :=
  Algebra.subset_adjoin ⟨q, rfl⟩
theorem mem_locIn_of_mem (A : Subalgebra S Ω) (q : Ideal A) [q.IsPrime] {x : Ω} (hx : x ∈ A) :
    x ∈ locIn A q :=
  Subring.subset_closure ⟨⟨x, hx⟩, 1, Ideal.one_notMem q, by simp⟩
variable (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (p : Ideal (chartRingOver S y c)) [p.IsPrime]
theorem inv_mem_of_resMap_ne_zero {x : Ω} (hx : x ∈ locIn (chartRingOver S y c) p)
    (h : resMap y c p ⟨x, hx⟩ ≠ 0) : x⁻¹ ∈ locIn (chartRingOver S y c) p := by
  have hu : IsUnit (⟨x, hx⟩ : locIn (chartRingOver S y c) p) := by
    by_contra hn
    exact h ((resMap_eq_zero_iff y c p _).mpr hn)
  obtain ⟨t, ht⟩ := hu
  have h1 : (⟨x, hx⟩ : locIn (chartRingOver S y c) p) * ↑t⁻¹ = 1 := by rw [← ht]; exact t.mul_inv
  have h2 : x * ((↑t⁻¹ : locIn (chartRingOver S y c) p) : Ω) = 1 := congrArg Subtype.val h1
  rw [← eq_inv_of_mul_eq_one_right h2]
  exact (↑t⁻¹ : locIn (chartRingOver S y c) p).2
theorem resMap_div (u w t : locIn (chartRingOver S y c) p) (h : (w : Ω) * t = u)
    (ht : resMap y c p t ≠ 0) : resMap y c p w = resMap y c p u / resMap y c p t := by
  rw [eq_div_iff ht, ← map_mul]
  exact congrArg _ (Subtype.ext h)
theorem resMap_ratio (q : Σ k, ι k) (h : y q / y ⟨q.1, c q.1⟩ ∈ locIn (chartRingOver S y c) p) :
    resMap y c p ⟨y q / y ⟨q.1, c q.1⟩, h⟩ = modVec S y c p q :=
  (resMap_of_mem y c p ⟨_, ratio_mem y c q⟩ h).trans (residue_of_mem y c p _).symm
theorem ne_zero_of_modVec_ne_zero {q : Σ k, ι k} (h : modVec S y c p q ≠ 0) : y q ≠ 0 := by
  intro h0
  apply h
  have e : (⟨y q / y ⟨q.1, c q.1⟩, ratio_mem y c q⟩ : chartRingOver S y c) = 0 :=
    Subtype.ext (by simp [h0])
  show residue S y c p ((⟨y q / y ⟨q.1, c q.1⟩, ratio_mem y c q⟩ : chartRingOver S y c) : Ω) = 0
  rw [residue_of_mem, e, resq]
  simp
variable (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
include hc
theorem chart_le (c₁ : ∀ k, ι k) (hv : ∀ k, modVec S y c p ⟨k, c₁ k⟩ ≠ 0) :
    ∀ x ∈ chartRingOver S y c₁, x ∈ locIn (chartRingOver S y c) p := by
  let T : Subalgebra S Ω :=
    { toSubsemiring := (locIn (chartRingOver S y c) p).toSubsemiring
      algebraMap_mem' := fun s =>
        mem_locIn_of_mem (chartRingOver S y c) p ((chartRingOver S y c).algebraMap_mem s) }
  have hle : chartRingOver S y c₁ ≤ T := by
    apply Algebra.adjoin_le
    rintro _ ⟨q, rfl⟩
    have h1 := mem_locIn_of_mem (chartRingOver S y c) p (ratio_mem y c q)
    have h2 := mem_locIn_of_mem (chartRingOver S y c) p (ratio_mem y c ⟨q.1, c₁ q.1⟩)
    have h3 := inv_mem_of_resMap_ne_zero y c p h2 (by rw [resMap_ratio]; exact hv q.1)
    have hy1 : y ⟨q.1, c₁ q.1⟩ ≠ 0 := ne_zero_of_modVec_ne_zero y c p (hv q.1)
    have e : y q / y ⟨q.1, c₁ q.1⟩ =
        y q / y ⟨q.1, c q.1⟩ * (y ⟨q.1, c₁ q.1⟩ / y ⟨q.1, c q.1⟩)⁻¹ := by
      rw [inv_div, div_mul_div_comm, mul_comm (y ⟨q.1, c q.1⟩) (y ⟨q.1, c₁ q.1⟩),
        mul_div_mul_right _ _ (hc q.1)]
    show y q / y ⟨q.1, c₁ q.1⟩ ∈ locIn (chartRingOver S y c) p
    rw [e]
    exact mul_mem h1 h3
  exact fun x hx => hle hx
omit hc in

def resAlg (c₁ : ∀ k, ι k) (hA : ∀ x ∈ chartRingOver S y c₁, x ∈ locIn (chartRingOver S y c) p) :
    chartRingOver S y c₁ →ₐ[S] ResField S y c p where
  toFun a := resMap y c p ⟨a, hA a a.2⟩
  map_one' := (resMap y c p).map_one
  map_mul' a b := (resMap y c p).map_mul ⟨a, hA a a.2⟩ ⟨b, hA b b.2⟩
  map_zero' := (resMap y c p).map_zero
  map_add' a b := (resMap y c p).map_add ⟨a, hA a a.2⟩ ⟨b, hA b b.2⟩
  commutes' s := resMap_algebraMap y c p s _
theorem resAlg_ratio (c₁ : ∀ k, ι k) (hv : ∀ k, modVec S y c p ⟨k, c₁ k⟩ ≠ 0) (q : Σ k, ι k) :
    resAlg y c p c₁ (chart_le y c p hc c₁ hv) ⟨_, ratio_mem y c₁ q⟩ =
      modVec S y c p q / modVec S y c p ⟨q.1, c₁ q.1⟩ := by
  have h1 := mem_locIn_of_mem (chartRingOver S y c) p (ratio_mem y c q)
  have h2 := mem_locIn_of_mem (chartRingOver S y c) p (ratio_mem y c ⟨q.1, c₁ q.1⟩)
  have hy1 : y ⟨q.1, c₁ q.1⟩ ≠ 0 := ne_zero_of_modVec_ne_zero y c p (hv q.1)
  rw [← resMap_ratio y c p q h1, ← resMap_ratio y c p ⟨q.1, c₁ q.1⟩ h2]
  refine resMap_div y c p _ _ _ ?_ ?_
  · show y q / y ⟨q.1, c₁ q.1⟩ * (y ⟨q.1, c₁ q.1⟩ / y ⟨q.1, c q.1⟩) = y q / y ⟨q.1, c q.1⟩
    rw [div_mul_div_comm, mul_comm (y ⟨q.1, c₁ q.1⟩) (y ⟨q.1, c q.1⟩), mul_div_mul_right _ _ hy1]
  · rw [resMap_ratio]
    exact hv q.1
theorem resAlg_mem (c₁ : ∀ k, ι k) (hv : ∀ k, modVec S y c p ⟨k, c₁ k⟩ ≠ 0)
    (a : chartRingOver S y c₁) :
    resAlg y c p c₁ (chart_le y c p hc c₁ hv) a ∈ chartRingOver S (modVec S y c p) c₁ := by
  obtain ⟨a, ha⟩ := a
  have hA := chart_le y c p hc c₁ hv
  show resMap y c p ⟨a, hA a ha⟩ ∈ _
  refine Algebra.adjoin_induction
    (p := fun x hx => resMap y c p ⟨x, hA x hx⟩ ∈
      chartRingOver S (modVec S y c p) c₁) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨q, rfl⟩
    have e := resAlg_ratio y c p hc c₁ hv q
    show resMap y c p ⟨_, hA _ (ratio_mem y c₁ q)⟩ ∈ _
    rw [show resMap y c p ⟨_, hA _ (ratio_mem y c₁ q)⟩ = _ from e]
    exact Algebra.subset_adjoin ⟨q, rfl⟩
  · intro s
    show resMap y c p ⟨algebraMap S Ω s, _⟩ ∈ _
    rw [resMap_algebraMap]
    exact Subalgebra.algebraMap_mem _ s
  · intro x₁ x₂ h₁ h₂ ih₁ ih₂
    show resMap y c p ⟨x₁ + x₂, hA _ (add_mem h₁ h₂)⟩ ∈ _
    rw [show (⟨x₁ + x₂, hA _ (add_mem h₁ h₂)⟩ : locIn (chartRingOver S y c) p) =
      ⟨x₁, hA x₁ h₁⟩ + ⟨x₂, hA x₂ h₂⟩ from rfl, map_add]
    exact add_mem ih₁ ih₂
  · intro x₁ x₂ h₁ h₂ ih₁ ih₂
    show resMap y c p ⟨x₁ * x₂, hA _ (mul_mem h₁ h₂)⟩ ∈ _
    rw [show (⟨x₁ * x₂, hA _ (mul_mem h₁ h₂)⟩ : locIn (chartRingOver S y c) p) =
      ⟨x₁, hA x₁ h₁⟩ * ⟨x₂, hA x₂ h₂⟩ from rfl, map_mul]
    exact mul_mem ih₁ ih₂
def chartRes (c₁ : ∀ k, ι k) (hv : ∀ k, modVec S y c p ⟨k, c₁ k⟩ ≠ 0) :
    chartRingOver S y c₁ →ₐ[S] chartRingOver S (modVec S y c p) c₁ :=
  (resAlg y c p c₁ (chart_le y c p hc c₁ hv)).codRestrict _ (resAlg_mem y c p hc c₁ hv)
end Proof
end RestrictionPoints
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


