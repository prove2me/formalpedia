-- Prove2me | solution 1 for Annulus.relWidthMeasure_carrier_eq_coordSlab
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:08:48.092837+00:00
-- url     : https://prove2.me/submissions/bf9bb667-eff3-4eb5-8b94-cad18330080d

module
public import Mathlib
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (P : Plank) :
    relWidthMeasure P.carrier = relWidthMeasure {y : Plane | P.a ≤ y 0 ∧ y 0 ≤ P.b} := by
  have hon : Orthonormal ℝ (({0} : Set (Fin 2)).domRestrict (fun _ => P.n)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    subst hij
    simp only [Set.domRestrict_apply, ite_true]
    rw [real_inner_self_eq_norm_mul_norm, P.norm_n, mul_one]
  obtain ⟨B, hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp) hon
  set T := B.repr
  have hT : ∀ x, inner ℝ x P.n = T x 0 := by
    intro x
    rw [OrthonormalBasis.repr_apply_apply, hB 0 rfl, real_inner_comm]
  have hpre : P.carrier = T ⁻¹' {y : Plane | P.a ≤ y 0 ∧ y 0 ≤ P.b} := by
    ext x
    simp [Plank.carrier, hT]
  have hmp : MeasurePreserving T volume volume := T.measurePreserving
  rw [hpre, relWidthMeasure, withDensity_apply' _, withDensity_apply' _,
    ← hmp.setLIntegral_comp_preimage_emb T.toHomeomorph.measurableEmbedding relDensity
      {y : Plane | P.a ≤ y 0 ∧ y 0 ≤ P.b}]
  congr 1
  funext x
  simp [relDensity, LinearIsometryEquiv.norm_map]
end Annulus
