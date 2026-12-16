-- Prove2me | solution 1 for GlobalTheory.Poinc.FinPts.inv_mem_O_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T02:45:38.512192+00:00
-- url     : https://prove2.me/submissions/6c6849c6-3cdd-40b8-b3b3-13a3becd8e90

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_9b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeOfRingOnEqNonunitsAtPointStatement
import Definitions.hex_43.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelAffinePointEqOfInverseMemIffStatement
import Definitions.hex_80.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFractionRingOnOfMemModelLocalRingStatement
import Definitions.hex_03.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingOnPreimageIntegralOfFiniteModelMapStatement
import Definitions.hex_c9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureStalkFibre
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_78.hex_88.Thm_GlobalTheory_AffineThickening_Lifts_preimage_basicOpen
import Theorems.hex_56.hex_97.Thm_GlobalTheory_ZH_RatModel_IsHom_valF_app


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.FinPts
open GlobalTheory.Points RatModel
variable {o₁ Ω₁ o₂ Ω₂ : Type} [CommRing o₁] [Field Ω₁] [Algebra o₁ Ω₁] [CommRing o₂] [Field Ω₂] [Algebra o₂ Ω₂]
  [Algebra Ω₁ Ω₂] {M₁ : RatModel o₁ Ω₁} {M₂ : RatModel o₂ Ω₂} {q : M₂.Z ⟶ M₁.Z}
namespace GlobalTheory.Poinc.FinPts
theorem _root_.solution (hg : M₂.pt ≫ q = spMap (algebraMap Ω₁ Ω₂) ≫ M₁.pt) {z : M₂.Z} {x : Ω₁}
    (hx : x ∈ M₁.O (q z)) (h0 : x ≠ 0) (h : (algebraMap Ω₁ Ω₂ x)⁻¹ ∈ M₂.O z) : x⁻¹ ∈ M₁.O (q z) := by
  obtain ⟨U, a, hz, rfl⟩ := hx
  have e := valF_app hg ⟨_, hz⟩ a
  have hz' : z ∈ q ⁻¹ᵁ U := hz
  have hu : IsUnit (⟨valF M₂.pt (q ⁻¹ᵁ U) ((q.app U).hom a), valF_mem_O hz' _⟩ : M₂.O z) :=
    (isUnit_O_iff _).2 ⟨show valF M₂.pt (q ⁻¹ᵁ U) ((q.app U).hom a) ≠ 0 by rw [e]; exact (map_ne_zero _).2 h0,
      show (valF M₂.pt (q ⁻¹ᵁ U) ((q.app U).hom a))⁻¹ ∈ M₂.O z by rw [e]; exact h⟩
  rw [isUnit_valF_iff hz', ← Scheme.preimage_basicOpen] at hu
  exact ((isUnit_O_iff _).1 ((isUnit_valF_iff hz a).2 hu)).2
end GlobalTheory.Poinc.FinPts
