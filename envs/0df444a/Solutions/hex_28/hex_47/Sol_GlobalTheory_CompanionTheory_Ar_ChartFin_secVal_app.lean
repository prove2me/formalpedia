-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ChartFin.secVal_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:21:27.946709+00:00
-- url     : https://prove2.me/submissions/f11812c0-a518-4690-bf4c-c9a4a054317b

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_85.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingModelChartCompat
import Theorems.hex_aa.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_ChartFin_secVal_congr
import Theorems.hex_70.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_ChartFin_secVal_comp
import Theorems.hex_4b.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_ChartFin_secVal_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChartFin
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField TopologicalSpace
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
namespace GlobalTheory.CompanionTheory.Ar.ChartFin
theorem _root_.solution {ξ' : Spec (CommRingCat.of Ω') ⟶ X'} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {f : X' ⟶ X}
    {i : Ω →+* Ω'} (hd : Dominates ξ' ξ f i) (U : X.Opens) (h : genPt ξ ∈ U) (h' : genPt ξ' ∈ f ⁻¹ᵁ U)
    (s : Γ(X, U)) : secVal ξ' (f ⁻¹ᵁ U) h' (f.app U s) = i (secVal ξ U h s) := by
  have h1 : genPt (ξ' ≫ f) ∈ U := h'
  have h2 : genPt (Spec.map (CommRingCat.ofHom i) ≫ ξ) ∈ U := hd ▸ h1
  rw [← secVal_comp ξ' f U h1 h', secVal_congr hd U h1 h2, secVal_spec ξ i U h2 h]
end GlobalTheory.CompanionTheory.Ar.ChartFin
