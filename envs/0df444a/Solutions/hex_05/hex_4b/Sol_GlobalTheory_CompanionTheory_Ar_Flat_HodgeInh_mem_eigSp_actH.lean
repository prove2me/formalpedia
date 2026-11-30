-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.mem_eigSp_actH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:43:35.950308+00:00
-- url     : https://prove2.me/submissions/3e976958-50af-4a15-9179-ab732621f966

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Theorems.hex_6b.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_eigProj_actH
import Theorems.hex_b0.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_mem
import Theorems.hex_fe.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
open HodgeDeterminantLattice
variable {Ω : Type} [Field Ω] {E : Type} [Field E] [NumberField E]
variable (σ : E →+* Ω) (bar : 𝓞 E ≃+* 𝓞 E) (ω : 𝓞 E)
namespace GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
theorem _root_.solution (hω : ω - bar ω ≠ 0) (y : Ω × Module.Dual Ω Ω) :
    y ∈ HT.eigSp (actH σ bar) σ ↔ y.2 = 0 := by
  constructor
  · intro h
    have := HT.LatBasic.eigProj_of_mem h
    rw [eigProj_actH σ bar ω hω] at this
    rw [← this]
  · intro h
    have := HT.LatBasic.eigProj_mem (actH σ bar) σ y
    rwa [eigProj_actH σ bar ω hω, ← h] at this
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
