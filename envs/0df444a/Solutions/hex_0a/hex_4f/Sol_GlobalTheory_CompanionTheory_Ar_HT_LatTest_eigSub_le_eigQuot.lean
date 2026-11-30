-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.LatTest.eigSub_le_eigQuot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:04:12.565901+00:00
-- url     : https://prove2.me/submissions/56ceede5-7c2d-46cc-90b4-cfaf5cdba21d

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsDiffGenerator
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigSubEqDifferentSmulEigQuot
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero
import Theorems.hex_29.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatTest_eigProj_mem
import Theorems.hex_96.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatTest_eigProj_of_mem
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatTest
open Module NumberField TensorProduct
variable {A : Type} [CommRing A] {K : Type} [Field K] [Algebra A K]
  {V : Type} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
  {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CompanionTheory.Ar.HT.LatTest
theorem _root_.solution (ρ : 𝓞 E →+* Module.End K V) (σ : E →+* K) (X : Submodule A V) :
    eigSub ρ σ X ≤ eigQuot ρ σ X ∧ eigQuot ρ σ X ≤ (eigSp ρ σ).restrictScalars A :=
  ⟨fun x hx => ⟨x, hx.1, eigProj_of_mem hx.2⟩, by rintro _ ⟨x, -, rfl⟩; exact eigProj_mem ρ σ x⟩
end GlobalTheory.CompanionTheory.Ar.HT.LatTest
