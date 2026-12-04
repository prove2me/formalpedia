-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZNuPair.whit2_isSubquotient_whitImg_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T17:34:29.368843+00:00
-- url     : https://prove2.me/submissions/4ad9b451-9dcf-4476-b51c-e5a309454855

import Mathlib
import Definitions.hex_47.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitImgMono
import Definitions.hex_e3.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientEquivOfIrreducibleImageStatement
import Definitions.hex_a2.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientOfExtensionStatement
import Definitions.hex_86.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSubquotientEquivStatement
import Definitions.hex_e6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivPiExteriorTensorBlockLevi
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_c2.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTwoBlockSubquotientTensor
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_4a.hex_15.Thm_GroundTheory_Automorphic_IsSubquotient_of_surjective
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CompanionTheory.BZNuPair
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZNuPair
namespace GlobalTheory.CompanionTheory.BZNuPair
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle) (d : Fin 2 → ℕ) {X : Type} [AddCommGroup X]
    [Module ℂ X] (J : Representation ℂ (Levi k fun a => Fin (d a)) X) :
    IsSubquotient (whit2 ψ d J) (whitImg ψ d J ⊤).toRepresentation := by
  let f : (whitImg ψ d J ⊤).toRepresentation.IntertwiningMap (whit2 ψ d J) :=
    ⟨(whitImg ψ d J ⊤).toSubmodule.subtype, fun _ => rfl⟩
  refine .of_surjective f fun w => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  exact ⟨⟨Submodule.Quotient.mk x, x, trivial, rfl⟩, rfl⟩
end GlobalTheory.CompanionTheory.BZNuPair
