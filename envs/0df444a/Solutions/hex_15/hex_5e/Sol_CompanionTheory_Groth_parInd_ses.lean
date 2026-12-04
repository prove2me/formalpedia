-- Prove2me | solution 1 for CompanionTheory.Groth.parInd_ses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:46:00.731161+00:00
-- url     : https://prove2.me/submissions/a1a643aa-1c9c-4c29-a486-bb1b0c3a9d99

import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Mathlib
import Definitions.hex_3c.hex_47.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskySegments_SegDefs
import Definitions.hex_2a.hex_e9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SocleOfMultiplicityOne
import Definitions.hex_42.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepSplitIntertwiner
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_ad.hex_87.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ClassProductIrreducibleLeft
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_CompanionTheory_SegQuotTwo_parIndMap_surjective
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_03.hex_2a.Thm_GlobalTheory_ParIndExact_parIndMap_exact
import Theorems.hex_01.hex_68.Thm_GlobalTheory_ParIndExact_parIndMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false
open CompanionTheory CompanionTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : ℕ}
namespace CompanionTheory.Groth
theorem _root_.solution {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)]
    [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n] (e : (Σ a, m a) ≃ n) {A B C : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    {ξ : Representation ℂ (Levi k m) A} {η : Representation ℂ (Levi k m) B} {ζ : Representation ℂ (Levi k m) C}
    (i : ξ.IntertwiningMap η) (q : η.IntertwiningMap ζ) (hi : Function.Injective i)
    (hq : Function.Surjective q) (he : Function.Exact i q) (hη : IsSmooth η) :
    Function.Injective (parIndMap e i) ∧ Function.Surjective (parIndMap e q) ∧
      Function.Exact (parIndMap e i) (parIndMap e q) := by
  refine ⟨GlobalTheory.ParIndExact.parIndMap_injective e i hi,
    GlobalTheory.CompanionTheory.SegQuotTwo.parIndMap_surjective e q hη hq, fun φ => ⟨fun hφ => ?_, ?_⟩⟩
  · exact GlobalTheory.ParIndExact.parIndMap_exact e i q hi (fun v hv => (he v).1 hv) φ hφ
  · rintro ⟨ψ, rfl⟩
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact he.apply_apply_eq_zero (ψ.1.1 g)
end CompanionTheory.Groth
