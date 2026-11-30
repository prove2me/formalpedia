-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeSub.subOfNonNil_of_subquot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:28:59.693131+00:00
-- url     : https://prove2.me/submissions/decbeadc-8f41-416e-9752-0aaac7411533

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SubOfEig
import Definitions.hex_06.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HkMemFixed
import Definitions.hex_1e.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfNonNilpotent
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_8b.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfNonNilpotentVariant
import Theorems.hex_1c.hex_10.Thm_GlobalTheory_CompanionTheory_HeckeSub_exists_iterate_eq_zero_of_subquot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SmGL GlobalTheory.PRep PositivityTheory.Rg.BcN.F2
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeSub
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.HeckeSub
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ι : Type) [Fintype ι] [DecidableEq ι], SubOfNonNil' F ι := by
  intro F _ _ _ _ ι _ _ K e hE V _ _ π _ _ U _ _ ρ hρ hfl hkill hnil
  by_contra hns
  obtain ⟨r, hr⟩ := exists_iterate_eq_zero_of_subquot hE π ρ hρ hfl hkill hns ⊤
  obtain ⟨u, hu, hne⟩ := hnil r
  exact hne (hr u trivial hu)
end GlobalTheory.CompanionTheory.HeckeSub
