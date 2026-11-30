-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitTwo.t2Space_finiteAdeleRing_cmField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:05:35.150324+00:00
-- url     : https://prove2.me/submissions/a1e26ce2-5080-4482-a374-c872f09af1f3

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_47.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceFiniteAdeleRingCmField
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitTwo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (v₁ v₂ : InfinitePlace E)
variable {v₁ v₂}
namespace GlobalTheory.CompanionTheory.SplitTwo
theorem _root_.solution : T2Space (Af E) := by
  haveI : T2Space (InfiniteAdeleRing E × Af E) := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField E
  have hinj : Function.Injective (fun x : Af E => ((0, x) : InfiniteAdeleRing E × Af E)) :=
    fun a b h => (Prod.ext_iff.1 h).2
  exact T2Space.of_injective_continuous hinj (continuous_const.prodMk continuous_id)
end GlobalTheory.CompanionTheory.SplitTwo
