-- Prove2me | solution 1 for GlobalTheory.T.splitPlace_stdChar_continuous_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:14:02.080284+00:00
-- url     : https://prove2.me/submissions/7fd8ed42-8f24-4c07-9d1c-3e06a8ff0331

import Mathlib
import Definitions.hex_32.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceStdCharContinuousNontrivial
import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_ae.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceStdCharContinuousNontrivialStatement
import Theorems.hex_cf.hex_a6.Thm_GlobalTheory_FinPl_SplitChar_cont_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.FinPl
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : SplitPt D k) (ψ : AddChar (AF D.host.F) ℂ) (χ : AddChar k Circle), p.IsChar ψ χ → IsStdChar D ψ (-1) → Continuous χ ∧ χ ≠ 1 := by
  first | exact @GlobalTheory.FinPl.SplitChar.cont_ne_one | exact GlobalTheory.FinPl.SplitChar.cont_ne_one | (intros; apply GlobalTheory.FinPl.SplitChar.cont_ne_one <;> assumption)
end _root_.GlobalTheory.T
