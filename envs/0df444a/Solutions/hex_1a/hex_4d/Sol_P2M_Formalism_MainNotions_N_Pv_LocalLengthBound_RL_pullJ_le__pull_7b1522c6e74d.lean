-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_RL_pullJ_le__pull_7b1522c6e74d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:20:53.788645+00:00
-- url     : https://prove2.me/submissions/5d0a1735-7e61-4ef2-ba6c-459b58c3dcea

import Mathlib
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_21.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_CmpOfMemX
import Definitions.hex_3e.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_Pi0PowSmulInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.RL
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.RL
theorem _root_.solution (T : LocLat G Qp LL O) (c : ZMod n) :
    Formalism.MainNotions.CrystallineLiftingInputs.pullJ W T c 1 ≤ W.φpull T := by
  unfold Formalism.MainNotions.CrystallineLiftingInputs.pullJ LocWach.φpull
  refine Submodule.span_mono ?_
  rintro _ ⟨y, ⟨hy, -⟩, rfl⟩
  exact ⟨y, hy, by rw [pow_one]⟩
end Formalism.MainNotions.N.Pv.LocalLengthBound.RL
