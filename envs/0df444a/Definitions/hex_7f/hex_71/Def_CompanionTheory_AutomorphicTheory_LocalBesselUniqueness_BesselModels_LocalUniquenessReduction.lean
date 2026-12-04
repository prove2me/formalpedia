-- Prove2me | Definitions.hex_7f.hex_71.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_LocalUniquenessReduction
-- name    : CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_LocalUniquenessReduction
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T14:43:03.688593+00:00
-- url     : https://prove2.me/theorems/7f7153e9-cc5a-57e6-bf22-e02c11ec50ec
-- title:
--   Local Uniqueness Reduction
-- statement:
--   Definitions and structural lemmas for Local Uniqueness Reduction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/LocalUniquenessReduction.lean

import Definitions.hex_94.hex_43.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_DoubleCosetBesselBoundOfGap
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUniqGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.WFL Formalism.QuantumDeterminants
open scoped InnerProductSpace ENNReal
open Matrix
namespace Formalism.L2.SG.Pf.WuDec
namespace BM
section Core
variable {k r : ℕ}
end Core
open Classical Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecay
section Main
variable {k r : ℕ}
end Main
def LocUniqStep : Prop :=
  BesselNVGap → CoefWeightedLoc → WlocExists → Formalism.L2.SG.LocWSOf.BesselOfW → CompanionTheory.Lime.BM.UniqGap →
    ∀ (D : Formalism.BasicNotions.D7), Formalism.L2.SG.ConcreteSettingExists.GapHyp D → ∀ (X : HidaSetting D) (u : D.what₂.Word)
      (μS νl : ∀ v, Measure (Formalism.REAL.UJ (X.B.I.ε v))) (C : ℝ≥0∞), QuotWit X u μS νl C →
      ∀ v (W : Formalism.REAL.UJ (X.B.I.ε v) → X.Vloc u v), Continuous W → LocEquivW X u v W → LocReprodW X u v W →
        ∫⁻ y, ‖W y‖ₑ ^ 2 ∂(νl v) ≠ 0 → ∫⁻ y, ‖W y‖ₑ ^ 2 ∂(νl v) ≠ ⊤ → LocConcl X u v (νl v) W
end BM
end Formalism.L2.SG.Pf.WuDec


