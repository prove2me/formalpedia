-- Prove2me | Definitions.hex_0e.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCovering_NCovAd
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCovering_NCovAd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-24T13:29:58.21468+00:00
-- url     : https://prove2.me/theorems/0ec25153-dd82-416a-9f1d-7f468d62061a
-- title:
--   NCov Ad
-- statement:
--   Definitions and structural lemmas for NCov Ad, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CompactCovering/NCovAd.lean

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_17.hex_ac.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IntAdCpctOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Metric
namespace Formalism.L2.SG.Pf.RescaleCore.NCov
def AdCocpt : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ C : Set (AF F), IsCompact C ∧ ∀ a : AF F, ∃ x : F, a - algebraMap F (AF F) x ∈ C
namespace AdCocptW
variable {F : Type} [Field F] [NumberField F]
end AdCocptW
end Formalism.L2.SG.Pf.RescaleCore.NCov


