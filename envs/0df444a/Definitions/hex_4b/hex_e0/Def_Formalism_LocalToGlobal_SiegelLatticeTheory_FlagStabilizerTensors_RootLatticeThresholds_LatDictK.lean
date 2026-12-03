-- Prove2me | Definitions.hex_4b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictK
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictK
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T08:26:32.291236+00:00
-- url     : https://prove2.me/theorems/4be0585e-1b8f-517d-9adf-fec99167affd
-- title:
--   Lat Dict K
-- statement:
--   Definitions and structural lemmas for Lat Dict K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LatDictK.lean

import Mathlib
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_ea.hex_c7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_KeyLemmaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
namespace Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace LatDictK
section DictK
variable {D : D7} (X : HidaSetting D)
def vOf (x : Fin X.B.I.n → X.B.I.E) : (VS D).V := ∑ i, X.ιE (x i) • X.bas i
end DictK
end LatDictK
open LatDictK
section DictKMain
variable {D : D7} (X : HidaSetting D)
end DictKMain
namespace LatDictK
section DictK2
variable {D : D7} (X : HidaSetting D)
end DictK2
end LatDictK
section DictKMain2
variable {D : D7} (X : HidaSetting D)
end DictKMain2
namespace LatDictK
section DictK3
variable {D : D7} (X : HidaSetting D)
end DictK3
end LatDictK
section DictKMain3
variable {D : D7} (X : HidaSetting D)
end DictKMain3
end Formalism.L2.SG.Pf


