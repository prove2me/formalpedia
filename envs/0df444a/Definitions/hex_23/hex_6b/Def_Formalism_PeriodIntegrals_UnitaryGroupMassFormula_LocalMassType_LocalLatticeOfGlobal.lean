-- Prove2me | Definitions.hex_23.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_LocalLatticeOfGlobal
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_LocalLatticeOfGlobal
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:05:14.98592+00:00
-- url     : https://prove2.me/theorems/236b44cb-e22f-5a15-80c4-1de81197c76e
-- title:
--   Local Lattice Of Global
-- statement:
--   Definitions and structural lemmas for Local Lattice Of Global, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/LocalLatticeOfGlobal.lean

import Definitions.hex_47.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.LocMassTypL
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain
  PI.LocMassTypW
open scoped TensorProduct
section Rat
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] {n : ℕ}
end Rat
end PI.LocMassTypL


