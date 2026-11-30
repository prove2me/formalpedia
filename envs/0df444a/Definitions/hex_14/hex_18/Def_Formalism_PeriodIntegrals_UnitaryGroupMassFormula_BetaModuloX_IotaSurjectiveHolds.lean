-- Prove2me | Definitions.hex_14.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_IotaSurjectiveHolds
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_IotaSurjectiveHolds
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T07:34:10.436542+00:00
-- url     : https://prove2.me/theorems/14184240-5bd1-4c1a-bc7b-50ac66e2b4a6
-- title:
--   Iota Surjective Holds
-- statement:
--   Definitions and structural lemmas for Iota Surjective Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/IotaSurjectiveHolds.lean

import Mathlib
import Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_8e.hex_d1.Def_Lemmata_GeneralBFactThirdSide_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef IsDedekindDomain
namespace PI.UnitaryGroupMassFormula.BetaModX.Iota
section Copied
variable {E : Type} [Field E] [NumberField E] {V : Type} [AddCommGroup V] [Module E V]
  [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
variable [StarRing E]
end Copied
section Loc
variable {E : Type} [Field E] [NumberField E]
end Loc
section Main
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
end Main
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end D7
end PI.UnitaryGroupMassFormula.BetaModX.Iota


