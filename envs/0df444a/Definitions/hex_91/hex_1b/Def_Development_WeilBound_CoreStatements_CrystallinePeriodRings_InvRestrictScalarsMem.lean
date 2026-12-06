-- Prove2me | Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
-- name    : Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:25:04.588498+00:00
-- url     : https://prove2.me/theorems/911b6746-3e73-58e8-b897-b6b2a1e834c4
-- title:
--   Inv Restrict Scalars Mem
-- statement:
--   Definitions and structural lemmas for Inv Restrict Scalars Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/InvRestrictScalarsMem.lean

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
section Abstract
end Abstract
section Restrict
variable {p : ℕ} [Fact p.Prime] {K L : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
end Restrict
variable {l : ℕ} [Fact l.Prime]
variable (l) in

def invPlusD : ACris.BCrisPlus ℂ_[l] l →+* Per6.BdR l :=
  (algebraMap (Per6.BdRp l) (Per6.BdR l)).comp (ACris.iotaPlus ℂ_[l] l)
end PositivityTheory.LocInh


