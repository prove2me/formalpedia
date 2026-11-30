-- Prove2me | Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
-- name    : GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T05:30:14.133699+00:00
-- url     : https://prove2.me/theorems/d098fe0b-c851-47c7-9ef3-474dee6484ba
-- title:
--   Theta BDe Rham Plus Field Cyclo Unit Bd RZpow
-- statement:
--   Definitions and structural lemmas for Theta BDe Rham Plus Field Cyclo Unit Bd RZpow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ThetaBDeRhamPlusFieldCycloUnitBdRZpow.lean

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_9c.hex_11.Def_GroundTheory_PAdicHodge_BdRField
import Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open Ideal IsLocalRing
namespace GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
section Galois
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
def cycloUnitBdR (σ : Gal(PadicAlgCl p/L)) : 𝔹ˣ :=
  Units.map ((algebraMap ℚ_[p] 𝔹).toMonoidHom.comp PadicInt.Coe.ringHom.toMonoidHom) (cycloChar L σ)
end Galois
end GroundTheory.PAdicHodge


