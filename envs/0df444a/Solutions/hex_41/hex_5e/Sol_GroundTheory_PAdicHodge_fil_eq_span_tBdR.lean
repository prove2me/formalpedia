-- Prove2me | solution 1 for GroundTheory.PAdicHodge.fil_eq_span_tBdR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:19:28.645298+00:00
-- url     : https://prove2.me/submissions/0ed64b1c-79c7-44ce-9768-34963fb354d5

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_9c.hex_11.Def_GroundTheory_PAdicHodge_BdRField
import Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Theorems.hex_ea.hex_86.Thm_GroundTheory_PAdicHodge_maximalIdeal_eq_span_tBdR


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
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge
theorem _root_.solution (i : ℤ) :
    IsPerfectoidField.fil ℂ_[p] p i = Submodule.span 𝔹 {algebraMap 𝔹 𝔹dR (tBdR p) ^ i} :=
  IsPerfectoidField.fil_eq_span maximalIdeal_eq_span_tBdR i
end GroundTheory.PAdicHodge
