-- Prove2me | solution 1 for GroundTheory.PAdicHodge.EigenWitt.mem_unramifiedRoots_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:58:14.587468+00:00
-- url     : https://prove2.me/submissions/b26f5f40-c5ef-47c9-9488-bedeaf88d9ff

import Mathlib
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_33.hex_82.Def_GroundTheory_PAdicHodge_LocalBridge
import Definitions.hex_28.hex_50.Def_GroundTheory_PAdicHodge_UnramifiedACris
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_b9.hex_42.Def_GroundTheory_LocalFields_WeilGroupDefs
import Definitions.hex_5e.hex_9b.Def_GroundTheory_PAdicHodge_BCrisEigenFrob
import Theorems.hex_87.hex_40.Thm_GroundTheory_PAdicHodge_EigenWitt_natCast_pow_sub_one_ne_zero
import Theorems.hex_f0.hex_7a.Thm_GroundTheory_LocalField_mem_unramifiedRoots_iff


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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.EigenWitt
open Polynomial GroundTheory.LocalField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
open ValuativeRel
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] L]
namespace GroundTheory.PAdicHodge.EigenWitt
theorem _root_.solution {ζ : PadicAlgCl p} {n : ℕ} (hn : 0 < n)
    (hζ : ζ ^ (p ^ n - 1) = 1) : ζ ∈ unramifiedRoots L (PadicAlgCl p) :=
  mem_unramifiedRoots_iff.2 ⟨p ^ n - 1, natCast_pow_sub_one_ne_zero hn, hζ⟩
end GroundTheory.PAdicHodge.EigenWitt
