-- Prove2me | solution 1 for GroundTheory.PAdicHodge.irreducible_tBdR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:19:14.918902+00:00
-- url     : https://prove2.me/submissions/c5286bf1-2fab-4b17-a336-35abad7d602f

import Mathlib
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_ae.hex_20.Def_GroundTheory_PAdicHodge_BdRSeries
import Definitions.hex_67.hex_80.Def_GroundTheory_PAdicHodge_BdRLattice
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_63.hex_d7.Def_GroundTheory_PAdicHodge_AInfXi
import Definitions.hex_fd.hex_39.Def_GroundTheory_PAdicHodge_TateCpTwist
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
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
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger ℂ_[p]) p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)
namespace GroundTheory.PAdicHodge
theorem _root_.solution : Irreducible (tBdR p) := by
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 maximalIdeal_eq_span_tBdR
end GroundTheory.PAdicHodge
