-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.tensorFracBCrisToBdR_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:13:01.187104+00:00
-- url     : https://prove2.me/submissions/b0082302-0287-4e40-bc8d-375ebbccbb95

import Mathlib
import Definitions.hex_55.hex_a1.Def_GroundTheory_PAdicHodge_BCrisTensorKAlg
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_6b.hex_91.Def_GroundTheory_PAdicHodge_BCrisTensorK
import Theorems.hex_f7.hex_38.Thm_GroundTheory_PAdicHodge_splits_normalClosure
import Theorems.hex_09.hex_cb.Thm_GroundTheory_PAdicHodge_linearDisjoint_unramified
import Theorems.hex_32.hex_93.Thm_GroundTheory_PAdicHodge_ACris_mem_unramifiedOver_of_mem_fracBCrisOver
import Theorems.hex_12.hex_3a.Thm_GroundTheory_PAdicHodge_injective_lift_of_linearDisjoint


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
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
open GroundTheory.PAdicHodge.ACris
open scoped TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable [FiniteDimensional ℚ_[p] K]
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution : Function.Injective (tensorFracBCrisToBdR K hε hζ) :=
  injective_lift_of_linearDisjoint (algClToBdRFieldMaxUnramified K) (fracBCrisOver K hε hζ)
    (unramifiedOver K) (IntermediateField.normalClosure (maxUnramified p K) K (PadicAlgCl p)) K
    (fun _ hy => mem_unramifiedOver_of_mem_fracBCrisOver K hε hζ hy) (splits_normalClosure K)
    (linearDisjoint_unramified K)
end GroundTheory.PAdicHodge.ACris
