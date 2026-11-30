-- Prove2me | solution 1 for P2M_LateralTheory_EtaleFoundations_FlipPf_lift_sw__979f52249140
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:38:17.612159+00:00
-- url     : https://prove2.me/submissions/1ea66e73-ca67-4af4-8876-93da13b7a42f

import Definitions.hex_db.hex_67.Def_Development_EtaleCohomology_TateTwists_EtaleComplexPairingFlipExists
import Definitions.hex_4e.hex_33.Def_Development_EtaleCohomology_TateTwists_IsTensorFlip
import Theorems.hex_84.hex_1a.Thm_LateralTheory_EtaleFoundations_FlipPf_lift_sw
import Theorems.hex_eb.hex_b4.Thm_LateralTheory_EtaleFoundations_FlipPf_sw_sw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.FlipPf
open GlobalTheory.EtC
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.FlipPf
theorem _root_.solution {I J K : Cx R} (μ : Pair I J K) (U : Scheme.{0}) (w : ℤ) (x : Tens J I U w) :
    μ.lift U w (sw J I U w x) = (flipPair μ).lift U w x := by
  conv_rhs => rw [← sw_sw J I U w x]
  rw [lift_sw]
end LateralTheory.EtaleFoundations.FlipPf
