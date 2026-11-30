-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.fockR_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:38:19.14484+00:00
-- url     : https://prove2.me/submissions/7dbf22da-9c36-4270-82cc-5b1a6c3a2bfc

import Definitions.hex_f4.hex_ad.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_InterpolationHolds
import Definitions.hex_1f.hex_05.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FockRSmulLeft
import Theorems.hex_d0.hex_bf.Thm_Formalism_L2_G_Model_TS_fockR_smul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.MainNotions.G
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution {σ R : Type} [CommRing R] (g : MvPolynomial σ R) : fockR 0 g = 0 := by
  have := fockR_smul_left (0 : R) (0 : MvPolynomial σ R) g
  rwa [zero_smul, zero_mul] at this
end Formalism.L2.PairingIndexBounds.Ent
