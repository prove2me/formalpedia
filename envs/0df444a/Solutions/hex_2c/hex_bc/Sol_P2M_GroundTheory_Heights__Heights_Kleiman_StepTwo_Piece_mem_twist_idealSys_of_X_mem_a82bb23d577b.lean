-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_mem_twist_idealSys_of_X_mem_a82bb23d577b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:41.669803+00:00
-- url     : https://prove2.me/submissions/6a069185-e9af-4b5e-bbd0-2e4cdab15173

import Mathlib
import Definitions.hex_1d.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StepTwoPieceSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_94.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepTwoPiece
import Theorems.hex_91.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_one_mem_idealMod_15ce2ff38f0a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
open GroundTheory.Heights₂.Heights.Kleiman.StepTwo GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
theorem _root_.solution (F : SubSystem S x Ω) {pp : Ideal (Poly S N)} (I : Chart x)
    {j : Fin (N + 1)} (hj : j ∈ I.1) (hX : (X j : Poly S N) ∈ pp) {q : Ω} (hq : q ∈ F.sub I) :
    q ∈ (F.twist (idealSys x pp)).sub I :=
  Submodule.subset_span ⟨1, one_mem_idealMod I hj hX, q, hq, (one_smul Ω q).symm⟩
end GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
