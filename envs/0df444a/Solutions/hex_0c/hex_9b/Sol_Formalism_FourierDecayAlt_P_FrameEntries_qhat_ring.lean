-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FrameEntries.qhat_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:28:19.767848+00:00
-- url     : https://prove2.me/submissions/e777bcf3-8d93-4573-9472-839500d1a98a

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_37.hex_5e.Thm_Formalism_FourierDecayAlt_P_transfer_representation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.FrameEntries
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.FrameEntries
theorem _root_.solution (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) {f : Mx k r → E}
    (hf : SmoothLev k r (Fin.last r) D f) (Y : ℂ) {g : Mx k r} (hg : g ∈ Glev k r (Fin.last r) ∩ D) :
    qhat k r z z' Y f g =
      ((tV k r z z' (Fin.last r) D E (Y + 1) 0 0 * tV k r z z' (Fin.last r) D E Y 1 1 -
        tV k r z z' (Fin.last r) D E (Y + 1) 1 0 * tV k r z z' (Fin.last r) D E Y 0 1) (mkV hD f hf)).1 g := by
  have key : ∀ p q p' q' : Fin 2,
      tL k r z z' (Fin.last r) (Y + 1) p q (tL k r z z' (Fin.last r) Y p' q' f) g =
        ((tV k r z z' (Fin.last r) D E (Y + 1) p q * tV k r z z' (Fin.last r) D E Y p' q') (mkV hD f hf)).1 g := by
    intro p q p' q'
    obtain ⟨sm, e⟩ := transfer_representation E k r z z' (Fin.last r) D hD f hf Y p' q'
    rw [(transfer_representation E k r z z' (Fin.last r) D hD _ sm (Y + 1) p q).2 g hg]
    have e2 : mkV hD _ sm = tV k r z z' (Fin.last r) D E Y p' q' (mkV hD f hf) := SV_ext fun x hx => by
      rw [← e x hx]; exact cutF_of_mem hx
    rw [e2]; rfl
  unfold qhat
  rw [key, key]; rfl
end Formalism.FourierDecayAlt.P.FrameEntries
