-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFRO.mulZ_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:39:43.443604+00:00
-- url     : https://prove2.me/submissions/cafdf3f3-a0f7-49bb-b75d-fefa4bd28acb

import Definitions.hex_99.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmulRApply
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_9e.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NfRadOrder0OfRadRed
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx4
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
  {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.NFRO
theorem _root_.solution {f g : ℂ → ℂ} (h : Set.EqOn f g {ζ | Tz k r z * Tz k r z' < Complex.normSq ζ}) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (Φ : Fn k r E) : mulZ k r z z' f Φ = mulZ k r z z' g Φ := by
  funext c g0
  simp only [mulZ]
  by_cases hx : (c, g0) ∈ DomR k r z z'
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    have h2 : 0 < GGl k r z z' g0 := hx.2.2
    unfold GGl at h2
    show f (zetaL k r z z' (Fin.last r) g0) • Φ c g0 = g (zetaL k r z z' (Fin.last r) g0) • Φ c g0
    rw [h (show Tz k r z * Tz k r z' < Complex.normSq (zetaL k r z z' (Fin.last r) g0) by linarith)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
end Formalism.FourierDecayAlt.P.NFRO
