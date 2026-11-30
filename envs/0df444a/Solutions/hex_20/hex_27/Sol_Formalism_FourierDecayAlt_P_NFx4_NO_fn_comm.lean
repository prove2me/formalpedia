-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.fn_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:43:57.648923+00:00
-- url     : https://prove2.me/submissions/da5c4d35-e680-4cd3-89e7-7adeb14e30ef

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {π : Q.Mx k r → (Wp →L[ℂ] Wp)}
    {π' : Q.Mx k r → (Wq →L[ℂ] Wq)}
    (X : Q.ActualOps k r z z' π π') (V : Module.End ℂ (Q.RadSp k r z z' π π')) (g : ℂ → ℂ)
    (hV : NF.IsMulZ V g) (j : Fin 6) : X.fn j * V = V * X.fn j := by
  apply LinearMap.ext
  intro Φ
  apply Subtype.ext
  funext c g0
  show ((X.fn j (V Φ) : Q.RadSp k r z z' π π') : Q.Fn k r (Wq →L[ℂ] Wp)) c g0 =
    ((V (X.fn j Φ) : Q.RadSp k r z z' π π') : Q.Fn k r (Wq →L[ℂ] Wp)) c g0
  by_cases hx : (c, g0) ∈ Q.DomR k r z z'
  · have h1 := X.fn_apply j (V Φ) (c, g0) hx
    have h2 := X.fn_apply j Φ (c, g0) hx
    dsimp only at h1 h2
    rw [h1, hV, hV]
    simp only [NF.mulZ, Set.indicator_of_mem hx]
    rw [h2, smul_comm]
  · have m1 := (X.fn j (V Φ)).2
    have m2 := (V (X.fn j Φ)).2
    rw [m1.1 (c, g0) hx, m2.1 (c, g0) hx]
end Formalism.FourierDecayAlt.P.NFx4.NO
