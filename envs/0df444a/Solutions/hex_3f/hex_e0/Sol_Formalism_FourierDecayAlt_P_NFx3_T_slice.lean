-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.T_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:37:20.163072+00:00
-- url     : https://prove2.me/submissions/72cd2468-2588-4d41-893b-7c66e1f0076b

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_73.hex_43.Thm_Formalism_FourierDecayAlt_P_NFx3_ll_fsum
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_9b.hex_ba.Thm_Formalism_FourierDecayAlt_P_Qx2_ll_tL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
variable (Xo : ActualOps k r z z' π π')
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution (Y0 : ℂ) {ι : Type*} [Fintype ι] (x : ι → ℂ) {c : Fin r → ℂ} (hc : c ∈ OmX r)
    (dec : ι → Mx k r → (Wq →L[ℂ] Wp))
    (hsm : ∀ σ, SmoothLev k r (Fin.last r) (Qx5.Dp k r z z') (dec σ))
    (hev : ∀ σ, ∀ g ∈ Glev k r (Fin.last r) ∩ Qx5.Dp k r z z',
      tL k r z z' (Fin.last r) Y0 1 1 (dec σ) g = ((GGl k r z z' g : ℂ) * x σ) • dec σ g)
    (Ψ : RadSp k r z z' π π') (a : ι → ℂ)
    (hΨ : ∀ g ∈ Glev k r (Fin.last r) ∩ Qx5.Dp k r z z', (Ψ : Fn k r (Wq →L[ℂ] Wp)) c g = ∑ σ, a σ • dec σ g)
    {g : Mx k r} (hg : g ∈ Glev k r (Fin.last r) ∩ Qx5.Dp k r z z') :
    (((Xo.fn 5 * Xo.t Y0 1 1) Ψ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g =
      ∑ σ, (x σ * a σ) • dec σ g := by
  have hG : ((GGl k r z z' g : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hg.2.ne'
  rw [Module.End.mul_apply, NFx1.APL.fn_coe]
  show fnVal k r z z' 5 g • ((Xo.t Y0 1 1 Ψ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g = _
  rw [Xo.t_apply Y0 1 1 Ψ (c, g) ⟨hc, hg.1, hg.2⟩]
  have hll := Qx2.ll_tL (E := Wq →L[ℂ] Wp) (i := Fin.last r) (Qx5.Dp_open k r z z') z z' Y0 1 1
  rw [hll.loc _ (fun y => ∑ σ, a σ • dec σ y) (fun y hy => hΨ y hy) g hg, ll_fsum hll _ a dec hsm hg]
  simp only [hev _ g hg, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [show fnVal k r z z' 5 g = ((GGl k r z z' g : ℂ))⁻¹ from rfl]
  field_simp
end Formalism.FourierDecayAlt.P.NFx3
