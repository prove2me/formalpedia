-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx1.TC.cd_rd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:12:30.863069+00:00
-- url     : https://prove2.me/submissions/aae854ae-d72a-40c1-b7d0-4903c2df9c12

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_a6.hex_a1.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_rd_rep
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_b7.hex_5b.Thm_Formalism_FourierDecayAlt_P_Qx2_rd_loc
import Theorems.hex_43.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx3_fam_hasFDerivAt
import Theorems.hex_72.hex_d2.Thm_Formalism_FourierDecayAlt_P_Qx3_lieLev_of
import Theorems.hex_aa.hex_10.Thm_Formalism_FourierDecayAlt_P_Qx3_sf_rdV
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_aa.hex_c6.Thm_Formalism_REAL_withTop_enat_infty_add_one_le_infty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx1 Formalism.FourierDecayAlt.P.NFx1.TC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)}
namespace Formalism.FourierDecayAlt.P.NFx1.TC
theorem _root_.solution {X : Mx k r} (hX : inLieLev k r i X) : CD (E := E) k r i (fun f => RdV X f) := by
  refine ⟨fun U₀ Φ h => Qx3.sf_rdV (Qx3.lieLev_of hX) h, fun D hD f f₂ h x hx => Qx2.rd_loc hD h hx hX, ?_⟩
  intro U₀ hU₀ Φ h x hx hg v
  obtain ⟨U, F, hU, hxU, hF, hΦ⟩ := h x hx hg
  have hF1 := hF.fderiv_of_isOpen (m := ∞) hU withTop_enat_infty_add_one_le_infty
  have hFx := hF.contDiffAt (hU.mem_nhds hxU)
  have hF1d := (hF1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hxU)
  have hL : (fun c' => RdV X (Φ c') x.2) =ᶠ[𝓝 x.1]
      (fun c' => fderiv ℝ F (c', x.2) ((0 : Fin r → ℂ), x.2 * X)) := by
    have hmem : ∀ᶠ c' in 𝓝 x.1, ((c', x.2) : (Fin r → ℂ) × Mx k r) ∈ U :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)
    filter_upwards [hmem] with c' hc'
    exact rd_rep hU hF hΦ hX (y := (c', x.2)) hc' hg
  have hA := (ContinuousLinearMap.apply ℝ E (((0 : Fin r → ℂ), x.2 * X) : (Fin r → ℂ) × Mx k r)).hasFDerivAt.comp
    x hF1d.hasFDerivAt
  have hL2 := HasFDerivAt.comp x.1 (f := fun c' : Fin r → ℂ => ((c', x.2) : (Fin r → ℂ) × Mx k r)) hA
    (hasFDerivAt_prodMk_left x.1 x.2)
  have e1 : fderiv ℝ (fun c' => RdV X (Φ c') x.2) x.1 v =
      fderiv ℝ (fderiv ℝ F) x ((v, 0) : (Fin r → ℂ) × Mx k r) ((0 : Fin r → ℂ), x.2 * X) :=
    (congrArg (fun L => L v) (hL.fderiv_eq.trans hL2.fderiv) :)
  have hH := hF1.clm_apply (contDiffOn_const (c := ((v, 0) : (Fin r → ℂ) × Mx k r)))
  have hrep : ∀ y ∈ U, y.2 ∈ Glev k r i →
      (fun c g => fderiv ℝ (fun c' => Φ c' g) c v) y.1 y.2 = fderiv ℝ F y ((v, 0) : (Fin r → ℂ) × Mx k r) := by
    intro y hy hyG
    show fderiv ℝ (fun c' => Φ c' y.2) y.1 v = _
    rw [(Qx3.fam_hasFDerivAt hU hF hΦ hy hyG).fderiv]
    rfl
  have hR := rd_rep (Φ := fun c g => fderiv ℝ (fun c' => Φ c' g) c v) hU hH hrep hX hxU hg
  have hH1 := (ContinuousLinearMap.apply ℝ E ((v, 0) : (Fin r → ℂ) × Mx k r)).hasFDerivAt.comp
    x hF1d.hasFDerivAt
  have e2 : RdV X (fun g => fderiv ℝ (fun c' => Φ c' g) x.1 v) x.2 =
      fderiv ℝ (fderiv ℝ F) x ((0 : Fin r → ℂ), x.2 * X) ((v, 0) : (Fin r → ℂ) × Mx k r) :=
    hR.trans (congrArg (fun L => L ((0 : Fin r → ℂ), x.2 * X)) hH1.fderiv :)
  have hsym : IsSymmSndFDerivAt ℝ F x := hFx.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  exact e1.trans ((hsym _ _).trans e2.symm)
end Formalism.FourierDecayAlt.P.NFx1.TC
