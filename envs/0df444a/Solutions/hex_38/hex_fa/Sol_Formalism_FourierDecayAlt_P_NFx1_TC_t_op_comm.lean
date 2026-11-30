-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx1.TC.t_op_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:02:57.095261+00:00
-- url     : https://prove2.me/submissions/7cc2afab-8d1e-4f23-9625-1670a188df9f

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Theorems.hex_5a.hex_1a.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_transfer_operator_fderiv
import Theorems.hex_c4.hex_b8.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_transfer_operator_linear
import Theorems.hex_9d.hex_40.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_tl_smul
import Theorems.hex_56.hex_4c.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_dir_smooth
import Theorems.hex_54.hex_40.Thm_Formalism_FourierDecayAlt_P_Qx3_isOpen_OmX
import Theorems.hex_81.hex_62.Thm_Formalism_FourierDecayAlt_P_Qx5_end_ext
import Theorems.hex_35.hex_73.Thm_Formalism_QuantumDeterminants_isOpen_OmX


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
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
variable (X : ActualOps k r z z' π π')
namespace Formalism.FourierDecayAlt.P.NFx1.TC
theorem _root_.solution (Y : ℂ) (a b : Fin 2) (l : Fin r) (i : Fin 6) :
    X.t Y a b * X.op l i = X.op l i * X.t Y a b := by
  refine APL.end_ext fun Φ => ?_
  funext c g
  show ((X.t Y a b (X.op l i Φ) : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g =
    ((X.op l i (X.t Y a b Φ) : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g
  by_cases hx : (c, g) ∈ DomR k r z z'
  · have et : ∀ Ψ : RadSp k r z z' π π', ((X.t Y a b Ψ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g =
        tL k r z z' (Fin.last r) Y a b ((Ψ : Fn k r (Wq →L[ℂ] Wp)) c) g := fun Ψ => X.t_apply Y a b Ψ (c, g) hx
    have hc : c ∈ OmX r := hx.1
    have hgD : g ∈ Glev k r (Fin.last r) ∩ Qx5.Dp k r z z' := ⟨hx.2.1, hx.2.2⟩
    have hsl := Qx5.slice_smooth Φ.2 hc
    have hev : (fun c' => ((X.t Y a b Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c' g) =ᶠ[𝓝 c]
        (fun c' => tL k r z z' (Fin.last r) Y a b ((Φ : Fn k r (Wq →L[ℂ] Wp)) c') g) := by
      filter_upwards [(Qx3.isOpen_OmX r).mem_nhds hc] with c' hc'
      exact X.t_apply Y a b Φ (c', g) ⟨hc', hx.2⟩
    rw [et, APL.op_coe X l i Φ, APL.op_coe X l i (X.t Y a b Φ)]
    simp only []
    fin_cases i
    · show tL k r z z' (Fin.last r) Y a b (fun g' => pOp l (fun c' => (Φ : Fn k r (Wq →L[ℂ] Wp)) c' g') c) g =
        pOp l (fun c' => ((X.t Y a b Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c' g) c
      have hf : (fun g' => pOp l (fun c' => (Φ : Fn k r (Wq →L[ℂ] Wp)) c' g') c) = fun g' =>
          (c l * (1 / 2)) • fderiv ℝ (fun c' => (Φ : Fn k r (Wq →L[ℂ] Wp)) c' g') c (Pi.single l 1) +
          (-(c l * (1 / 2) * Complex.I)) •
            fderiv ℝ (fun c' => (Φ : Fn k r (Wq →L[ℂ] Wp)) c' g') c (Pi.single l Complex.I) := by
        funext g'
        simp only [pOp, if_pos hc, wirt]
        module
      have hr : pOp l (fun c' => ((X.t Y a b Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c' g) c =
          (c l * (1 / 2)) • fderiv ℝ (fun c' => tL k r z z' (Fin.last r) Y a b ((Φ : Fn k r (Wq →L[ℂ] Wp)) c') g)
            c (Pi.single l 1) +
          (-(c l * (1 / 2) * Complex.I)) • fderiv ℝ
            (fun c' => tL k r z z' (Fin.last r) Y a b ((Φ : Fn k r (Wq →L[ℂ] Wp)) c') g) c (Pi.single l Complex.I) := by
        simp only [pOp, if_pos hc, wirt, hev.fderiv_eq]
        module
      rw [hf, hr, transfer_operator_linear (dir_smooth Φ.2 hc _) (dir_smooth Φ.2 hc _) Y a b _ _ hgD, transfer_operator_fderiv Φ.2 hx, transfer_operator_fderiv Φ.2 hx]
    · show tL k r z z' (Fin.last r) Y a b (fun g' => c l • (Φ : Fn k r (Wq →L[ℂ] Wp)) c g') g =
        c l • ((X.t Y a b Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g
      rw [tl_smul hsl Y a b _ hgD, et]
    · show tL k r z z' (Fin.last r) Y a b (fun g' => (c l)⁻¹ • (Φ : Fn k r (Wq →L[ℂ] Wp)) c g') g =
        (c l)⁻¹ • ((X.t Y a b Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g
      rw [tl_smul hsl Y a b _ hgD, et]
    · show tL k r z z' (Fin.last r) Y a b (fun g' => pbOp l (fun c' => (Φ : Fn k r (Wq →L[ℂ] Wp)) c' g') c) g =
        pbOp l (fun c' => ((X.t Y a b Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c' g) c
      have hf : (fun g' => pbOp l (fun c' => (Φ : Fn k r (Wq →L[ℂ] Wp)) c' g') c) = fun g' =>
          (star (c l) * (1 / 2)) • fderiv ℝ (fun c' => (Φ : Fn k r (Wq →L[ℂ] Wp)) c' g') c (Pi.single l 1) +
          (star (c l) * (1 / 2) * Complex.I) •
            fderiv ℝ (fun c' => (Φ : Fn k r (Wq →L[ℂ] Wp)) c' g') c (Pi.single l Complex.I) := by
        funext g'
        simp only [pbOp, if_pos hc, wirtBar]
        module
      have hr : pbOp l (fun c' => ((X.t Y a b Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c' g) c =
          (star (c l) * (1 / 2)) • fderiv ℝ
            (fun c' => tL k r z z' (Fin.last r) Y a b ((Φ : Fn k r (Wq →L[ℂ] Wp)) c') g) c (Pi.single l 1) +
          (star (c l) * (1 / 2) * Complex.I) • fderiv ℝ
            (fun c' => tL k r z z' (Fin.last r) Y a b ((Φ : Fn k r (Wq →L[ℂ] Wp)) c') g) c (Pi.single l Complex.I) := by
        simp only [pbOp, if_pos hc, wirtBar, hev.fderiv_eq]
        module
      rw [hf, hr, transfer_operator_linear (dir_smooth Φ.2 hc _) (dir_smooth Φ.2 hc _) Y a b _ _ hgD, transfer_operator_fderiv Φ.2 hx, transfer_operator_fderiv Φ.2 hx]
    · show tL k r z z' (Fin.last r) Y a b (fun g' => star (c l) • (Φ : Fn k r (Wq →L[ℂ] Wp)) c g') g =
        star (c l) • ((X.t Y a b Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g
      rw [tl_smul hsl Y a b _ hgD, et]
    · show tL k r z z' (Fin.last r) Y a b (fun g' => (star (c l))⁻¹ • (Φ : Fn k r (Wq →L[ℂ] Wp)) c g') g =
        (star (c l))⁻¹ • ((X.t Y a b Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g
      rw [tl_smul hsl Y a b _ hgD, et]
  · rw [(X.t Y a b (X.op l i Φ)).2.1 (c, g) hx, (X.op l i (X.t Y a b Φ)).2.1 (c, g) hx]
end Formalism.FourierDecayAlt.P.NFx1.TC
