-- Prove2me | solution 1 for GlobalTheory.T.realPointGramMinorsAgree_proof
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:22:45.163833+00:00
-- url     : https://prove2.me/submissions/27d14c85-fe7e-4430-a983-519b2325a5a2

import Mathlib
import Definitions.hex_fb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProof
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_6c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProofStatement
import Theorems.hex_72.hex_af.Thm_Formalism_L2_SG_Pf_LTL_Q_fvec
import Theorems.hex_46.hex_49.Thm_Formalism_L2_SG_Pf_LTL_hJ_smul_real
import Theorems.hex_34.hex_e7.Thm_Formalism_L2_SG_Pf_LTL_star_dot_conjT
import Theorems.hex_6f.hex_35.Thm_Formalism_L2_SG_PoincareInHH_Cut_hform_crd
import Theorems.hex_61.hex_f0.Thm_GlobalTheory_TypeAsm_GramPf_det_scaled
import Theorems.hex_44.hex_dc.Thm_GlobalTheory_TypeAsm_GramPf_frameExp_cast
import Theorems.hex_d5.hex_37.Thm_GlobalTheory_TypeAsm_GramPf_frq_fvec
import Theorems.hex_5f.hex_73.Thm_GlobalTheory_TypeAsm_GramPf_gamT_act
import Theorems.hex_32.hex_76.Thm_GlobalTheory_TypeAsm_GramPf_gamT_mem
import Theorems.hex_02.hex_c0.Thm_GlobalTheory_TypeAsm_GramPf_phiV_add
import Theorems.hex_04.hex_66.Thm_GlobalTheory_TypeAsm_GramPf_phiV_herm
import Theorems.hex_4e.hex_3c.Thm_GlobalTheory_TypeAsm_GramPf_phiV_smul
import Theorems.hex_50.hex_1b.Thm_GlobalTheory_TypeAsm_GramPf_phiV_span
import Theorems.hex_23.hex_b7.Thm_GlobalTheory_TypeAsm_GramPf_pl_vOf
import Theorems.hex_ef.hex_81.Thm_P2M_GlobalTheory_TypeAsm_GramPf_rdE_pos__97c8621e15c0
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Prod
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Prod
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Prod
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Prod
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix
open scoped TensorProduct
open Formalism.MainNotions.S
end Formalism.MainNotions.LeviCoordinates
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Prod
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Prod
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.L2.SG.KappaOffDiagonal
namespace GlobalTheory.TypeAsm.GramPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
theorem zhat_gamT (C : Choice X 1) {Y : Full X} {u : D.what₂.Word} (t : GlobalTheory.TypeAsm.GT Y u) (τ : D.what₂.Tau)
    (a b : Fin (D.R.rS + 1)) :
    Formalism.QuantumDeterminants.Zhat D.R.k D.R.rS (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (GlobalTheory.TypeAsm.gamT C t τ) a b =
      ((rhoF D a * rhoF D b : ℝ) : ℂ) * embS D τ (Formalism.MainNotions.S.Zhat (lf D (X.Fu u)).fl (frq X t.rep).fl a b) := by
  obtain ⟨_, hQQi, hH, _⟩ := C.isT τ
  obtain ⟨M, _, hM1, _, hM3⟩ := t.rep.2.1
  have hM1' : uMat (t.pt.1 (vOf X τ)) = (X.B.I.P (vOf X τ))⁻¹ *
      (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ (vOf X τ)) * X.B.I.P (vOf X τ) := hM1 _
  have hM3' : ∀ y, X.crd (t.lin y) = (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) *ᵥ X.crd y := hM3
  have hA : Formalism.QuantumDeterminants.Zhat D.R.k D.R.rS (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (GlobalTheory.TypeAsm.gamT C t τ) a b =
      hJ (X.B.I.ε (vOf X τ)) (C.Q τ *ᵥ Formalism.QuantumDeterminants.fvec D.R.k D.R.rS (zB X (C.Qi τ) u τ) a)
        (uMat (t.pt.1 (vOf X τ)) *ᵥ (C.Q τ *ᵥ Formalism.QuantumDeterminants.fvec D.R.k D.R.rS (zB X (C.Qi τ) u τ) b)) := by
    unfold Formalism.QuantumDeterminants.Zhat Formalism.QuantumDeterminants.herm GlobalTheory.TypeAsm.gamT Formalism.L2.SG.RealObj.trG hJ
    rw [← hH, ← Formalism.L2.SG.Pf.LTL.star_dot_conjT]
    congr 1
    simp only [Matrix.mulVec_mulVec]
    congr 1
    rw [show (C.Q τ)ᴴ * Formalism.REAL.Jm (X.B.I.ε (vOf X τ)) * C.Q τ *
        (C.Qi τ * uMat (t.pt.1 (vOf X τ)) * C.Q τ) =
      (C.Q τ)ᴴ * Formalism.REAL.Jm (X.B.I.ε (vOf X τ)) * (C.Q τ * C.Qi τ) * uMat (t.pt.1 (vOf X τ)) * C.Q τ by
        simp only [Matrix.mul_assoc], hQQi]
    simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hC : ∀ y, uMat (t.pt.1 (vOf X τ)) *ᵥ rv X.B.I (vOf X τ) y =
      rv X.B.I (vOf X τ) ((M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) *ᵥ y) := by
    intro y
    rw [hM1']
    exact Formalism.L2.SG.Pf.rv_mulVec X (vOf X τ) _ y
  rw [hA, Formalism.L2.SG.Pf.LTL.Q_fvec C u τ a, Formalism.L2.SG.Pf.LTL.Q_fvec C u τ b, Matrix.mulVec_smul, hC, ← hM3',
    Formalism.L2.SG.Pf.LTL.hJ_smul_real, Formalism.L2.SG.Pf.hJ_rv, X.φ_eq, pl_vOf, Formalism.L2.SG.PoincareInHH.Cut.hform_crd]
  unfold Formalism.MainNotions.S.Zhat brS
  rw [frq_fvec]
end GlobalTheory.TypeAsm.GramPf
end
end
section
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.L2.SG.KappaOffDiagonal
namespace GlobalTheory.TypeAsm.GramPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
theorem dmin_gamT (C : Choice X 1) {Y : Full X} {u : D.what₂.Word} (t : GlobalTheory.TypeAsm.GT Y u) (τ : D.what₂.Tau)
    (l : Fin (D.R.rS + 1)) :
    Formalism.QuantumDeterminants.Dmin D.R.k D.R.rS (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (GlobalTheory.TypeAsm.gamT C t τ) l.castSucc =
      (∏ i : Fin l.val, ((rhoF D (Fin.castLE (by omega) i) : ℝ) : ℂ)) ^ 2 *
        embS D τ (Formalism.MainNotions.S.Dl (lf D (X.Fu u)).fl (frq X t.rep).fl l.val) := by
  have hZ : Formalism.QuantumDeterminants.Zhat D.R.k D.R.rS (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (GlobalTheory.TypeAsm.gamT C t τ) =
      Matrix.of fun a b => ((rhoF D a : ℝ) : ℂ) * ((rhoF D b : ℝ) : ℂ) *
        embS D τ (Formalism.MainNotions.S.Zhat (lf D (X.Fu u)).fl (frq X t.rep).fl a b) := by
    ext a b
    rw [zhat_gamT, Matrix.of_apply]
    push_cast
    ring
  unfold Formalism.QuantumDeterminants.Dmin Formalism.MainNotions.S.Dl leadMinorE
  rw [dif_pos (by omega), hZ, ← det_scaled]
  rfl
end GlobalTheory.TypeAsm.GramPf
end
end
section
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.L2.SG.KappaOffDiagonal
namespace GlobalTheory.TypeAsm.GramPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
theorem prod_rho (l : ℕ) (hl : l ≤ D.R.rS + 1) :
    ∏ i : Fin l, rhoF D (Fin.castLE hl i) = D.host.rdE ^ (-(frameExp D.R.rS l : ℝ)) := by
  rw [frameExp_cast _ _ hl, ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos (rdE_pos' D)]
  rfl
end GlobalTheory.TypeAsm.GramPf
end
end
section
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.L2.SG.KappaOffDiagonal
namespace GlobalTheory.TypeAsm.GramPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
theorem norm_dmin (l : ℕ) (hl : l ≤ D.R.rS + 1) (x : ℂ) :
    ‖(∏ i : Fin l, ((rhoF D (Fin.castLE hl i) : ℝ) : ℂ)) ^ 2 * x‖ =
      ‖x‖ * D.host.rdE ^ (-(2 * (frameExp D.R.rS l : ℝ))) := by
  rw [← Complex.ofReal_prod, prod_rho l hl, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (rdE_pos' D) _), ← Real.rpow_natCast,
    ← Real.rpow_mul (rdE_pos' D).le, mul_comm ‖x‖]
  congr 2
  push_cast
  ring
end GlobalTheory.TypeAsm.GramPf
end
end
section
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.L2.SG.KappaOffDiagonal
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem gramC_holds : GramC := by
  intro D X Y u C τ
  refine ⟨⟨GramPf.phiV_add C τ, GramPf.phiV_smul C τ, GramPf.phiV_herm C τ, GramPf.phiV_span C τ⟩,
    fun t => ⟨GramPf.gamT_mem C t τ, GramPf.gamT_act C t τ, fun l => ?_⟩⟩
  rw [GramPf.dmin_gamT, GramPf.norm_dmin]
  rfl
end GlobalTheory.TypeAsm
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.TypeAsm.GramC := by
  first | exact @GlobalTheory.TypeAsm.gramC_holds | exact GlobalTheory.TypeAsm.gramC_holds | (intros; apply GlobalTheory.TypeAsm.gramC_holds <;> assumption)
