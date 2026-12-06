-- Prove2me | solution 1 for PositivityTheory.RL.Up.IsD.comm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:37:15.157251+00:00
-- url     : https://prove2.me/submissions/5106cd74-977f-495d-96f4-63a5bf619076

import Mathlib
import Definitions.hex_00.hex_dc.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieE
import Definitions.hex_f4.hex_2c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieF
import Definitions.hex_51.hex_66.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieG
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_RealWeil_dRho_comm
import Theorems.hex_0f.hex_46.Thm_P2M_PositivityTheory_RL_Up_Co_P_P__2872dc9b8b95
import Theorems.hex_f0.hex_e9.Thm_PositivityTheory_RL_Up_IsD_P
import Theorems.hex_cc.hex_1b.Thm_PositivityTheory_RL_Up_exists_co
import Theorems.hex_73.hex_b6.Thm_PositivityTheory_RL_Up_sympl_e
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical RealInnerProductSpace Real SchwartzMap
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealWeil Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ]
variable {JA : Matrix α α (AE F E)} {JB : Matrix β β (AE F E)} {d : Darboux (symp (R := AF F) (cA σ) (-1) JA JB) κ}
theorem solution {D} (hD : IsD d D) {u v : Matrix α β (AE F E)} (hu : At (evI F) u) (hv : At (evI F) v) (f : SInf F κ) :
    D u (D v f) = D v (D u f) + (2 * π * I * sB σ JA JB u v) • f := by
  obtain ⟨n, ⟨c⟩⟩ := exists_co F κ
  have := congrArg (fun L => c.P (L (c.P' f))) (dRho_comm (c.vec (d.e u)) (c.vec (d.e v)))
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, map_sub, map_smul, hD.P c hu, hD.P c hv, c.P_P', sympl_e] at this
  rw [← this]
  abel
