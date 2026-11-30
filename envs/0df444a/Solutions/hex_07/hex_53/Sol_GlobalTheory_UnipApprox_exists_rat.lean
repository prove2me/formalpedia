-- Prove2me | solution 1 for GlobalTheory.UnipApprox.exists_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:41:44.042252+00:00
-- url     : https://prove2.me/submissions/8cdf5be2-5431-4408-8663-6cc43ca7802c

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
import Theorems.hex_56.hex_ee.Thm_GlobalTheory_UnipApprox_Cond_inv
import Theorems.hex_dd.hex_cb.Thm_GlobalTheory_UnipApprox_Cond_map_iff
import Theorems.hex_bc.hex_57.Thm_GlobalTheory_UnipApprox_adj_adj
import Theorems.hex_3e.hex_0a.Thm_GlobalTheory_UnipApprox_diag_injective
import Theorems.hex_80.hex_ac.Thm_GlobalTheory_UnipApprox_diag_adj
import Theorems.hex_65.hex_e6.Thm_GlobalTheory_UnipApprox_frame_cancel
import Theorems.hex_c6.hex_dd.Thm_GlobalTheory_UnipApprox_toMA_ofMA
import Theorems.hex_74.hex_10.Thm_GlobalTheory_UnipApprox_mem_NA_iff
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix NumberField Topology Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnipApprox
open Formalism.UG
variable (I : AutInst)
variable {I}
namespace GlobalTheory.UnipApprox
theorem _root_.solution {W : Submodule I.E (Fin I.n → I.E)} {e : Matrix (Fin I.n) (Fin I.n) I.E} (he : e * e = e)
    (hW : ∀ x, x ∈ W ↔ e *ᵥ x = x) (γ : (Matrix (Fin I.n) (Fin I.n) I.E)ˣ) (h : Cond (adjE I) e γ.val) :
    ∃ x ∈ I.GFset ∩ I.NA W, toMA I x⁻¹ = diag I γ := by
  have h1 := h.inv (adj_adj (fun a => star_star a) I.J_herm (mul_inv_J I))
  have h2 := (Cond.map_iff (diag I) (diag_injective I) (diag_adj I)).2 h1
  let u : (MA I)ˣ := Units.map (diag I : _ →* MA I) γ⁻¹
  have h4 : adjA I u * u = 1 := h2.1
  have h3 : toMA I (ofMA I u h4) = diag I γ⁻¹.val := toMA_ofMA I u h4
  have h5 : γ⁻¹ ∈ UJ (starRingEnd I.E) I.J := (adj_unitary (mul_inv_J I) _).1 h1.1
  generalize ofMA I u h4 = x at h3
  refine ⟨x, ⟨⟨γ⁻¹, h5, fun v => ?_, congrArg Prod.snd h3⟩, ?_⟩, ?_⟩
  · exact (frame_cancel I v _).symm.trans
      (congrArg (fun m => (I.P v)⁻¹ * m * I.P v) (congrFun (congrArg Prod.fst h3) v))
  · rw [mem_NA_iff he hW, h3]
    exact h2
  · refine left_inv_eq_right_inv (a := toMA I x) (by rw [← map_mul, inv_mul_cancel, map_one]) ?_
    rw [h3, ← map_mul, Units.inv_mul, map_one]
end GlobalTheory.UnipApprox
