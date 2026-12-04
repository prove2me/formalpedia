-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Krd.DM.dense_pts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:08:51.545179+00:00
-- url     : https://prove2.me/submissions/068b44d0-47b9-4d82-8847-f248ff43a74f

import Definitions.hex_b1.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DenseC
import Definitions.hex_79.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_RDIota
import Definitions.hex_a1.hex_8d.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneIso
import Definitions.hex_21.hex_05.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_OrthogonalFormMulTranspose
import Theorems.hex_01.hex_91.Thm_PositivityTheory_SiegelWeilFormula_Krd_DM_eps_sq
import Theorems.hex_fd.hex_d4.Thm_PositivityTheory_SiegelWeilFormula_Krd_DM_J_herm
import Theorems.hex_ae.hex_4f.Thm_PositivityTheory_SiegelWeilFormula_Krd_DM_J_sq
import Theorems.hex_e3.hex_26.Thm_PositivityTheory_SiegelWeilFormula_Krd_DM_eps_ne
import Theorems.hex_79.hex_44.Thm_PositivityTheory_SiegelWeilFormula_Krd_DM_eps_star
import Theorems.hex_2a.hex_31.Thm_PositivityTheory_SiegelWeilFormula_Krd_DM_dense_ratS
import Theorems.hex_1a.hex_88.Thm_PositivityTheory_SiegelWeilFormula_Krd_DM_proj_ratS
import Theorems.hex_92.hex_6a.Thm_PositivityTheory_SiegelWeilFormula_Krd_DM_cay_ratS
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_d7.hex_ef.Thm_PositivityTheory_SiegelWeilFormula_Krd_DC_densG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Krd PositivityTheory.SiegelWeilFormula.Krd.DM
open PositivityTheory.SiegelWeilFormula.Krd.DC
variable {n : ℕ}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.Krd.DM
theorem _root_.solution (h : IsCMExt F E σ) (τ : E →+* ℂ) (ε : ℤˣ) {V : Set (M2 n)} (hV : IsOpen V) {h0 : M2 n}
    (h0V : h0 ∈ V) (h0U : InU (Qc n ε)ᵀ h0) :
    ∃ X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E, X.map τ ∈ V ∧ InU (Qc n ε)ᵀ (X.map τ) := by
  obtain ⟨h', hV', ⟨X, rfl⟩, hU⟩ := densG (J_herm ε) (eps_sq ε ℂ) (J_sq ε) (eps_ne ε) (eps_star ε) (dense_ratS h τ)
    (proj_ratS h τ ε) (cay_ratS τ) hV h0V h0U
  exact ⟨X, hV', hU⟩
end PositivityTheory.SiegelWeilFormula.Krd.DM
