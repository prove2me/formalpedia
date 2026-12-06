-- Prove2me | solution 3 for GlobalTheory.ThK.Dbl.St.cartan_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T05:39:14.340257+00:00
-- url     : https://prove2.me/submissions/b9a8bce5-73c4-4e60-8436-4cbeda6f0824

import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_ca.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactOfUnits
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_18.hex_16.Thm_PositivityTheory_ThKG_Tow_Stab_cartan_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.St
open PositivityTheory.ThKG.Tow
open scoped TensorProduct Matrix Pointwise RestrictedProduct
open NumberField IsDedekindDomain Topology Filter GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution {n : ℕ} {M θ : Matrix (Fin n) (Fin n) ℂ} (h : IsCartan M θ) :
    ∃ R : ℝ, ∀ A : Matrix (Fin n) (Fin n) ℂ, Aᵀ * M * A.map star = M → Commute A θ → ∀ i j, ‖A i j‖ ≤ R := by
  first
  | exact (PositivityTheory.ThKG.Tow.Stab.cartan_bound h)
  | (intros; exact (PositivityTheory.ThKG.Tow.Stab.cartan_bound h))
  | (apply PositivityTheory.ThKG.Tow.Stab.cartan_bound <;> first | assumption | infer_instance)
