-- Prove2me | solution 2 for GlobalTheory.RatWeilOp.funLeft_schr_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:44:52.220148+00:00
-- url     : https://prove2.me/submissions/0e313008-8b87-4c1c-8359-3db215eefa06

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_3a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasRationalWeilOperatorLeviBlock
import Theorems.hex_79.hex_a7.Thm_GlobalTheory_RatWeilOp_levi_map
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_RatWeilOp_schr_mulVec_transpose
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a1.hex_34.Thm_GlobalTheory_RatWeilOp_act_fromBlocks
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
open GlobalTheory GlobalTheory.RatWeilOp
variable {κ : Type} [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.RatWeilOp
theorem _root_.solution {F R : Type} [Field F] [CommRing R] [Algebra F R] [Invertible (2 : R)] (ψ : AddChar R ℂ)
    {g h : Matrix κ κ F} (hg : gᵀ * h = 1) (w : (κ → R) × (κ → R)) (Φ : (κ → R) → ℂ) :
    LinearMap.funLeft ℂ ℂ (fun x : κ → R => hᵀ.map (algebraMap F R) *ᵥ x) (schr ψ w Φ) =
      schr ψ (act ((Matrix.fromBlocks g 0 0 h).map (algebraMap F R)) w)
        (LinearMap.funLeft ℂ ℂ (fun x : κ → R => hᵀ.map (algebraMap F R) *ᵥ x) Φ) := by
  funext x
  rw [Matrix.fromBlocks_map, act_fromBlocks, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec, Matrix.zero_mulVec,
    add_zero, zero_add, LinearMap.funLeft_apply, Matrix.transpose_map]
  exact schr_mulVec_transpose ψ (levi_map (algebraMap F R) hg) w Φ x
end GlobalTheory.RatWeilOp
