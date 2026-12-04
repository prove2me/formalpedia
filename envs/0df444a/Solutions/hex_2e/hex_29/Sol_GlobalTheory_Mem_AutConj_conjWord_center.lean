-- Prove2me | solution 1 for GlobalTheory.Mem.AutConj.conjWord_center
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:20:52.209019+00:00
-- url     : https://prove2.me/submissions/f48bb949-da91-4b29-bc4f-c2eee00fb6c3

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_72.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionStar
import Theorems.hex_74.hex_33.Thm_GlobalTheory_Mem_AutConj_exists_conj
import Theorems.hex_95.hex_b4.Thm_GlobalTheory_Mem_AutConj_conjWord_conjWord
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e5.hex_66.Thm_GlobalTheory_T_enveloping_map_surjective
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.AutConj
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.SmoothForms
variable {D : D7} {θ : InfF D} {V : HSp D}
namespace GlobalTheory.Mem.AutConj
theorem _root_.solution (τ : D.what₂.Tau) {w : List (LieAt V τ) →₀ ℂ}
    (hw : envOf V τ w ∈ Subalgebra.center ℂ (EnvAt V τ)) :
    envOf V τ (conjWord w) ∈ Subalgebra.center ℂ (EnvAt V τ) := by
  obtain ⟨π, h1, h2⟩ := exists_conj (LieAt V τ)
  have key : ∀ w : List (LieAt V τ) →₀ ℂ, envOf V τ (conjWord w) = π (envOf V τ w) := fun w => by
    rw [envOf, envOf, conjWord, Finsupp.sum_mapRange_index (fun _ => by rw [zero_smul]), map_finsuppSum]
    refine Finsupp.sum_congr fun l _ => ?_
    rw [h1, map_list_prod, List.map_map]
    congr 2
    exact List.map_congr_left fun X _ => (h2 X).symm
  rw [Subalgebra.mem_center_iff] at hw ⊢
  intro u
  obtain ⟨w', rfl⟩ := GlobalTheory.T.enveloping_map_surjective D V τ u
  rw [← conjWord_conjWord w', key (conjWord w'), key w, ← map_mul, ← map_mul, hw]
end GlobalTheory.Mem.AutConj
