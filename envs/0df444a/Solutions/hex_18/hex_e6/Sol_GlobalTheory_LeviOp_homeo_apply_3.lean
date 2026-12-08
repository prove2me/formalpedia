-- Prove2me | solution 3 for GlobalTheory.LeviOp.homeo_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:53:30.631258+00:00
-- url     : https://prove2.me/submissions/b64a54fe-498e-478c-82d8-e69d64075933

import Mathlib
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymp
import Definitions.hex_66.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorForLeviMatrix
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.LeviOp
variable {F : Type} [Field F] {κ : Type} [Fintype κ] [DecidableEq κ]
theorem solution {S : Type} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] (g : F →+* S)
    (A : Matrix κ κ F) (hA : IsUnit A.det) (x : κ → S) : homeo g A hA x = A⁻¹.map g *ᵥ x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold map; first | rfl | simp_all | ring | omega | grind | aesop)
