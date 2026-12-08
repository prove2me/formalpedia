-- Prove2me | solution 3 for GlobalTheory.BlockIdem.bl_21
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:42:31.869695+00:00
-- url     : https://prove2.me/submissions/d2614bbc-f506-4a43-a197-5f2ec2d5f248

import Mathlib
import Definitions.hex_e3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLiftOfMemKO
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_c8.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFixedParahoricBlockVectorOfIdempotent
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.PendOf GlobalTheory.LevelType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BlockIdem
open ValuativeRel Matrix GlobalTheory.StepData
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {r t : ℕ}
theorem solution (g : GL (Fin (r + t)) F) (i : Fin t) (j : Fin r) :
    (bl F r t g).val.toBlocks₂₁ i j = g.val (Fin.natAdd r i) (Fin.castAdd t j) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold val; try unfold g.val; try unfold Fin.natAdd; first | rfl | omega | ring | norm_num | simp_all | grind)
