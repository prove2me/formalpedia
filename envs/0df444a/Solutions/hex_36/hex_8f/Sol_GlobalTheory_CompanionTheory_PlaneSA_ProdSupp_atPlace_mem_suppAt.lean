-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.ProdSupp.atPlace_mem_suppAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:16:06.084157+00:00
-- url     : https://prove2.me/submissions/28854344-92d6-4dd8-9c40-f982cfd3adfe

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_77.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportProductOverPlaces
import Theorems.hex_ae.hex_cb.Thm_GlobalTheory_CompanionTheory_PlaneSA_ProdSupp_qmap_atPlace_same
import Theorems.hex_d5.hex_4b.Thm_GlobalTheory_CompanionTheory_PlaneSA_ProdSupp_qmap_atPlace_ne
import Theorems.hex_65.hex_7d.Thm_GlobalTheory_CompanionTheory_PlaneSA_adele_ext
import Theorems.hex_2a.hex_00.Thm_GlobalTheory_CompanionTheory_PlaneSA_qn_one
import Theorems.hex_d3.hex_ac.Thm_GlobalTheory_CompanionTheory_PlaneSA_qn_qmap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.ProdSupp
variable {F : Type} [Field F] [NumberField F] {d β : F}
namespace GlobalTheory.CompanionTheory.PlaneSA.ProdSupp
theorem _root_.solution (u : Pl F) {y : Q d β (Kp u)} (hy : qn y = 1) :
    atPlace u y ∈ SuppAt d β {u} := by
  refine ⟨adele_ext fun u' => ?_, fun u' hu' => qmap_atPlace_ne hu' y⟩
  rw [← qn_qmap, map_one]
  by_cases h : u' = u
  · subst h
    rw [qmap_atPlace_same, hy]
  · rw [qmap_atPlace_ne h, qn_one]
end GlobalTheory.CompanionTheory.PlaneSA.ProdSupp
