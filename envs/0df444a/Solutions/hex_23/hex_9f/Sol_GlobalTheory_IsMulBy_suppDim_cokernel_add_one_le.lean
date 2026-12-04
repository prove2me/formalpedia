-- Prove2me | solution 1 for GlobalTheory.IsMulBy.suppDim_cokernel_add_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:43:50.524305+00:00
-- url     : https://prove2.me/submissions/77569fdf-cb48-4f54-80ea-dd4045b91617

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_2c.hex_cb.Thm_GlobalTheory_topologicalKrullDim_add_one_le
import Theorems.hex_62.hex_d2.Thm_GlobalTheory_IsMulBy_mono_iff
import Theorems.hex_68.hex_8e.Thm_GlobalTheory_IsMulBy_support_cokernel
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_95.hex_4f.Thm_GlobalTheory_QCoh_assPoints_subset_support
import Theorems.hex_9f.hex_8d.Thm_GlobalTheory_QCoh_exists_mem_assPoints_specializes
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_QCoh_isClosed_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
open GlobalTheory
variable {X : Scheme.{0}} {L : LB X} {F G : X.Modules}
open GlobalTheory.IsMulBy
variable {φ : G ⟶ F} {s : L.Sec}
namespace GlobalTheory.IsMulBy
theorem _root_.solution [IsLocallyNoetherian X] [IsFiniteQC F] (H : IsMulBy φ s)
    (hL : L.IsLB) [Mono φ] : suppDim (cokernel φ) + 1 ≤ suppDim F := by
  unfold suppDim
  rw [H.support_cokernel hL]
  refine topologicalKrullDim_add_one_le ((isClosed_support F).sdiff (nonzeroLocus s).isOpen)
    (isClosed_support F) fun x hx => ?_
  obtain ⟨y, hy, hyx⟩ := exists_mem_assPoints_specializes hx.1
  exact ⟨y, assPoints_subset_support F hy, fun h => h.2 ((H.mono_iff hL).1 inferInstance hy), hyx⟩
end GlobalTheory.IsMulBy
