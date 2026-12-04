-- Prove2me | solution 1 for GlobalTheory.IsAmpleLB.eventually_exists_mono_cutHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:11:59.142182+00:00
-- url     : https://prove2.me/submissions/634cebf4-b1d1-404e-afb7-09c4a0305049

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_5c.hex_4e.Thm_GlobalTheory_mono_cutHom_iff
import Theorems.hex_af.hex_e2.Thm_GlobalTheory_IsAmpleLB_eventually_exists_finite_subset_nonzeroLocus
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_4d.hex_b3.Thm_GlobalTheory_QCoh_finite_assPoints
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono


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
open CechPic
variable {X : Scheme.{0}} {L M : LB X} [IsLocallyNoetherian X]
namespace GlobalTheory
namespace IsAmpleLB
theorem _root_.solution (h : IsAmpleLB L) (hM : M.IsLB) (F : X.Modules)
    [IsFiniteQC F] : ∀ᶠ n : ℤ in atTop, ∀ (N : LB X) (hN : N.IsLB),
      cls N hN = cls M hM + n • cls L h.isLB → ∃ t : N.Sec, Mono (cutHom F hN t) :=
  have := h.compactSpace
  (h.eventually_exists_finite_subset_nonzeroLocus hM (finite_assPoints F)).mono fun _ hn N hN e =>
    (hn N hN e).imp fun t ht => (mono_cutHom_iff F hN t).2 ht
end IsAmpleLB
end GlobalTheory
