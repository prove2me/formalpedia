-- Prove2me | solution 1 for GlobalTheory.map_germ_ideal_secIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:48:47.4579+00:00
-- url     : https://prove2.me/submissions/e397e13d-ea75-4103-b17b-0bec380486dd

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_dd.hex_7c.Thm_GlobalTheory_ideal_secIdeal
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_73.Thm_GlobalTheory_IsAmpleLB_exists_affine_le
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map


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
namespace GlobalTheory
theorem _root_.solution (hL : L.IsLB) (s : L.Sec) (W : X.affineOpens) {x : X}
    (hx : x ∈ W.1) (i : L.ι) (hi : x ∈ L.U i) :
    ((secIdeal hL s).ideal W).map (X.presheaf.germ W.1 x hx).hom =
      Ideal.span {X.presheaf.germ _ x hi (s.f i)} := by
  obtain ⟨V, hxV, hV⟩ := EffCartierData.exists_affine_le hi
  rw [← ReciprocityTheory.AnForm.R.ds_stalkId_eq_map _ W x hx, ReciprocityTheory.AnForm.R.ds_stalkId_eq_map _ V x hxV,
    ideal_secIdeal hL s V i hV, Ideal.map_span, Set.image_singleton, Cartier.germ_resG]
end GlobalTheory
