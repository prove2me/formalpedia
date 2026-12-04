-- Prove2me | solution 1 for GlobalTheory.IsMulBy.injective_app_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:39:00.806246+00:00
-- url     : https://prove2.me/submissions/056e7947-0805-4f90-ac3c-4df5d2006247

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
theorem _root_.solution (H : IsMulBy φ s) (i : L.ι) {V : X.Opens} (h : V ≤ L.U i) :
    Function.Injective (φ.app V) ↔ IsSMulRegular Γ(F, V) (resG X h (s.f i)) := by
  obtain ⟨e, he⟩ := H i V h
  rw [show ⇑(φ.app V) = (resG X h (s.f i) • ·) ∘ e from funext he]
  exact ⟨fun h' => Function.Injective.of_comp_right h' e.surjective, fun h' => h'.comp e.injective⟩
end GlobalTheory.IsMulBy
