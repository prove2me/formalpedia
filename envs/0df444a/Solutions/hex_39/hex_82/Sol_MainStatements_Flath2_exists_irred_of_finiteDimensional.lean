-- Prove2me | solution 1 for MainStatements.Flath2.exists_irred_of_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:20:39.326491+00:00
-- url     : https://prove2.me/submissions/e63a8550-103e-4b9a-94d4-fce70cdc395f

import Mathlib
import Definitions.hex_53.hex_7f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_IrredSt
import Definitions.hex_c8.hex_b2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_ExistsIrreducibleSubrepresentationBis
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2a.hex_39.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_completeSpace
import Theorems.hex_84.hex_9d.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_orthogonal
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.PRep (IsAdmissible)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped InnerProductSpace
noncomputable section
open MainStatements MainStatements.Flath2
variable {G : Type} [Group G] [TopologicalSpace G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {ρ : G →* (H →L[ℂ] H)}
namespace MainStatements.Flath2
theorem _root_.solution (hρ : IsUnitaryRep ρ) {W E : Submodule ℂ H} (hW : IsSubrep ρ W)
    (hE : FiniteDimensional ℂ E)
    (hS : ∀ (Y : Submodule ℂ H) [Y.HasOrthogonalProjection], IsSubrep ρ Y → Y ≤ W →
      ∀ x ∈ E, Y.starProjection x ∈ E)
    (hWE : W ⊓ E ≠ ⊥) : ∃ X ≤ W, IsIrredSubrep ρ X := by
  obtain ⟨U, ⟨hU, hUW, hUE⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun U => IsSubrep ρ U ∧ U ≤ W ∧ U ⊓ E ≠ ⊥) (fun U => Module.finrank ℂ ↥(U ⊓ E)) ⟨W, hW, le_rfl, hWE⟩
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUE
  let X := sInf {Y | IsSubrep ρ Y ∧ x ∈ Y}
  have hX : IsSubrep ρ X := ⟨by
    rw [Submodule.coe_sInf]
    exact isClosed_biInter fun Y hY => hY.1.1,
    fun g v hv => Submodule.mem_sInf.2 fun Y hY => hY.1.2 g v (Submodule.mem_sInf.1 hv Y hY)⟩
  have hxX : x ∈ X := Submodule.mem_sInf.2 fun Y hY => hY.2
  have hXU : X ≤ U := sInf_le ⟨hU, hx.1⟩
  refine ⟨X, hXU.trans hUW, hX, (Submodule.ne_bot_iff _).2 ⟨x, hxX, hx0⟩, fun Y hYX hY => ?_⟩
  have := hY.completeSpace
  by_cases hy : Y.starProjection x = 0
  · have : X ≤ Yᗮ := sInf_le ⟨hY.orthogonal hρ, (Submodule.starProjection_apply_eq_zero_iff _).1 hy⟩
    exact .inl (le_bot_iff.1 ((le_inf le_rfl (hYX.trans this)).trans (Submodule.inf_orthogonal_eq_bot _).le))
  · have h1 : Y ⊓ E ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨_, ⟨Y.starProjection_apply_mem x,
      hS Y hY (hYX.trans (hXU.trans hUW)) x hx.2⟩, hy⟩
    have h2 : Y ⊓ E ≤ U ⊓ E := inf_le_inf_right _ (hYX.trans hXU)
    have : FiniteDimensional ℂ ↥(U ⊓ E) := Submodule.finiteDimensional_of_le inf_le_right
    have h3 := Submodule.eq_of_le_of_finrank_le h2
      (hmin ⟨hY, hYX.trans (hXU.trans hUW), h1⟩ (Submodule.finrank_mono h2))
    exact .inr (le_antisymm hYX (sInf_le ⟨hY, (h3 ▸ hx : x ∈ Y ⊓ E).1⟩))
end MainStatements.Flath2
