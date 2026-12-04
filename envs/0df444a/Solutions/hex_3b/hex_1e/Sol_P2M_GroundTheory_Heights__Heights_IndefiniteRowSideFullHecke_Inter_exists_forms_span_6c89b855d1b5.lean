-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_exists_forms_span_6c89b855d1b5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:32:28.377996+00:00
-- url     : https://prove2.me/submissions/40d08f26-016a-4a43-ad39-36c0eb4a8594

import Mathlib
import Definitions.hex_21.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StResExists
import Definitions.hex_24.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_JacMinorC
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_77.hex_46.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_SchemeRes
import Definitions.hex_34.hex_e9.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChart
import Definitions.hex_f3.hex_da.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjLogResCOfCR
import Definitions.hex_a7.hex_3a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IfaceInh
import Definitions.hex_3f.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PResExists
import Theorems.hex_f1.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiHomogIdeal_iff_08bad36ad538
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing)
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
theorem _root_.solution {P : Ideal (MRing ι ℂ)} (hP : NumbersDVR.IsMultiHomogIdeal P) :
    ∃ (t : ℕ) (G : Fin t → MRing ι ℂ), (∀ i, ∃ a, ReciprocityTheory.AnForm.R.IsMultiHomog (G i) a) ∧
      Ideal.span (Set.range G) = P := by
  classical
  obtain ⟨S, hS, hPS⟩ := (Bridge.isMultiHomogIdeal_iff P).mp hP
  obtain ⟨T, hTS, hT⟩ : ∃ T : Finset (MRing ι ℂ), (T : Set (MRing ι ℂ)) ⊆ S ∧
      Ideal.span S = Ideal.span (T : Set (MRing ι ℂ)) := by
    have hfg : (Ideal.span S).FG := by
      rw [← hPS]
      exact IsNoetherian.noetherian P
    exact (Submodule.fg_span_iff_fg_span_finset_subset S).mp hfg
  refine ⟨T.card, fun i => (T.equivFin.symm i).1, fun i => hS _ (hTS (T.equivFin.symm i).2), ?_⟩
  have hrange : Set.range (fun i => (T.equivFin.symm i).1) = (T : Set (MRing ι ℂ)) := by
    ext f
    constructor
    · rintro ⟨i, rfl⟩
      exact (T.equivFin.symm i).2
    · intro hf
      exact ⟨T.equivFin ⟨f, hf⟩, by simp⟩
  rw [hrange, ← hT, hPS]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
