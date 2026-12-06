-- Prove2me | solution 2 for GlobalTheory.LevelCompare.serSpan_eq_graded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:45:45.802083+00:00
-- url     : https://prove2.me/submissions/7dbb0dd3-6a17-404b-a33c-3ec3997627b1

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GradedSeries
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfSumSmul
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqOfApply
import Definitions.hex_79.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntitoneFiltrationExistsAdaptedLinearIndepSet
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Theorems.hex_c3.hex_e5.Thm_GlobalTheory_LevelCompare_serMul_apply_mem
import Theorems.hex_59.hex_17.Thm_GlobalTheory_LevelCompare_serSpan_le
import Theorems.hex_d7.hex_25.Thm_GlobalTheory_LevelCompare_serSpan_closed
import Theorems.hex_19.hex_e9.Thm_GlobalTheory_LevelCompare_serSpan_serSpan
import Theorems.hex_65.hex_1e.Thm_GlobalTheory_LevelCompare_spanIsLines_of_graded_onto
import Theorems.hex_27.hex_87.Thm_GlobalTheory_SenLines_SplitFil_gradedSer_eq_range
import Theorems.hex_a3.hex_ce.Thm_GlobalTheory_SenLines_SplitFil_mem_serSpan_iff
import Theorems.hex_d8.hex_e6.Thm_GlobalTheory_filtration_adapted_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelCompare
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachTie GlobalTheory.SenLines
variable {L M M' M'' : Type} [Field L] [AddCommGroup M] [Module L M] [AddCommGroup M'] [Module L M']
  [AddCommGroup M''] [Module L M'']
namespace GlobalTheory.LevelCompare
theorem _root_.solution (A : ℤ → Submodule L M) (hA : Antitone A) (hfd : FiniteDimensional L ↥(⨆ a, A a))
    (hsep : ∀ x, (∀ a, x ∈ A a) → x = 0) (S : Set (ℤ → M)) (h1 : ∀ y ∈ S, ∀ k, y k ∈ A (-k))
    (h2 : ∀ k, ∀ w ∈ A (-k), ∃ y ∈ serSpan L S, (∀ j < k, y j ∈ A (-j + 1)) ∧ y k - w ∈ A (-k + 1)) :
    serSpan L S = gradedSer A := by
  obtain ⟨m, d, u, hd, hsp⟩ := GlobalTheory.filtration_adapted_basis A hA hfd hsep
  have h3 : serSpan L S ≤ Submodule.pi Set.univ fun k => A (-k) := serSpan_le fun f y hy _ k _ =>
    serMul_apply_mem f y k _ fun j hj => hA (by omega) (h1 y hy j)
  have h4 := spanIsLines_of_graded_onto (N := ↥(serSpan L S)) Subtype.val u d hd A hsp
    (fun x k => h3 x.2 k trivial) fun k w hw => by
      obtain ⟨y, hy, h⟩ := h2 k w hw
      exact ⟨⟨y, hy⟩, h⟩
  rw [← serSpan_serSpan, ← Subtype.range_coe (s := (serSpan L S : Set (ℤ → M))),
    SplitFil.gradedSer_eq_range u d A hsp]
  ext y
  refine (SplitFil.mem_serSpan_iff _ (fun x => (serSpan_closed x.2).1) y).trans ((h4 y).trans ?_)
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
end GlobalTheory.LevelCompare
