-- Prove2me | solution 1 for GlobalTheory.SenOperator.spanIsLines_of_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:29:43.359898+00:00
-- url     : https://prove2.me/submissions/ea4878fc-6e4b-4e3e-b80b-81b27be4a30d

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_1a.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Saturated
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GradedSeries
import Definitions.hex_f5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyOfDiagWith
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_28.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapDcrisEqDdRCrystallineUnramifiedStatement
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSpanImageEqCard
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_3f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPtPrimitiveRoot
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_b8.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevelStatement
import Definitions.hex_13.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinesAtOfLatticeAtLevels
import Theorems.hex_f8.hex_bf.Thm_GlobalTheory_SenOperator_serSpan_eq_map
import Theorems.hex_e2.hex_6a.Thm_GlobalTheory_SenOperator_mem_gradedSer_iff
import Theorems.hex_1c.hex_e6.Thm_GlobalTheory_SenLines_SplitFil_spanIsLines_of_graded


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SenOperator
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines GlobalTheory.WachUse TensorProduct
open GlobalTheory.WachTie.MatF
open GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries
variable {F M M' N : Type} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M']
namespace GlobalTheory.SenOperator
theorem _root_.solution (j : M →ₗ[F] M') (ex : N → ℤ → M) (hex : ∀ x, IsLaurent (ex x)) (L : N → ℤ → M')
    (hL : ∀ x k, L x k = j (ex x k)) (G : ℤ → Submodule F M)
    (hG : ∀ f, f ∈ GlobalTheory.NL.latSpan (LL := F) ex ↔ (∃ m : ℤ, ∀ k < m, f k = 0) ∧ ∀ k, f k ∈ G (-k))
    {r : ℕ} (u : Fin r → ℤ) (d : Fin r → M') (hA : ∀ a, (G a).map j = Submodule.span F (d '' {k | a ≤ u k})) :
    SpanIsLines L u d F := by
  classical
  refine SplitFil.spanIsLines_of_graded L u d (fun a => (G a).map j) (fun x => ?_) hA ?_
  · obtain ⟨m, hm⟩ := hex x
    exact ⟨m, fun k hk => by rw [hL, hm k hk, map_zero]⟩
  rw [serSpan_eq_map j ex hex L hL]
  ext y
  rw [mem_gradedSer_iff u d _ hA]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨⟨m, hm⟩, h⟩ := (hG f).1 hf
    exact ⟨⟨m, fun k hk => show j (f k) = 0 by rw [hm k hk, map_zero]⟩, fun k => ⟨f k, h k, rfl⟩⟩
  · rintro ⟨⟨m, hm⟩, h⟩
    choose f hf hfy using h
    refine ⟨fun k => if k < m then 0 else f k, (hG _).2 ⟨⟨m, fun k hk => if_pos hk⟩, fun k => ?_⟩, ?_⟩
    · split_ifs
      · exact zero_mem _
      · exact hf k
    · funext k
      change j (if k < m then 0 else f k) = y k
      split_ifs with hk
      · rw [map_zero, hm k hk]
      · exact hfy k
end GlobalTheory.SenOperator
