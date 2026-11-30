-- Prove2me | solution 1 for GlobalTheory.ClassCount.exists_bounded_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:57:45.011004+00:00
-- url     : https://prove2.me/submissions/b76b6aef-7898-4725-b869-df097c7721c0

import Mathlib
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
import Definitions.hex_91.hex_45.Def_ReciprocityTheory_SemistableReduction_LatTest
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_52.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetSelfDualClassesHerm
import Theorems.hex_7f.hex_cb.Thm_GlobalTheory_ClassCount_finrank_le_sum_hq
import Theorems.hex_f9.hex_5b.Thm_GlobalTheory_ClassCount_norm_h_le
import Theorems.hex_17.hex_8a.Thm_GlobalTheory_ClassCount_two_mul_hq_le
import Theorems.hex_fe.hex_d5.Thm_GlobalTheory_ClassCount_exists_short_basis
import Theorems.hex_99.hex_25.Thm_GlobalTheory_ClassCount_fdeg_pos
import Theorems.hex_f5.hex_3c.Thm_GlobalTheory_BoundedBasis_finrank_eq_two_mul_fdeg
import Theorems.hex_3a.hex_fc.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_semiPoint
import Theorems.hex_0e.hex_97.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_detG_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Module Submodule ReciprocityTheory.MultiplicativeHeights ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD (herm cc fdeg dE)
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open GlobalTheory.ClassCount
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {r : ℕ}
namespace GlobalTheory.ClassCount
theorem _root_.solution {S : HermForm K r} {L : Submodule (𝓞 K) (Fin r → K)}
    (hL : IsLattice L) (hsd : IsSelfDual S L) :
    ∃ v : Fin r → Fin r → K, (∀ i, v i ∈ L) ∧ LinearIndependent K v ∧
      ∀ (σ : K →+* ℂ) (i k : Fin r), ‖σ (S.h (v i) (v k))‖ ≤
        (2 * fdeg K * r : ℝ) ^ 4 * dE K ^ 2 / (4 * fdeg K) := by
  obtain ⟨M, hM⟩ := Closed.semiPoint K r S L hL hsd
  obtain ⟨v, hv, hli, hle⟩ := exists_short_basis hL hsd M (ε := fdeg K)
    (by exact_mod_cast fdeg_pos) fun v hv hv0 => by
      have h := finrank_le_sum_hq M.posDef hM hv hv0
      rw [BoundedBasis.finrank_eq_two_mul_fdeg] at h
      push_cast at h
      linarith
  refine ⟨v, hv, hli, fun σ i k => ?_⟩
  have h1 := norm_h_le (SemiPt.detG_ne_zero S L hL hsd) M σ (v i) (v k)
  linarith [two_mul_hq_le M σ (v i), two_mul_hq_le M σ (v k), hle i, hle k]
end GlobalTheory.ClassCount
