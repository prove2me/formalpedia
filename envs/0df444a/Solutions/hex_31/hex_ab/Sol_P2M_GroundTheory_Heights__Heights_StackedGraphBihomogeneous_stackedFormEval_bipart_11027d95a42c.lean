-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_stackedFormEval_bipart_11027d95a42c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:22:46.233272+00:00
-- url     : https://prove2.me/submissions/e3b8c65d-dbe6-4338-ac56-f647954717a8

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_77.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphBihomog
import Theorems.hex_99.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_sum_eq_bideg_0d69beb23098
import Theorems.hex_f4.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_sum_secW_eq_bideg_669ba83d3d84
import Theorems.hex_5c.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_biEval_monomial_673c136091aa
import Theorems.hex_2c.hex_47.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_biEval_eq_zero_38420d026824
import Theorems.hex_6d.hex_44.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_coeff_C_mul_X_pow_unit_a9e84bbd5119
import Theorems.hex_3c.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_DualEmbeddingBijective_injective_fef0528528f1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type} [Fintype T]
  [DecidableEq T]
namespace GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
theorem _root_.solution (b : Module.Basis T ℤ (dualLattice F))
    (b' : Module.Basis T ℤ (dualLattice F')) {a : T → ℤ}
    (hb : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) {f : MRing (stackedBlocks T)}
    (hf : f ∈ stackedGraph b' a) (p : ℕ × ℕ) : stackedFormEval b b' (bipart f p) = 0 := by
  apply IsFractionRing.injective (MvPolynomial (Fin i) K) (ProjField K i)
  rw [map_zero]
  change formEvalFrac b b' (bipart f p) = 0
  have h0 := biEval_eq_zero b b' hb hf
  rw [← support_sum_monomial_coeff f, map_sum] at h0
  simp_rw [biEval_monomial] at h0
  have h1 := congrArg (fun q => coeff (Finsupp.single () (p.1 + p.2)) (coeff (Finsupp.single () p.2) q)) h0
  simp only [coeff_sum, coeff_C_mul_X_pow_unit, apply_ite (coeff (Finsupp.single () (p.1 + p.2))),
    coeff_zero] at h1
  rw [← h1, bipart, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [sum_eq_bideg, sum_secW_eq_bideg]
  obtain ⟨d, e⟩ := p
  obtain ⟨d', e'⟩ := bideg m
  by_cases he : e' = e
  · subst he
    simp
  · simp [he]
end GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
