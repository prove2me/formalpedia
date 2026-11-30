-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ComplexMetric_ProjPointContinuous_proof_37628a54b5d1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:33:38.592423+00:00
-- url     : https://prove2.me/submissions/42c84845-9296-4a63-a1e7-5094984b4c65

import Mathlib
import Definitions.hex_98.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexMetrics_Statements
import Definitions.hex_ec.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_ComplexMetrics_PProjPointContinuous
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_89.Thm_P2M_GroundTheory_Heights__Heights_isClosed_setOf_mem_projPoint_1f3c9bbb2aa3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
open GroundTheory.Heights₂.Heights.ComplexMetric
namespace GroundTheory.Heights₂.Heights.ComplexMetric
namespace ProjPointContinuous
theorem _root_.solution : ProjPointContinuous.Statement.{u} := by
  intro A _ N ρ
  rw [continuous_iff_isClosed]
  intro Z hZ
  let Z' : Set (ProjectiveSpectrum (ProjSpace.grading A N)) := Z
  have hZ' : IsClosed Z' := hZ
  have e : Z' = ProjectiveSpectrum.zeroLocus _
      (ProjectiveSpectrum.vanishingIdeal Z' : Set (MvPolynomial (Fin (N + 1)) A)) := by
    rw [ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure, hZ'.closure_eq]
  have hpre : (projPoint ρ : CP N → projectiveSpace A N) ⁻¹' Z =
      ⋂ d, ⋂ f ∈ {f | f ∈ ProjSpace.grading A N d ∧ f ∈ ProjectiveSpectrum.vanishingIdeal Z'},
        {v : CP N | f ∈ (projPoint ρ v).asHomogeneousIdeal} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq, and_imp]
    change projPoint ρ v ∈ Z' ↔ _
    conv_lhs => rw [e]
    change (ProjectiveSpectrum.vanishingIdeal Z' : Set (MvPolynomial (Fin (N + 1)) A)) ⊆
      (projPoint ρ v).asHomogeneousIdeal ↔ _
    constructor
    · intro h d f _ hf
      exact h hf
    · intro h
      exact ProjScheme.le_of_homogeneous _ _ h
  rw [hpre]
  exact isClosed_iInter fun d => isClosed_biInter fun f hf => isClosed_setOf_mem_projPoint ρ hf.1
end ProjPointContinuous
end GroundTheory.Heights₂.Heights.ComplexMetric
