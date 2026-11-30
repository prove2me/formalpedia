-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FSInv_Parseval_proof_7870fd4f335f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:44:07.012368+00:00
-- url     : https://prove2.me/submissions/8d592d4b-786f-4701-8baa-b039fdb0b2ef

import Mathlib
import Definitions.hex_f2.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_Statements
import Definitions.hex_d9.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PParseval
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_99.hex_96.Thm_P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_monomial_sq_7a2fb9819e8f
import Theorems.hex_e6.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_sq_eq_22e2f98c6221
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
open scoped ComplexConjugate
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.FSInv
open CP
namespace GroundTheory.Heights₂.Heights.FSInv
namespace Parseval
theorem _root_.solution (hO : Orth.Statement) (hS : Sesq.Statement) (hI : InnerSelf.Statement) :
    Parseval.Statement := by
  intro N n P hP
  have hdeg : ∀ a ∈ P.support, a.degree = n := fun a ha =>
    (IsHomogeneous.degree_eq_sum_deg_support ((mem_homogeneousSubmodule _ _).mp hP) ha).symm
  have hmem : ∀ a ∈ P.support, monomial a (1 : ℂ) ∈ H0 N n := fun a ha =>
    (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial _ (hdeg a ha))
  have hsum : ∀ s ⊆ P.support, (∑ b ∈ s, P.coeff b • monomial b (1 : ℂ)) ∈ H0 N n := fun s hs =>
    Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (hmem b (hs hb))

  have hright : ∀ R ∈ H0 N n, ∀ s ⊆ P.support,
      l2Inner (N := N) n R (∑ b ∈ s, P.coeff b • monomial b (1 : ℂ)) =
        ∑ b ∈ s, P.coeff b * l2Inner n R (monomial b 1) := by
    intro R hR s
    induction s using Finset.induction_on with
    | empty => intro _; simp [l2Inner, fsPair]
    | insert b s hb ih =>
      intro hs
      have hs' : s ⊆ P.support := (Finset.subset_insert _ _).trans hs
      rw [Finset.sum_insert hb, Finset.sum_insert hb, add_comm,
        (hS N n _ _ R (hsum s hs') (hmem b (hs (Finset.mem_insert_self _ _))) hR _).2.1,
        ih hs', add_comm]

  have hleft : ∀ R ∈ H0 N n, ∀ s ⊆ P.support,
      l2Inner (N := N) n (∑ b ∈ s, P.coeff b • monomial b (1 : ℂ)) R =
        ∑ b ∈ s, conj (P.coeff b) * l2Inner n (monomial b 1) R := by
    intro R hR s
    induction s using Finset.induction_on with
    | empty => intro _; simp [l2Inner, fsPair]
    | insert b s hb ih =>
      intro hs
      have hs' : s ⊆ P.support := (Finset.subset_insert _ _).trans hs
      rw [Finset.sum_insert hb, Finset.sum_insert hb, add_comm,
        (hS N n _ _ R (hsum s hs') (hmem b (hs (Finset.mem_insert_self _ _))) hR _).1,
        ih hs', add_comm]
  have hPs : P = ∑ a ∈ P.support, P.coeff a • monomial a (1 : ℂ) := by
    conv_lhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hdiag : ∀ a ∈ P.support, l2Inner (N := N) n (monomial a (1 : ℂ)) (monomial a 1) =
      (((∏ i, ((a i).factorial : ℝ)) * N.factorial / (n + N).factorial : ℝ) : ℂ) := by
    intro a ha
    rw [hI, ← fubiniStudy_l2Norm_sq_eq, ← hdeg a ha, fubiniStudy_l2Norm_monomial_sq]
  have key : l2Inner (N := N) n P P = ∑ a ∈ P.support, conj (P.coeff a) * P.coeff a *
      (((∏ i, ((a i).factorial : ℝ)) * N.factorial / (n + N).factorial : ℝ) : ℂ) := by
    conv_lhs => rw [hPs]
    rw [hleft _ (hsum _ subset_rfl) _ subset_rfl]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hright _ (hmem a ha) _ subset_rfl, Finset.mul_sum,
      Finset.sum_eq_single a, hdiag a ha, mul_assoc]
    · intro b hb hba
      have h0 : l2Inner (N := N) n (monomial a (1 : ℂ)) (monomial b 1) = 0 := by
        rw [← hdeg a ha]
        exact hO N a b (Ne.symm hba) (by rw [hdeg a ha, hdeg b hb])
      rw [h0, mul_zero, mul_zero]
    · intro ha'; exact absurd ha ha'
  rw [fubiniStudy_l2Norm_sq_eq]
  apply Complex.ofReal_injective
  rw [← hI N n P, key]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.conj_mul']
end Parseval
end GroundTheory.Heights₂.Heights.FSInv
