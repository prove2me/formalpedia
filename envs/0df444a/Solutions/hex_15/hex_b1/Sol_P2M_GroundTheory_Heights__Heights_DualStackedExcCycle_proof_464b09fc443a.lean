-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStackedExcCycle_proof_464b09fc443a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:26:51.207912+00:00
-- url     : https://prove2.me/submissions/9f1907f4-20aa-4962-824e-7e73035641ac

import Mathlib
import Definitions.hex_b6.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcReduced
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_40.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCycle
import Theorems.hex_6f.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_mem_minimalPrimes_of_le_fa53f4581699
import Theorems.hex_3f.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_multAt_eq_toNat_654941957a80
import Theorems.hex_b4.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_locLen_eq_zero_7da75580e35c
import Theorems.hex_5c.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_divCycle_of_mem_09a9945457b6
import Theorems.hex_bb.hex_79.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_divCycle_of_not_mem_e00a1ae04f9c
import Theorems.hex_5c.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_stackedGraph_isPrime_5634e6bd0d4f
import Theorems.hex_4e.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_first_not_mem_80b6272cb803
import Theorems.hex_26.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_second_not_mem_daba3b200f86
import Theorems.hex_be.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_minor_mem_967925d169b5
import Theorems.hex_a8.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_mul_mem_first_bd5f943de0bd
import Theorems.hex_ee.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_mul_mem_second_4fc173169fd9
import Theorems.hex_c7.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_first_mem_base_c5391bf5d4bb
import Theorems.hex_29.hex_8e.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_ne_zero
import Theorems.hex_f6.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_Bridge_multAt_eq_toNat_f8855e745589
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_fe.hex_26.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mem_minimalPrimes_of_mul_mem_ea85bd56ffa1
import Theorems.hex_df.hex_24.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mul_mem_of_mem_sup_22b44c07e7d6
import Theorems.hex_c1.hex_df.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_multAt_eq_of_mul_mem_fe78fe3677c7
import Theorems.hex_f6.hex_81.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_first_not_mem_a0ba743c82da
import Theorems.hex_3a.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_minor_mem_2b64cbc16f0e
import Theorems.hex_81.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_second_not_mem_c52acafa4f4d
import Theorems.hex_62.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_locLen_mul
import Theorems.hex_42.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_locLen_ne_top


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
open StackedExceptionalCycle StackedGraphHorizontal
namespace GroundTheory.Heights₂.Heights
namespace DualStackedExcCycle
theorem _root_.solution (hR : DualStackedExcReduced.Statement) : DualStackedExcCycle.Statement := by
  intro K _ _ i F F' T _ _ b b' a hi hlt hcov hab
  obtain ⟨E, hE, huniq, hmult⟩ := hR K i F F' T b b' a hi hlt hcov hab
  have ha : ∀ t, a t ≠ 0 := by
    intro t h
    apply b.ne_zero t
    apply Subtype.ext
    rw [hab t, h, zero_smul]
    rfl
  have hΓp : (stackedGraph b' a).IsPrime := stackedGraph_isPrime b' a
  have hEp : E.IsPrime := hE.1.1.1
  have hBE : stackedBase b' a ≤ E := hE.1.1.2
  have hΓB : stackedGraph b' a ≤ stackedBase b' a := le_sup_left
  have hnh : ¬ IsHorizontal E := by
    intro hh
    obtain ⟨s, hs⟩ := hE.2 (Sum.inl ())
    rcases hEp.mem_or_mem (hBE (first_mem_base b' a s)) with h2 | h2
    · have h3 : a s ∈ E.comap (C : ℤ →+* MRing (stackedBlocks T)) := h2
      rw [hh] at h3
      exact ha s h3
    · exact hs h2
  have hexc : ∀ (W : Ideal (MRing (stackedBlocks T))) (x : MRing (stackedBlocks T)),
      W ∈ divSupp (stackedGraph b' a) x → stackedBase b' a ≤ W → W = E := by
    intro W x hW hBW
    obtain ⟨j, -⟩ := hW.2 (Sum.inl ())
    exact huniq W ⟨mem_minimalPrimes_of_le hW.1 hΓB hBW (first_mem_base b' a j) (first_not_mem b' (ha j)), hW.2⟩
  refine ⟨E, hE, hnh, fun t => ⟨?_, fun W _ hWE => ?_⟩⟩
  ·
    have hu' : ∃ u : T, graphSecond u ∉ E := hE.2 (Sum.inr ())
    obtain ⟨u, hgu⟩ := hu'
    have hEu : E ∈ (stackedGraph b' a ⊔ Ideal.span {C (a u) * graphFirst u}).minimalPrimes := by
      refine ⟨⟨hEp, sup_le (hΓB.trans hBE) ((Ideal.span_singleton_le_iff_mem _).mpr
        (hBE (first_mem_base b' a u)))⟩, fun Q hQ hQE => ?_⟩
      refine hE.1.2 ⟨hQ.1, sup_le (le_sup_left.trans hQ.2) (Ideal.span_le.mpr ?_)⟩ hQE
      rintro _ ⟨s, rfl⟩
      exact (hQ.1.mem_or_mem (hQ.2 (mul_mem_first b' a s u))).resolve_right fun h => hgu (hQE h)
    have hsupp : ∀ x ∈ E, x ∉ stackedGraph b' a → E ∈ divSupp (stackedGraph b' a) x := fun x hx hxΓ =>
      ⟨mem_minimalPrimes_of_le hEu le_sup_left
        (sup_le (hΓB.trans hBE) ((Ideal.span_singleton_le_iff_mem _).mpr hx))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)) hxΓ, hE.2⟩

    have hcolon : ∀ x ∈ stackedBase b' a,
        graphSecond u * x ∈ stackedGraph b' a ⊔ Ideal.span {C (a u) * graphFirst u} := by
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      rw [mul_add]
      refine Ideal.add_mem _ (Ideal.mem_sup_left ((stackedGraph b' a).mul_mem_left _ hy)) ?_
      clear hx
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨s, rfl⟩ := hx
        rw [mul_comm (graphSecond u)]
        exact mul_mem_first b' a s u
      | zero => rw [mul_zero]; exact Ideal.zero_mem _
      | add x y _ _ hx hy => rw [mul_add]; exact Ideal.add_mem _ hx hy
      | smul r x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r hx
    have hLu : ReciprocityTheory.ChartRestriction.G.AI.locLen (MRing (stackedBlocks T) ⧸
        (stackedGraph b' a ⊔ Ideal.span {C (a u) * graphFirst u})) ⟨E, hEp⟩ = 1 := by
      have e1 : multAt (stackedGraph b' a ⊔ Ideal.span {C (a u) * graphFirst u}) E = 1 := by
        rw [multAt_eq_of_mul_mem (sup_le hΓB ((Ideal.span_singleton_le_iff_mem _).mpr (first_mem_base b' a u)))
          hgu hcolon, hmult]
      rw [multAt_eq_toNat] at e1
      rw [← ENat.natCast_toNat (ReciprocityTheory.ChartRestriction.G.AI.I1.locLen_ne_top hEu), e1]
      rfl

    have hLg : ReciprocityTheory.ChartRestriction.G.AI.locLen (MRing (stackedBlocks T) ⧸
        (stackedGraph b' a ⊔ Ideal.span {graphSecond t})) ⟨E, hEp⟩ = (divCycle (stackedGraph b' a) (graphSecond t) E : ℕ∞) := by
      by_cases hgt : graphSecond (T := T) t ∈ E
      · have hs := hsupp _ hgt (second_not_mem b' (ha t))
        rw [divCycle_of_mem hs, multAt_eq_toNat, ENat.natCast_toNat (ReciprocityTheory.ChartRestriction.G.AI.I1.locLen_ne_top hs.1)]
      · rw [divCycle_of_not_mem (fun h => hgt (h.1.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))),
          locLen_eq_zero (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) hgt]
        rfl

    have hle : stackedGraph b' a ⊔ Ideal.span {graphSecond t * (C (a u) * graphFirst u)} ≤
        stackedGraph b' a ⊔ Ideal.span {C (a t) * graphFirst t} := by
      refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      rw [mul_comm (graphSecond t)]
      exact mul_mem_first b' a u t
    have hsg : graphSecond u * (C (a t) * graphFirst t) ∈
        stackedGraph b' a ⊔ Ideal.span {graphSecond t * (C (a u) * graphFirst u)} := by
      have e : graphSecond u * (C (a t) * graphFirst t) =
          (graphSecond u * (C (a t) * graphFirst t) - graphSecond t * (C (a u) * graphFirst u)) +
            graphSecond t * (C (a u) * graphFirst u) := by ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (minor_mem b' a u t))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have e2 : multAt (stackedGraph b' a ⊔ Ideal.span {C (a t) * graphFirst t}) E =
        multAt (stackedGraph b' a ⊔ Ideal.span {graphSecond t * (C (a u) * graphFirst u)}) E :=
      (multAt_eq_of_mul_mem hle hgu fun x hx =>
        mul_mem_of_mem_sup hsg x ((sup_le_sup_right le_sup_left _ :
          stackedGraph b' a ⊔ Ideal.span {C (a t) * graphFirst t} ≤ _) hx)).symm
    have hmul := ReciprocityTheory.ChartRestriction.G.AI.I1.locLen_mul hΓp (second_not_mem b' (ha t)) (C (a u) * graphFirst u) ⟨E, hEp⟩
    rw [hLu, hLg] at hmul
    have hft : C (a t) * graphFirst t ∈ E := hBE (first_mem_base b' a t)
    rw [divCycle_of_mem (hsupp _ hft (first_not_mem b' (ha t))), e2, multAt_eq_toNat, hmul]
    rw [← Nat.cast_one (R := ℕ∞), ← Nat.cast_add, ENat.toNat_coe]
    push_cast
    ring
  ·
    have key : ∀ x, W ∈ divSupp (stackedGraph b' a) x →
        ∃ s s' : MRing (stackedBlocks T), s ∉ W ∧ s' ∉ W ∧
          s * (C (a t) * graphFirst t) ∈ stackedGraph b' a ⊔ Ideal.span {graphSecond t} ∧
          s' * graphSecond t ∈ stackedGraph b' a ⊔ Ideal.span {C (a t) * graphFirst t} := by
      intro x hW
      have hWp : W.IsPrime := hW.1.1.1
      have hΓW : stackedGraph b' a ≤ W := le_sup_left.trans hW.1.1.2
      have hl' : ∃ l : T, graphSecond l ∉ W := hW.2 (Sum.inr ())
      obtain ⟨l, hgl⟩ := hl'
      have hj : ∃ j, C (a j) * graphFirst j ∉ W := by
        by_contra hno
        push_neg at hno
        refine hWE (hexc W x hW (sup_le hΓW (Ideal.span_le.mpr ?_)))
        rintro _ ⟨s, rfl⟩
        exact hno s
      obtain ⟨j, hj⟩ := hj
      have hfl : C (a l) * graphFirst l ∉ W := by
        intro h
        have h2 : graphSecond l * (C (a j) * graphFirst j) ∈ W := by
          have := W.add_mem (hΓW (minor_mem b' a l j)) (W.mul_mem_left (graphSecond j) h)
          rwa [sub_add_cancel] at this
        rcases hWp.mem_or_mem h2 with h3 | h3
        · exact hgl h3
        · exact hj h3
      exact ⟨graphSecond l, C (a l) * graphFirst l, hgl, hfl, mul_mem_second b' a l t, mul_mem_first b' a l t⟩
    by_cases h1 : W ∈ divSupp (stackedGraph b' a) (C (a t) * graphFirst t)
    · obtain ⟨s, s', hs, hs', hsg, hsf⟩ := key _ h1
      have h2 : W ∈ divSupp (stackedGraph b' a) (graphSecond t) :=
        ⟨mem_minimalPrimes_of_mul_mem hs' hs hsf hsg h1.1, h1.2⟩
      rw [divCycle_of_mem h1, divCycle_of_mem h2,
        multAt_eq_of_mul_mem le_sup_left hs' (mul_mem_of_mem_sup hsf),
        multAt_eq_of_mul_mem (le_sup_left : stackedGraph b' a ⊔ Ideal.span {graphSecond t} ≤ _) hs
          (mul_mem_of_mem_sup hsg), sup_right_comm]
    · by_cases h2 : W ∈ divSupp (stackedGraph b' a) (graphSecond t)
      · obtain ⟨s, s', hs, hs', hsg, hsf⟩ := key _ h2
        exact absurd ⟨mem_minimalPrimes_of_mul_mem hs hs' hsg hsf h2.1, h2.2⟩ h1
      · rw [divCycle_of_not_mem h1, divCycle_of_not_mem h2]
end DualStackedExcCycle
end GroundTheory.Heights₂.Heights
