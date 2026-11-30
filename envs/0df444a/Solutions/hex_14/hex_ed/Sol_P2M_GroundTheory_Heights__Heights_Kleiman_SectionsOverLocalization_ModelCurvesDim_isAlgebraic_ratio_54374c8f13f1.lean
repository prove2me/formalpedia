-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesDim_isAlgebraic_ratio_54374c8f13f1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:41:07.023432+00:00
-- url     : https://prove2.me/submissions/e45c7681-da23-4306-a434-8530d22d3f8a

import Mathlib
import Definitions.hex_b0.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherFurther
import Definitions.hex_bc.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeBaseComap
import Definitions.hex_7f.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TrdegEqOfLeOfIsAlgebraic
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Definitions.hex_f9.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_XMemMIdealOverIff
import Definitions.hex_d3.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
import Definitions.hex_d7.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PMChartHomog
import Definitions.hex_56.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PMChartLocDim
import Definitions.hex_f2.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KerAevalRatiosLe
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_c4.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_le_locIn_ad2e86abdeda
import Theorems.hex_d0.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resMap_of_mem_beb554c01caf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim chartMap chartIdeal chartMonomial)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ModelCurvesDim
variable {F : Type} [Field F] {K : Type} {ι : K → Type} {Ω : Type} [Field Ω] [Algebra F Ω]
  {L : Type} [Field L] [Algebra F L]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ModelCurvesDim
theorem _root_.solution (y : (Σ k, ι k) → Ω) (k₀ : K)
    (hmod : IndefiniteRowSideFullHecke.Kleiman2.SameModel F y (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)))
    (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (z : (Σ k, ι k) → L)
    (σ : chartRingOver F y c →ₐ[F] L)
    (hσ : ∀ p, σ ⟨y p / y ⟨p.1, c p.1⟩, ratios_mem' y c p⟩ = z p / z ⟨p.1, c p.1⟩)
    (S0 : Subalgebra F L) (hS0 : ∀ j : ι k₀, z ⟨k₀, j⟩ / z ⟨k₀, c k₀⟩ ∈ S0) (p : Σ k, ι k) :
    IsAlgebraic S0 (z p / z ⟨p.1, c p.1⟩) := by
  classical
  set P : Ideal (chartRingOver F y c) := RingHom.ker (σ : (chartRingOver F y c) →+* L) with hP
  have hPp : P.IsPrime := RingHom.ker_isPrime _
  have hmod' : IndefiniteRowSideFullHecke.Kleiman2.modelPts F y =
      IndefiniteRowSideFullHecke.Kleiman2.modelPts F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) := hmod
  have hO : locIn (chartRingOver F y c) P ∈ IndefiniteRowSideFullHecke.Kleiman2.modelPts F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) := by
    rw [← hmod']
    exact ⟨c, hc, P, hPp, rfl⟩
  obtain ⟨c', hc', P', hP', hOeq⟩ := hO
  have := hP'
  have hBO : ∀ b ∈ (chartRingOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) c'), b ∈ locIn (chartRingOver F y c) P := fun b hb => by rw [hOeq]; exact le_locIn (chartRingOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) c') P' hb
  have hAO : ∀ a ∈ (chartRingOver F y c), a ∈ locIn (chartRingOver F y c) P := fun a ha => le_locIn (chartRingOver F y c) P ha
  have hg : Function.Injective (RingHom.kerLift (σ : (chartRingOver F y c) →+* L)) := RingHom.kerLift_injective _
  set τ : locIn (chartRingOver F y c) P →+* L := (IsFractionRing.lift hg).comp (resMap y c P) with hτ
  have hτa : ∀ (a : (chartRingOver F y c)) (h : (a : Ω) ∈ locIn (chartRingOver F y c) P), τ ⟨a, h⟩ = σ a := fun a h => by
    rw [hτ, RingHom.comp_apply, resMap_of_mem, resq, IsFractionRing.lift_algebraMap, RingHom.kerLift_mk]
    rfl
  have hτr : ∀ q (h : y q / y ⟨q.1, c q.1⟩ ∈ locIn (chartRingOver F y c) P), τ ⟨y q / y ⟨q.1, c q.1⟩, h⟩ = z q / z ⟨q.1, c q.1⟩ :=
    fun q h => (hτa ⟨_, ratios_mem' y c q⟩ h).trans (hσ q)
  have hy0 : y ⟨k₀, c' ()⟩ ≠ 0 := hc' ()

  have hB : ∀ b ∈ (chartRingOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) c'), ∃ h : b ∈ locIn (chartRingOver F y c) P, IsAlgebraic S0 (τ ⟨b, h⟩) := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem w hw =>
      obtain ⟨⟨⟨⟩, j⟩, rfl⟩ := hw
      have hw1 := hBO _ (Algebra.subset_adjoin ⟨⟨(), j⟩, rfl⟩)
      refine ⟨hw1, ?_⟩
      have hrj := hAO _ (ratios_mem' (F := F) y c ⟨k₀, j⟩)
      have hrc := hAO _ (ratios_mem' (F := F) y c ⟨k₀, c' ()⟩)
      have hinv := hBO _ (Algebra.subset_adjoin (R := F)
        (s := Set.range fun q : (Σ _ : Unit, ι k₀) =>
          IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀) q /
            IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀) ⟨q.1, c' q.1⟩) ⟨⟨(), c k₀⟩, rfl⟩)
      have hunit : IsUnit (⟨_, hrc⟩ : locIn (chartRingOver F y c) P) := by
        refine IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext ?_)
        simp only [Subring.coe_mul, Subring.coe_one, IndefiniteRowSideFullHecke.Kleiman2.oneBlock, IndefiniteRowSideFullHecke.Kleiman2.blockVec]
        field_simp [hc k₀, hy0]
      have hne : τ ⟨_, hrc⟩ ≠ 0 := (hunit.map τ).ne_zero
      have hmul : τ ⟨_, hrc⟩ * τ ⟨_, hw1⟩ = τ ⟨_, hrj⟩ := by
        rw [← map_mul]
        congr 1
        apply Subtype.ext
        simp only [Subring.coe_mul, IndefiniteRowSideFullHecke.Kleiman2.oneBlock, IndefiniteRowSideFullHecke.Kleiman2.blockVec]
        field_simp [hc k₀, hy0]
      have hc1 : IsAlgebraic S0 (τ ⟨_, hrc⟩) := by
        rw [hτr ⟨k₀, c' ()⟩ hrc]
        exact isAlgebraic_algebraMap (⟨_, hS0 (c' ())⟩ : S0)
      have hj1 : IsAlgebraic S0 (τ ⟨_, hrc⟩ * τ ⟨_, hw1⟩) := by
        rw [hmul, hτr ⟨k₀, j⟩ hrj]
        exact isAlgebraic_algebraMap (⟨_, hS0 j⟩ : S0)
      exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hne) hc1 hj1
    | algebraMap r =>
      have h1 := hBO _ ((chartRingOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) c').algebraMap_mem r)
      refine ⟨h1, ?_⟩
      have e1 : τ ⟨algebraMap F Ω r, h1⟩ = algebraMap F L r := (hτa (algebraMap F (chartRingOver F y c) r) h1).trans (σ.commutes r)
      rw [e1]
      exact isAlgebraic_algebraMap (⟨_, S0.algebraMap_mem r⟩ : S0)
    | add a b _ _ ha hb =>
      obtain ⟨h1, h1'⟩ := ha
      obtain ⟨h2, h2'⟩ := hb
      refine ⟨add_mem h1 h2, ?_⟩
      have e1 : τ ⟨a + b, add_mem h1 h2⟩ = τ ⟨a, h1⟩ + τ ⟨b, h2⟩ := by rw [← map_add]; rfl
      rw [e1]
      exact h1'.add h2'
    | mul a b _ _ ha hb =>
      obtain ⟨h1, h1'⟩ := ha
      obtain ⟨h2, h2'⟩ := hb
      refine ⟨mul_mem h1 h2, ?_⟩
      have e1 : τ ⟨a * b, mul_mem h1 h2⟩ = τ ⟨a, h1⟩ * τ ⟨b, h2⟩ := by rw [← map_mul]; rfl
      rw [e1]
      exact h1'.mul h2'

  have hp := hAO _ (ratios_mem' (F := F) y c p)
  have hw : y p / y ⟨p.1, c p.1⟩ ∈ locIn (chartRingOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) c') P' := by rw [← hOeq]; exact hp
  obtain ⟨a, b, hb, hab⟩ := (mem_locIn_chart_iff _ c' P').1 hw
  have hb0 : (b : Ω) ≠ 0 := coe_ne_zero_of_notMem _ c' P' hb
  obtain ⟨ha1, ha2⟩ := hB a a.2
  obtain ⟨hb1, hb2⟩ := hB b b.2
  have hinv : (1 : Ω) / b ∈ locIn (chartRingOver F y c) P := by
    rw [hOeq]
    exact (mem_locIn_chart_iff _ c' P').2 ⟨1, b, hb, by simp⟩
  have hunit : IsUnit (⟨b, hb1⟩ : locIn (chartRingOver F y c) P) :=
    IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (by simp [hb0]))
  have hne : τ ⟨b, hb1⟩ ≠ 0 := (hunit.map τ).ne_zero
  have hmul : τ ⟨b, hb1⟩ * τ ⟨_, hp⟩ = τ ⟨a, ha1⟩ := by
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    simp only [Subring.coe_mul]
    rw [hab]
    field_simp
  rw [← hτr p hp]
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hne) hb2 (hmul ▸ ha2)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ModelCurvesDim
