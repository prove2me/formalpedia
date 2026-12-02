-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.Data.pf_arch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:25:27.284285+00:00
-- url     : https://prove2.me/submissions/ee22819e-f357-4192-b9e1-6b828d6f8213

import Definitions.hex_4a.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HHINDA
import Definitions.hex_85.hex_81.Def_ReciprocityTheory_SemistableReduction_AeBlockSphereEvalNeZero
import Definitions.hex_e7.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_NormByPlaces
import Definitions.hex_d7.hex_63.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_GoodPrimesProperties
import Definitions.hex_47.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_NormFactorizationClause
import Definitions.hex_a7.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HHINDB
import Theorems.hex_1b.hex_38.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_blockPoint_eq_evT
import Theorems.hex_c9.hex_7a.Thm_BlockPoly_translEquiv_apply
import Theorems.hex_97.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_norm_at_sg
import Theorems.hex_45.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_T0_GaussGen_translSEquiv_apply
import Theorems.hex_c5.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_succ
import Theorems.hex_0a.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_zero
import Theorems.hex_b2.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_succ
import Theorems.hex_94.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_zero
import Theorems.hex_fe.hex_91.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_sphereLogIntegrable
import Theorems.hex_d3.hex_79.Thm_ReciprocityTheory_MultiplicativeHeights_ae_blockSphere_eval_ne_zero
import Theorems.hex_3f.hex_a8.Thm_ReciprocityTheory_MultiplicativeHeights_blockSphereMeasure_isProbability
import Theorems.hex_8b.hex_6f.Thm_ReciprocityTheory_MultiplicativeHeights_isMultiHomogeneous_map_ring
import Theorems.hex_8d.hex_6d.Thm_ReciprocityTheory_MultiplicativeHeights_sphereMeasure_isProbability
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] BlockPoly.translEquiv_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.GaussGen.translSEquiv_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.Closed MeasureTheory ReciprocityTheory.ChartRestriction.G.T0.HeightMultiplicativity
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
  {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
open ReciprocityTheory.ChartRestriction.G.T0.Data
variable (d : Data K ι Ω WT A)
namespace ReciprocityTheory.ChartRestriction.G.T0.Data
theorem _root_.solution (hd : d.AxH 𝒜) (h : d.S1) (c : ι) (a : Ω c) (ha : a ≠ 0)
    (PA PB : KTp K d.D d.N) (hA : PA ≠ 0) (hB : PB ≠ 0) (eA eB : Fin (d.D + 1) → ℕ)
    (hAm : IsMultiHomogeneous eA PA) (hBm : IsMultiHomogeneous eB PB)
    (hAB : letI : Algebra (KTf K d.D d.N) (OmS (Ω c) d.D d.N) := (d.KTtoS h c).toAlgebra
      Algebra.norm (KTf K d.D d.N) (algebraMap (Ω c) (OmS (Ω c) d.D d.N) a) *
        algebraMap (KTp K d.D d.N) (KTf K d.D d.N) PB =
        algebraMap (KTp K d.D d.N) (KTf K d.D d.N) PA)
    (sg : K →+* ℂ) :
    blockSphereMean (d.D + 1) (d.N + 1) (MvPolynomial.map sg PA) -
      blockSphereMean (d.D + 1) (d.N + 1) (MvPolynomial.map sg PB) =
      ∫ z, d.lsum c sg a z ∂(blockSphereProb d.D (d.N + 1)) := by
  have hP1 := sphereMeasure_isProbability (n := d.N + 1) (Nat.succ_pos _)
  have hPD := blockSphereMeasure_isProbability (B := d.D) (n := d.N + 1) (Nat.succ_pos _)
  have hSF : SFinite (blockSphereProb d.D (d.N + 1)) := by have := hPD; infer_instance
  have hSF1 : SFinite (sphereProb (d.N + 1)) := by have := hP1; infer_instance
  set e := ReciprocityTheory.MultiplicativeHeights.lh0Split d.D (d.N + 1)
  have hmp : MeasurePreserving e.symm ((sphereProb (d.N + 1)).prod (blockSphereProb d.D (d.N + 1)))
      (blockSphereProb (d.D + 1) (d.N + 1)) :=
    (measurePreserving_piFinSuccAbove (fun _ => sphereProb (d.N + 1)) 0).symm _
  have hmp' : MeasurePreserving e (blockSphereProb (d.D + 1) (d.N + 1))
      ((sphereProb (d.N + 1)).prod (blockSphereProb d.D (d.N + 1))) :=
    measurePreserving_piFinSuccAbove (fun _ => sphereProb (d.N + 1)) 0
  have hsnd : MeasurePreserving (fun z => (e z).2) (blockSphereProb (d.D + 1) (d.N + 1))
      (blockSphereProb d.D (d.N + 1)) :=
    (measurePreserving_snd (μ := sphereProb (d.N + 1)) (ν := blockSphereProb d.D (d.N + 1))).comp hmp'
  have hsA : MvPolynomial.map sg PA ≠ 0 := by
    rw [Ne, ← map_zero (MvPolynomial.map sg)]; exact fun h' => hA (MvPolynomial.map_injective sg sg.injective h')
  have hsB : MvPolynomial.map sg PB ≠ 0 := by
    rw [Ne, ← map_zero (MvPolynomial.map sg)]; exact fun h' => hB (MvPolynomial.map_injective sg sg.injective h')
  have hIA := sphereLogIntegrable (d.D + 1) (d.N + 1) eA _ hsA (isMultiHomogeneous_map_ring eA PA hAm sg)
  have hIB := sphereLogIntegrable (d.D + 1) (d.N + 1) eB _ hsB (isMultiHomogeneous_map_ring eB PB hBm sg)
  have hB0 := ae_blockSphere_eval_ne_zero (d.D + 1) (d.N + 1) eB _ hsB (isMultiHomogeneous_map_ring eB PB hBm sg)
  have hS := hsnd.quasiMeasurePreserving.ae (d.norm_at_sg hd h c sg)
  have hae : (fun z => Real.log ‖eval (blockPoint z) (MvPolynomial.map sg PA)‖ -
      Real.log ‖eval (blockPoint z) (MvPolynomial.map sg PB)‖) =ᵐ[blockSphereProb (d.D + 1) (d.N + 1)]
      fun z => d.lsum c sg a (e z).2 := by
    filter_upwards [hB0, hS] with z hz0 hz
    beta_reduce at hz
    obtain ⟨hfin, -, hrat, -⟩ := hz
    rw [d.blockPoint_eq_evT] at hz0 ⊢
    rw [d.blockPoint_eq_evT]
    have hfin : (d.ST c sg (d.tOf (e z).2)).Finite := hfin
    have hz0 : d.evT sg (spherePoint (z 0)) (d.tOf (e z).2) PB ≠ 0 := hz0
    have hr := hrat a PA PB (spherePoint (z 0)) ha hB hAB hz0
    have hprod : ∏ᶠ (P : Ω c →+* ℂ) (_ : P ∈ d.ST c sg (d.tOf (e z).2)), P a =
        ∏ P ∈ hfin.toFinset, P a := by
      rw [finprod_mem_eq_finite_toFinset_prod (fun P : Ω c →+* ℂ => P a) hfin]
    have hne : ∀ P ∈ hfin.toFinset, P a ≠ 0 := fun P _ => (map_ne_zero P).2 ha
    have hpne : ∏ P ∈ hfin.toFinset, P a ≠ 0 := Finset.prod_ne_zero_iff.2 hne
    rw [hprod] at hr
    have hAe : d.evT sg (spherePoint (z 0)) (d.tOf (e z).2) PA =
        d.evT sg (spherePoint (z 0)) (d.tOf (e z).2) PB * ∏ P ∈ hfin.toFinset, P a := by
      rw [← hr]; field_simp
    unfold lsum
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, hAe, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hz0)
      (norm_ne_zero_iff.2 hpne), norm_prod, Real.log_prod (fun P hP => norm_ne_zero_iff.2 (hne P hP))]
    ring
  unfold blockSphereMean
  rw [← integral_sub hIA hIB, integral_congr_ae hae]
  have h2 : ∫ z, d.lsum c sg a (e z).2 ∂(blockSphereProb (d.D + 1) (d.N + 1)) =
      ∫ p, d.lsum c sg a p.2 ∂((sphereProb (d.N + 1)).prod (blockSphereProb d.D (d.N + 1))) := by
    rw [← hmp.integral_comp' (fun z => d.lsum c sg a (e z).2)]
    simp
  rw [h2, integral_fun_snd]
  simp
end ReciprocityTheory.ChartRestriction.G.T0.Data
