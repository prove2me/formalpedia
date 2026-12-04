-- Prove2me | solution 1 for PI.OmFibreUniq.W.SdAbs.absSd_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:42:29.036806+00:00
-- url     : https://prove2.me/submissions/e0ed19f7-2b21-498e-be97-c709e12ae3c8

import Mathlib
import Definitions.hex_f1.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SmulMemHermR
import Definitions.hex_a9.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SdExCore
import Definitions.hex_90.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SdExChar
import Definitions.hex_1e.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SdExAbs
import Theorems.hex_f5.hex_51.Thm_PI_OmFibreUniq_W_SdAbs_B_expand
import Theorems.hex_02.hex_f3.Thm_PI_OmFibreUniq_W_SdAbs_B_cont
import Theorems.hex_e2.hex_7d.Thm_PI_OmFibreUniq_W_SdAbs_isOpen_dual_integral_module
import Theorems.hex_20.hex_9c.Thm_PI_OmFibreUniq_W_SdAbs_isCompact_dual_integral_module
import Theorems.hex_38.hex_10.Thm_PI_OmFibreUniq_W_SdAbs_haar_smul_preimage
import Theorems.hex_f3.hex_9e.Thm_PI_OmFibreUniq_W_SdChar_Aset_bdd
import Theorems.hex_fb.hex_02.Thm_PI_OmFibreUniq_W_SdChar_Aset_mem_nhds
import Theorems.hex_3c.hex_b3.Thm_PI_OmFibreUniq_W_SdChar_psi_sum
import Theorems.hex_f0.hex_44.Thm_PI_OmFibreUniq_W_SdCore_isClosed_ann
import Theorems.hex_74.hex_82.Thm_PI_OmFibreUniq_W_SdCore_selfDual_of_pairs
import Theorems.hex_3c.hex_cf.Thm_PI_VolStabSW_exists_unif_Fv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmFibreUniq PI.OmFibreUniq.W PI.OmFibreUniq.W.SdAbs
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Topology Filter NumberField IsDedekindDomain
open PI.VolStabSW.SdUniqW PI.OmFibreUniq.W.SdCore PI.OmFibreUniq.W.SdChar
open scoped ENNReal
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
  {V : Type} [AddCommGroup V] [Module (Fv F v) V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul (Fv F v) V] [T2Space V] [LocallyCompactSpace V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] (B : V → V → Fv F v)
namespace PI.OmFibreUniq.W.SdAbs
theorem _root_.solution (ψ0 : Fv F v → ℂ) (hψc : Continuous ψ0) (hψa : ∀ r s, ψ0 (r + s) = ψ0 r * ψ0 s)
    (hψn : ∀ r, ‖ψ0 r‖ = 1) (hnt : ∃ y, ψ0 y ≠ 1)
    (hBa : ∀ x x' y, B (x + x') y = B x y + B x' y)
    (hBs : ∀ (c : Fv F v) x y, B (c • x) y = c * B x y) (hBsym : ∀ x y, B x y = B y x)
    (hBc : ∀ x, Continuous (B x)) {ι : Type} [Fintype ι] (β β' : ι → V)
    (h1 : ∀ x, x = ∑ j, B x (β' j) • β j) (h2 : ∀ y, y = ∑ j, B (β j) y • β' j) :
    ∃ μ : Measure V, SelfDual μ (fun x y => ψ0 (B x y)) := by
  obtain ⟨π, hπ0, hπt, -⟩ := PI.VolStabSW.exists_unif_Fv v
  set χ : V → V → ℂ := fun x y => ψ0 (B x y) with hχdef
  have hχc : Continuous (fun p : V × V => χ p.1 p.2) :=
    hψc.comp (B_cont v B hBa hBs hBsym hBc β β' h1)
  have hχ : ∀ x t y, χ (t + x) y = χ t y * χ x y := fun x t y => by
    simp only [hχdef]; rw [hBa, hψa]
  have hsym : ∀ x y, χ x y = χ y x := fun x y => by simp only [hχdef]; rw [hBsym]
  have hn : ∀ x y, ‖χ x y‖ = 1 := fun x y => hψn _
  set L := M0 v B hBa hBs β' with hLdef
  have hLo : IsOpen (L : Set V) := isOpen_dual_integral_module v B hBa hBs hBsym hBc β'
  have hLc : IsCompact (L : Set V) := isCompact_dual_integral_module v B hBa hBs hBsym hBc β β' h1
  have hBzr : ∀ x, B x 0 = 0 := fun x => by rw [hBsym]; exact B_zero_left v B hBs x

  have hQsub : ∀ q : V, (∀ j, B (β j) q ∈ Aset v ψ0) → q ∈ ann χ L := by
    intro q hq x hx
    show ψ0 (B x q) = 1
    rw [B_expand v B hBa hBs β β' h1, psi_sum v ψ0 hψa hψn]
    exact Finset.prod_eq_one fun j _ => hq j _ (hx j)
  have hQ : {q : V | ∀ j, B (β j) q ∈ Aset v ψ0} ∈ 𝓝 (0 : V) := by
    have hj : ∀ j, {q : V | B (β j) q ∈ Aset v ψ0} ∈ 𝓝 (0 : V) := fun j =>
      (hBc (β j)).continuousAt.preimage_mem_nhds
        (by rw [hBzr]; exact Aset_mem_nhds v ψ0 hψc hψa hψn)
    have e : {q : V | ∀ j, B (β j) q ∈ Aset v ψ0} = ⋂ j, {q : V | B (β j) q ∈ Aset v ψ0} := by
      ext; simp
    rw [e]
    exact Filter.iInter_mem.2 hj
  have hNo0 : IsOpen (ann χ (L : Set V)) := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have ht : Tendsto (fun y' : V => y' - y) (𝓝 y) (𝓝 0) := by
      have := (continuous_sub_right y).tendsto y
      rwa [sub_self] at this
    filter_upwards [ht hQ] with y' hy'
    intro x hx
    have hq := hQsub _ hy' x hx
    have hyx := hy x hx
    show ψ0 (B x y') = 1
    have e1 : y' = y + (y' - y) := by abel
    rw [e1, hBsym, hBa, hψa, hBsym y, hBsym (y' - y)]
    rw [show ψ0 (B x y) = 1 from hyx, show ψ0 (B x (y' - y)) = 1 from hq, one_mul]
  have hNcl : IsClosed (ann χ (L : Set V)) := isClosed_ann χ hχc L

  have hNc0 : IsCompact (ann χ (L : Set V)) := by
    obtain ⟨y0, hy0, hA⟩ := Aset_bdd v ψ0 hψa hψn hnt
    have hev : ∀ᶠ N in atTop, ∀ j l, π ^ N * B (β j) (β' l) ∈ v.adicCompletionIntegers F := by
      rw [Filter.eventually_all]
      intro j
      rw [Filter.eventually_all]
      intro l
      have : Tendsto (fun N => π ^ N * B (β j) (β' l)) atTop (𝓝 0) := by
        simpa using hπt.mul_const (B (β j) (β' l))
      exact this.eventually_mem ((Valued.isOpen_valuationSubring _).mem_nhds (zero_mem _))
    obtain ⟨N, hN⟩ := hev.exists
    have hπN : π ^ N ≠ 0 := pow_ne_zero _ hπ0
    have hO : IsCompact ((v.adicCompletionIntegers F : Set (Fv F v))) :=
      PI.AdicCompletionValuation.isCompact_adicCompletionIntegers F v
    have hK : IsCompact ((fun c : ι → Fv F v => ∑ j, ((π ^ N)⁻¹ * y0 * c j) • β' j) ''
        Set.univ.pi fun _ => (v.adicCompletionIntegers F : Set (Fv F v))) :=
      (isCompact_univ_pi fun _ => hO).image
        (continuous_finset_sum _ fun j _ =>
          (continuous_const.mul (continuous_apply j)).smul continuous_const)
    refine hK.of_isClosed_subset hNcl fun y hy => ?_
    have hin : ∀ j, π ^ N * B (β j) y ∈ Aset v ψ0 := by
      intro j c hc
      have hm : (c * π ^ N) • β j ∈ L := fun l => by
        show B ((c * π ^ N) • β j) (β' l) ∈ _
        rw [hBs, mul_assoc]
        exact mul_mem hc (hN j l)
      have := hy _ hm
      simp only [hχdef] at this
      rwa [hBs, mul_assoc] at this
    choose s hs hts using fun j => hA _ (hin j)
    refine ⟨s, fun j _ => hs j, ?_⟩
    simp only
    conv_rhs => rw [h2 y]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [mul_assoc, ← hts j, ← mul_assoc, inv_mul_cancel₀ hπN, one_mul]

  set M : ℕ → AddSubgroup V := fun k => L.comap (DistribMulAction.toAddMonoidHom V (π ^ k))
    with hMdef
  have hMset : ∀ k, (M k : Set V) = (fun x => π ^ k • x) ⁻¹' (L : Set V) := fun k => rfl
  have hπk : ∀ k, π ^ k ≠ 0 := fun k => pow_ne_zero k hπ0
  have hann : ∀ k, ann χ (M k : Set V) = (fun y => (π ^ k)⁻¹ • y) ⁻¹' ann χ (L : Set V) := by
    intro k
    ext y
    constructor
    · intro hy x hx
      have hx' : (π ^ k)⁻¹ • x ∈ (M k : Set V) := by
        show π ^ k • ((π ^ k)⁻¹ • x) ∈ L
        rwa [smul_smul, mul_inv_cancel₀ (hπk k), one_smul]
      have := hy _ hx'
      simp only [hχdef] at this ⊢
      rwa [hBs, hBsym, ← hBs, hBsym] at this
    · intro hy x hx
      have := hy _ hx
      change ψ0 (B (π ^ k • x) ((π ^ k)⁻¹ • y)) = 1 at this
      simp only [hχdef]
      rwa [hBs, hBsym, hBs, hBsym, ← mul_assoc, mul_inv_cancel₀ (hπk k), one_mul] at this
  have hMo : ∀ k, IsOpen (M k : Set V) := fun k => by
    rw [hMset]; exact hLo.preimage (continuous_const_smul _)
  have hMc : ∀ k, IsCompact (M k : Set V) := fun k => by
    rw [hMset]
    exact (Homeomorph.smulOfNeZero (π ^ k) (hπk k)).isCompact_preimage.2 hLc
  have hNo : ∀ k, IsOpen (ann χ (M k : Set V)) := fun k => by
    rw [hann]; exact hNo0.preimage (continuous_const_smul _)
  have hNc : ∀ k, IsCompact (ann χ (M k : Set V)) := fun k => by
    rw [hann]
    exact (Homeomorph.smulOfNeZero ((π ^ k)⁻¹) (inv_ne_zero (hπk k))).isCompact_preimage.2 hNc0
  have hex : ∀ y, ∀ᶠ k in atTop, y ∈ M k := by
    intro y
    have ht : Tendsto (fun k => π ^ k • y) atTop (𝓝 0) := by simpa using hπt.smul_const y
    exact (ht.eventually_mem (hLo.mem_nhds L.zero_mem)).mono fun k hk => hk
  have hsh : ∀ U ∈ 𝓝 (0 : V), ∀ᶠ k in atTop, ann χ (M k : Set V) ⊆ U := by
    intro U hU
    have hP : ∀ w ∈ ann χ (L : Set V), ∀ᶠ z : Fv F v × V in 𝓝 ((0 : Fv F v), w), z.1 • z.2 ∈ U :=
      fun w _ => (continuous_smul.tendsto ((0 : Fv F v), w)).eventually_mem
        (by rw [show ((0 : Fv F v), w).1 • ((0 : Fv F v), w).2 = (0 : V) by simp]; exact hU)
    have hev := hNc0.eventually_forall_of_forall_eventually (P := fun c w => c • w ∈ U) hP
    filter_upwards [hπt.eventually hev] with k hk y hy
    rw [hann] at hy
    have := hk _ hy
    rwa [smul_smul, mul_inv_cancel₀ (hπk k), one_smul] at this

  let μ0 : Measure V := Measure.addHaar
  have hLm : MeasurableSet (L : Set V) := hLo.measurableSet
  have hNm : MeasurableSet (ann χ (L : Set V)) := hNcl.measurableSet
  have hL0 : μ0 (L : Set V) ≠ 0 := (hLo.measure_pos μ0 ⟨0, L.zero_mem⟩).ne'
  have hLt : μ0 (L : Set V) ≠ ⊤ := hLc.measure_lt_top.ne
  have hgen : ∀ k, μ0 (M k : Set V) * μ0 (ann χ (M k : Set V)) =
      μ0 (L : Set V) * μ0 (ann χ (L : Set V)) := by
    intro k
    obtain ⟨c1, hc1⟩ := haar_smul_preimage v μ0 (π ^ k) (hπk k)
    obtain ⟨c2, hc2⟩ := haar_smul_preimage v μ0 ((π ^ k)⁻¹) (inv_ne_zero (hπk k))
    have hid : (fun y : V => (π ^ k)⁻¹ • y) ⁻¹' ((fun y : V => π ^ k • y) ⁻¹' (L : Set V)) =
        (L : Set V) := by
      ext y; simp [smul_smul, mul_inv_cancel₀ (hπk k)]
    have hm1 : MeasurableSet ((fun y : V => π ^ k • y) ⁻¹' (L : Set V)) :=
      hLm.preimage (continuous_const_smul _).measurable
    have h12 : c2 * c1 = 1 := by
      have := hc2 _ hm1
      rw [hid, hc1 _ hLm, ← mul_assoc] at this
      have h3 : μ0 (L : Set V) * (μ0 (L : Set V))⁻¹ = 1 := ENNReal.mul_inv_cancel hL0 hLt
      calc c2 * c1 = c2 * c1 * μ0 (L : Set V) * (μ0 (L : Set V))⁻¹ := by
            rw [mul_assoc (c2 * c1), h3, mul_one]
        _ = 1 := by rw [← this, h3]
    rw [hann, hMset, hc1 _ hLm, hc2 _ hNm]
    calc c1 * μ0 (L : Set V) * (c2 * μ0 (ann χ (L : Set V)))
        = (c2 * c1) * (μ0 (L : Set V) * μ0 (ann χ (L : Set V))) := by ring
      _ = _ := by rw [h12, one_mul]
  exact selfDual_of_pairs χ hχc hχ hsym hn M hMc hMo hNc hNo hex hsh μ0
    (fun k => (hgen k).trans (hgen 0).symm)
end PI.OmFibreUniq.W.SdAbs
