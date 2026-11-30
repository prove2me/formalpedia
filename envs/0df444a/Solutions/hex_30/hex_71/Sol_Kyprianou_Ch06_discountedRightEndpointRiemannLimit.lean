-- Prove2me | solution 1 for Kyprianou.Ch06.discountedRightEndpointRiemannLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:36:46.200244+00:00
-- url     : https://prove2.me/submissions/e34f9129-b10f-4f56-ba61-224918164ae8

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Set Filter Function
open scoped Topology ENNReal BigOperators
set_option autoImplicit false

/-- Right endpoint Riemann sums on the positive half-line, under a
square-root small-time bound and an exponential discount. -/
theorem solution (f : Real → Real) (hf : ContinuousOn f (Ioi 0))
    (C p : Real) (hC : 0 ≤ C) (hp : 0 < p)
    (hb : ∀ t : Real, 0<t → ‖f t‖ ≤ C*t^(- (1/2 : Real))*Real.exp (-p*t))
    (h : Nat → Real) (hh : ∀ n, 0<h n) (hlim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => ∑' k : Nat, h n*f ((k+1:Nat)*h n)) atTop
      (𝓝 (∫ t in Ioi (0:Real), f t ∂volume)) := by
  let M := volume.restrict (Ioi (0:Real))
  let r (n : Nat) (t : Real) : Real := (Nat.ceil (t/h n) : Real)*h n
  let g (n : Nat) (t : Real) := if 0<t then f (r n t) else 0
  let B (t : Real) := C*(t^(-(1/2:Real))*Real.exp (-p*t))
  have hBounds (n : Nat) (t : Real) (ht : 0<t) : t ≤ r n t ∧ r n t ≤ t+h n := by
    have hlo := Nat.le_ceil (t/h n)
    have hhi := Nat.ceil_lt_add_one (a := t/h n) (div_nonneg ht.le (hh n).le)
    constructor
    · dsimp [r]; exact (div_le_iff₀ (hh n)).mp hlo
    · dsimp [r]
      calc
        _ ≤ (t/h n+1)*h n := mul_le_mul_of_nonneg_right hhi.le (hh n).le
        _ = t+h n := by rw [add_mul,div_mul_cancel₀ _ (ne_of_gt (hh n)),one_mul]
  have hMeas (n : Nat) : Measurable (g n) := by
    have hF : Measurable (fun t => f (r n t)) :=
      (measurable_of_countable (fun k : Nat => f ((k:Real)*h n))).comp
        (Nat.measurable_ceil.comp (measurable_id.div_const _))
    exact hF.ite measurableSet_Ioi measurable_const
  have hBI : Integrable B M := by
    have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1:Real))
      (s := -(1/2:Real)) (b := p) (by norm_num) (by norm_num) hp
    simpa [B,M,Real.rpow_one,neg_mul] using hi.const_mul C
  have hae : ∀ᵐ t ∂M, t∈Ioi (0:Real) := ae_restrict_mem measurableSet_Ioi
  have hdom (n : Nat) : ∀ᵐ t ∂M, ‖g n t‖ ≤ B t := by
    filter_upwards [hae] with t ht
    have ht' : 0<t := ht
    have hr := hBounds n t ht'
    rw [show g n t=f (r n t) by simp [g,ht']]
    apply (hb _ (ht'.trans_le hr.1)).trans
    change C*(r n t)^(-(1/2:Real))*Real.exp (-p*r n t) ≤ C*(t^(-(1/2:Real))*Real.exp (-p*t))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    apply mul_le_mul
    · exact Real.rpow_le_rpow_of_nonpos ht' hr.1 (by norm_num)
    · apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hr.1 hp.le]
    · exact (Real.exp_pos _).le
    · exact Real.rpow_nonneg ht'.le _
  have htend : ∀ᵐ t ∂M, Tendsto (fun n => g n t) atTop (𝓝 (f t)) := by
    filter_upwards [hae] with t ht
    have ht' : 0<t := ht
    have hr : Tendsto (fun n => r n t) atTop (𝓝 t) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add hlim)
        (fun n => (hBounds n t ht').1) (fun n => (hBounds n t ht').2)
    have hr' : Tendsto (fun n => r n t) atTop (𝓝[Ioi 0] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hr,Eventually.of_forall fun n => ht'.trans_le (hBounds n t ht').1⟩
    simpa [g,ht',Function.comp_def] using (hf t ht).tendsto.comp hr'
  have hD := tendsto_integral_of_dominated_convergence B
    (fun n => (hMeas n).aestronglyMeasurable) hBI hdom htend
  have hsum (n : Nat) : (∫ t, g n t ∂M) =
      ∑' k : Nat, h n*f ((k+1:Nat)*h n) := by
    let A (k : Nat) : Set Real := Ioc ((k:Real)*h n) (((k+1:Nat):Real)*h n)
    have hA (k : Nat) : MeasurableSet (A k) := measurableSet_Ioc
    have hdis : Pairwise (Disjoint on A) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro t hi hj
      have hi' : (i:Real)*h n<t ∧ t≤((i+1:Nat):Real)*h n := hi
      have hj' : (j:Real)*h n<t ∧ t≤((j+1:Nat):Real)*h n := hj
      rcases lt_or_gt_of_ne hij with hlt|hlt
      · have hle : ((i+1:Nat):Real) ≤ j := by exact_mod_cast hlt
        exact (not_lt_of_ge (hi'.2.trans (mul_le_mul_of_nonneg_right hle (hh n).le))) hj'.1
      · have hle : ((j+1:Nat):Real) ≤ i := by exact_mod_cast hlt
        exact (not_lt_of_ge (hj'.2.trans (mul_le_mul_of_nonneg_right hle (hh n).le))) hi'.1
    have hceil (k : Nat) (t : Real) : t∈A k ↔ Nat.ceil (t/h n)=k+1 := by
      rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
      simp only [Nat.add_sub_cancel, A, mem_Ioc]
      exact and_congr (lt_div_iff₀ (hh n)).symm (div_le_iff₀ (hh n)).symm
    have hcover : (⋃ k, A k)=Ioi 0 := by
      ext t
      constructor
      · intro ht
        obtain ⟨k,hk⟩ := mem_iUnion.mp ht
        exact lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) (hh n).le) hk.1
      · intro ht
        have hk : 0 < Nat.ceil (t/h n) := Nat.one_le_ceil_iff.mpr (div_pos ht (hh n))
        exact mem_iUnion.mpr ⟨Nat.ceil (t/h n)-1,(hceil _ _).mpr (by omega)⟩
    have hgI : Integrable (g n) M := hBI.mono' (hMeas n).aestronglyMeasurable (hdom n)
    have he := integral_iUnion hA hdis (hgI.integrableOn (s := ⋃ k, A k))
    rw [hcover] at he
    have hrestr : M.restrict (Ioi (0:Real))=M := by simp [M,Measure.restrict_restrict measurableSet_Ioi]
    rw [hrestr] at he
    rw [he]
    apply tsum_congr
    intro k
    have hsub : A k ⊆ Ioi (0:Real) := fun t ht =>
      lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) (hh n).le) ht.1
    have hm : M.restrict (A k)=volume.restrict (A k) := by
      change (volume.restrict (Ioi (0:Real))).restrict (A k)=_
      rw [Measure.restrict_restrict (hA k),Set.inter_eq_left.mpr hsub]
    change (∫ t, g n t ∂M.restrict (A k)) = _
    rw [hm]
    have hconst : (∫ t in A k, g n t ∂volume) = ∫ _t in A k, f (((k+1:Nat):Real)*h n) ∂volume := by
      apply setIntegral_congr_fun (hA k)
      intro t ht
      have hpos : 0<t := hsub ht
      simp [g,hpos,r,(hceil k t).mp ht]
    rw [hconst,integral_const]
    simp [measureReal_def,Measure.restrict_apply, A, Real.volume_Ioc, ENNReal.toReal_ofReal, hh n,
      sub_mul, Nat.cast_add]
    <;> ring
  simpa only [hsum,M] using hD
