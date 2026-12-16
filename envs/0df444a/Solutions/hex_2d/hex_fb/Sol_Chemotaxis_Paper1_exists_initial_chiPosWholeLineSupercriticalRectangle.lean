-- Prove2me | solution 1 for Chemotaxis.Paper1.exists_initial_chiPosWholeLineSupercriticalRectangle
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:23:55.302468+00:00
-- url     : https://prove2.me/submissions/8b41849c-089c-47ea-80e7-f036817f6838

import Definitions.hex_c2.hex_d5.Def_Chemotaxis_Paper1_WholeLineChiPosCanonicalRestartNatural
import Definitions.hex_3c.hex_41.Def_Chemotaxis_Paper1_WholeLineChiPosDecayFloorNatural
import Definitions.hex_3f.hex_e0.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityChiZeroKPPFloorNatural
import Mathlib
import Theorems.hex_20.hex_bc.Thm_Chemotaxis_Paper1_exists_chiPos_supercritical_rectangle_round_targets
import Theorems.hex_49.hex_47.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_chiPosEquilibriumDescent_Ico
import Theorems.hex_4e.hex_ca.Thm_Chemotaxis_Paper1_wholeLine_ge_of_coupled_resolver_reaction_subsolution

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem UniformlyPositive.strictlyPositiveAtLeft
    {u₀ : ℝ → ℝ} (h : UniformlyPositive u₀) :
    StrictlyPositiveAtLeft u₀ := by
  rcases h with ⟨δ, hδ, hδle⟩
  exact ⟨δ, hδ, Eventually.of_forall hδle⟩
end
end Chemotaxis.Paper1
end

section
open Filter Topology Real
noncomputable section
namespace Chemotaxis.Paper1
theorem chiZeroKPPFloor_hasDerivAt (C L lam t : ℝ) :
    HasDerivAt (chiZeroKPPFloor C L lam)
      (lam * (L - chiZeroKPPFloor C L lam t)) t := by
  have hlin : HasDerivAt (fun s : ℝ => -lam * s) (-lam) t := by
    simpa using (hasDerivAt_id t).const_mul (-lam)
  have hexp := hlin.exp
  convert (hexp.const_mul (L - C)).const_sub L using 1 <;> (try rfl)
  simp [chiZeroKPPFloor]; ring
theorem chiZeroKPPFloor_le_target
    {C L lam t : ℝ} (hCL : C ≤ L) :
    chiZeroKPPFloor C L lam t ≤ L := by
  unfold chiZeroKPPFloor
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hCL) (Real.exp_nonneg _))
theorem chiZeroKPPFloor_ge_start
    {C L lam t : ℝ} (hCL : C ≤ L) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    C ≤ chiZeroKPPFloor C L lam t := by
  have hexp : Real.exp (-lam * t) ≤ 1 := by
    simpa using Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hlam ht))
  unfold chiZeroKPPFloor
  have hgap : 0 ≤ L - C := sub_nonneg.mpr hCL
  nlinarith [mul_le_mul_of_nonneg_left hexp hgap]
theorem chiZeroKPPFloor_tendsto_target
    {C L lam : ℝ} (hlam : 0 < lam) :
    Tendsto (chiZeroKPPFloor C L lam) atTop (nhds L) := by
  have hlin : Tendsto (fun t : ℝ => -lam * t) atTop atBot := by
    have hmul : Tendsto (fun t : ℝ => lam * t) atTop atTop :=
      tendsto_id.const_mul_atTop hlam
    have hsimpa := tendsto_neg_atTop_atBot.comp hmul
    simp only [neg_mul] at hsimpa ⊢; exact hsimpa
  have hexp : Tendsto (fun t : ℝ => Real.exp (-lam * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hconstL : Tendsto (fun _t : ℝ => L) atTop (nhds L) :=
    tendsto_const_nhds
  have hconstGap : Tendsto (fun _t : ℝ => L - C) atTop (nhds (L - C)) :=
    tendsto_const_nhds
  change Tendsto
    (fun t : ℝ => L - (L - C) * Real.exp (-lam * t)) atTop (nhds L)
  simpa using hconstL.sub (hconstGap.mul hexp)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Norm continuity of a BUC trajectory gives the uniform initial trace
required by the Paper 1 Cauchy-solution interface. -/
theorem wholeLineBUCTrajectoryExtend_hasUniformInitialTrace
    {T : ℝ} (hT : 0 ≤ T) (U : WholeLineBUCTrajectory T)
    (u₀ : WholeLineBUC)
    (hinit : U ⟨0, le_rfl, hT⟩ = u₀) :
    HasUniformInitialTrace
      (fun t x => (wholeLineBUCTrajectoryExtend hT U t).1 x) u₀.1 := by
  intro ε hε
  have hcont : ContinuousAt (wholeLineBUCTrajectoryExtend hT U) 0 :=
    (wholeLineBUCTrajectoryExtend_continuous hT U).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  rcases hcont ε hε with ⟨δ, hδ, hclose⟩
  refine ⟨δ, hδ, ?_⟩
  intro t x ht htδ
  have hdist : dist t 0 < δ := by
    simpa [Real.dist_eq, abs_of_nonneg ht] using htδ
  have hclose' := hclose hdist
  have hext0 : wholeLineBUCTrajectoryExtend hT U 0 = U ⟨0, le_rfl, hT⟩ :=
    wholeLineBUCTrajectoryExtend_eq hT U ⟨le_rfl, hT⟩
  rw [hext0, hinit] at hclose'
  exact (WholeLineBUC.pointwise_abs_sub_le_dist
    (wholeLineBUCTrajectoryExtend hT U t) u₀ x).trans_lt hclose'
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- The item-0 style whole-line lower comparison, with the nonnegative
`q ^ γ` part discarded from the resolver gap. -/
theorem wholeLine_ge_of_weighted_resolver_reaction_subsolution
    (p : CMParams) (hchi_pos : 0 < p.χ)
    {T G Dup : ℝ} {q : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hT : 0 < T) (hG : 0 ≤ G)
    (hcontq : Continuous (fun z : ℝ × ℝ => q z.1 z.2))
    (hcontb : Continuous b)
    (hqrange : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      q t x ∈ Set.Icc (0 : ℝ) G)
    (hbrange : ∀ t ∈ Set.Icc (0 : ℝ) T,
      b t ∈ Set.Icc (0 : ℝ) G)
    (hinit : ∀ x, b 0 ≤ q 0 x)
    (htimeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => q s x)
        (deriv (fun s : ℝ => q s x) t) t)
    (hspace1q : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => q t y)
        (deriv (fun y : ℝ => q t y) x) x)
    (hspace2q : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => q t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x) x)
    (htimeb : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt b (deriv b t) t)
    (hpdeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      deriv (fun s : ℝ => q s x) t =
        deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x -
          p.χ *
            (p.m * (q t x) ^ (p.m - 1) *
                deriv (fun y : ℝ => q t y) x *
                deriv (frozenElliptic p (q t)) x +
              (q t x) ^ p.m *
                (frozenElliptic p (q t) x - (q t x) ^ p.γ)) +
          reactionFun p.α (q t x))
    (hresolver : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      frozenElliptic p (q t) x ≤ Dup)
    (hpdeb : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      deriv b t + p.χ * (b t) ^ p.m * Dup ≤
        reactionFun p.α (b t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, b t ≤ q t x := by
  refine wholeLine_ge_of_coupled_resolver_reaction_subsolution
    p hchi_pos hT hG hcontq hcontb hqrange hbrange hinit htimeq
      hspace1q hspace2q htimeb hpdeq hresolver ?_
  intro t ht
  have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
  have hb0 : 0 ≤ b t := (hbrange t htIcc).1
  have hgap : Dup - (b t) ^ p.γ ≤ Dup := by
    linarith [Real.rpow_nonneg hb0 p.γ]
  have hcoeff : 0 ≤ p.χ * (b t) ^ p.m :=
    mul_nonneg hchi_pos.le (Real.rpow_nonneg hb0 _)
  have hterm := mul_le_mul_of_nonneg_left hgap hcoeff
  calc
    deriv b t + p.χ * (b t) ^ p.m * (Dup - (b t) ^ p.γ) ≤
        deriv b t + p.χ * (b t) ^ p.m * Dup := by
      nlinarith
    _ ≤ reactionFun p.α (b t) := hpdeb ht
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyGlobal_hasUniformInitialTrace
    (p : CMParams) (u₀ : WholeLineBUC) :
    HasUniformInitialTrace (wholeLineCauchyGlobalU p u₀) u₀.1 := by
  let U := wholeLineCauchyGlobalSegment p u₀ 0
  have hzero : (0 : ℝ) ∈ Set.Icc (0 : ℝ)
      (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨le_rfl, (wholeLineCauchyGlobalSegmentTime_pos p u₀).le⟩
  have hinit : U ⟨0, hzero⟩ = u₀ := by
    simpa [U, wholeLineCauchyGlobalSegment, wholeLineCauchyGlobalDatum] using
      (wholeLineCauchyBUCMildFixedPoint_initial
        p (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le u₀
        (wholeLineCauchyGlobalSegmentTime_rate p u₀) hzero)
  have htrace := wholeLineBUCTrajectoryExtend_hasUniformInitialTrace
    (wholeLineCauchyGlobalSegmentTime_pos p u₀).le U u₀ hinit
  intro ε hε
  rcases htrace ε hε with ⟨d, hd, hclose⟩
  refine ⟨min d (wholeLineCauchyGlobalStep p u₀),
    lt_min hd (wholeLineCauchyGlobalStep_pos p u₀), ?_⟩
  intro t x ht htd
  have htstep : t < wholeLineCauchyGlobalStep p u₀ :=
    htd.trans_le (min_le_right _ _)
  have heq := wholeLineCauchyGlobalBUC_eq_preferred_on_cell
    p u₀ 0 (t := t) (by
      simpa using (show t ∈ Set.Ico
        (((0 : ℕ) : ℝ) * wholeLineCauchyGlobalStep p u₀)
        ((((0 : ℕ) : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀) from
          ⟨by simpa using ht, by simpa using htstep⟩))
  have hpoint := congrArg (fun w : WholeLineBUC => w.1 x) heq
  rw [show wholeLineCauchyGlobalU p u₀ t x =
      (wholeLineBUCTrajectoryExtend
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le U t).1 x by
    simpa [wholeLineCauchyGlobalU, U] using hpoint]
  exact hclose t x ht (htd.trans_le (min_le_left _ _))
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Real
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyChiPosSupercriticalRate_pos
    {p : CMParams} (hsuper : p.m + p.γ - 1 < p.α) :
    0 < wholeLineCauchyChiPosSupercriticalRate p := by
  unfold wholeLineCauchyChiPosSupercriticalRate
  linarith
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
@[simp] theorem chiPosDecayFloor_zero (C lam : ℝ) :
    chiPosDecayFloor C lam 0 = C := by
  simp [chiPosDecayFloor]
theorem chiPosDecayFloor_hasDerivAt (C lam t : ℝ) :
    HasDerivAt (chiPosDecayFloor C lam)
      (-lam * chiPosDecayFloor C lam t) t := by
  have hlin : HasDerivAt (fun s : ℝ => -lam * s) (-lam) t := by
    simpa using (hasDerivAt_id t).const_mul (-lam)
  have hexp := hlin.exp
  refine (hexp.const_mul C).congr_deriv ?_
  unfold chiPosDecayFloor
  ring
theorem chiPosDecayFloorRate_pos
    {p : CMParams} {G : ℝ} (hchi : 0 ≤ p.χ) (hG : 0 ≤ G) :
    0 < chiPosDecayFloorRate p G := by
  unfold chiPosDecayFloorRate
  have hm0 : 0 ≤ G ^ (p.m - 1) := Real.rpow_nonneg hG _
  have hgamma0 : 0 ≤ G ^ p.γ := Real.rpow_nonneg hG _
  have halpha0 : 0 ≤ G ^ p.α := Real.rpow_nonneg hG _
  nlinarith [mul_nonneg (mul_nonneg hchi hm0) hgamma0]
theorem chiPosDecayFloor_pos
    {C lam t : ℝ} (hC : 0 < C) :
    0 < chiPosDecayFloor C lam t :=
  mul_pos hC (Real.exp_pos _)
theorem chiPosDecayFloor_le_start
    {C lam t : ℝ} (hC : 0 ≤ C) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    chiPosDecayFloor C lam t ≤ C := by
  have hexp : Real.exp (-lam * t) ≤ 1 := by
    simpa using Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hlam ht))
  unfold chiPosDecayFloor
  simpa using mul_le_mul_of_nonneg_left hexp hC
/-- The crude decay floor satisfies the weighted resolver budget for every
nonnegative solution bounded by `G`. -/
theorem chiPosDecayFloor_weighted_subsolution
    {p : CMParams} {G C t : ℝ}
    (hchi : 0 ≤ p.χ) (hG : 0 ≤ G)
    (hC : 0 < C) (hCG : C ≤ G) (ht : 0 ≤ t) :
    deriv (chiPosDecayFloor C (chiPosDecayFloorRate p G)) t +
        p.χ * (chiPosDecayFloor C (chiPosDecayFloorRate p G) t) ^ p.m *
          G ^ p.γ ≤
      reactionFun p.α
        (chiPosDecayFloor C (chiPosDecayFloorRate p G) t) := by
  let lam : ℝ := chiPosDecayFloorRate p G
  let B : ℝ := chiPosDecayFloor C lam t
  have hlam : 0 < lam := chiPosDecayFloorRate_pos hchi hG
  have hBpos : 0 < B := chiPosDecayFloor_pos hC
  have hBC : B ≤ C := chiPosDecayFloor_le_start hC.le hlam.le ht
  have hBG : B ≤ G := hBC.trans hCG
  have hm0 : 0 ≤ p.m - 1 := sub_nonneg.mpr p.hm
  have hBm : B ^ (p.m - 1) ≤ G ^ (p.m - 1) :=
    Real.rpow_le_rpow hBpos.le hBG hm0
  have hBalpha : B ^ p.α ≤ G ^ p.α :=
    Real.rpow_le_rpow hBpos.le hBG (zero_le_one.trans p.hα)
  have hGgamma : 0 ≤ G ^ p.γ := Real.rpow_nonneg hG _
  have hchiPow :
      p.χ * B ^ (p.m - 1) * G ^ p.γ ≤
        p.χ * G ^ (p.m - 1) * G ^ p.γ := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hBm hchi) hGgamma
  have hcoef :
      -lam + p.χ * B ^ (p.m - 1) * G ^ p.γ ≤ 1 - B ^ p.α := by
    dsimp [lam, chiPosDecayFloorRate]
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hcoef hBpos.le
  have hm : B * B ^ (p.m - 1) = B ^ p.m :=
    mul_rpow_sub_one p.m p.hm hBpos.le
  have hderiv : deriv (chiPosDecayFloor C lam) t = -lam * B := by
    simpa [B] using (chiPosDecayFloor_hasDerivAt C lam t).deriv
  change deriv (chiPosDecayFloor C lam) t + p.χ * B ^ p.m * G ^ p.γ ≤
    reactionFun p.α B
  rw [hderiv]
  unfold reactionFun
  rw [← hm]
  nlinarith
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem chiPosFloorGap_continuous (p : CMParams) (M : ℝ) :
    Continuous (chiPosFloorGap p M) := by
  have hα : Continuous (fun x : ℝ => x ^ p.α) :=
    Real.continuous_rpow_const (zero_le_one.trans p.hα)
  have hm : Continuous (fun x : ℝ => x ^ (p.m - 1)) :=
    Real.continuous_rpow_const (sub_nonneg.mpr p.hm)
  have hγ : Continuous (fun x : ℝ => x ^ p.γ) :=
    Real.continuous_rpow_const (zero_le_one.trans p.hγ)
  unfold chiPosFloorGap
  exact (continuous_const.sub hα).sub
    (continuous_const.mul (hm.mul (continuous_const.sub hγ)))
theorem chiPosCeilingGap_continuous (p : CMParams) (ell : ℝ) :
    Continuous (chiPosCeilingGap p ell) := by
  have hα : Continuous (fun x : ℝ => x ^ p.α) :=
    Real.continuous_rpow_const (zero_le_one.trans p.hα)
  have hm : Continuous (fun x : ℝ => x ^ (p.m - 1)) :=
    Real.continuous_rpow_const (sub_nonneg.mpr p.hm)
  have hγ : Continuous (fun x : ℝ => x ^ p.γ) :=
    Real.continuous_rpow_const (zero_le_one.trans p.hγ)
  unfold chiPosCeilingGap
  exact (hα.sub continuous_const).sub
    (continuous_const.mul (hm.mul (hγ.sub continuous_const)))
/-- Raising the resolver floor can only increase the ceiling residual. -/
theorem chiPosCeilingGap_mono_resolver_floor
    {p : CMParams} {ell ell' x : ℝ}
    (hχ0 : 0 ≤ p.χ) (hell : 0 ≤ ell) (hellell' : ell ≤ ell')
    (hx : 0 ≤ x) :
    chiPosCeilingGap p ell x ≤ chiPosCeilingGap p ell' x := by
  have hellpow : ell ^ p.γ ≤ ell' ^ p.γ :=
    Real.rpow_le_rpow hell hellell' (zero_le_one.trans p.hγ)
  have hxpow : 0 ≤ x ^ (p.m - 1) := Real.rpow_nonneg hx _
  unfold chiPosCeilingGap
  have hprod :
      x ^ (p.m - 1) * (x ^ p.γ - ell' ^ p.γ) ≤
        x ^ (p.m - 1) * (x ^ p.γ - ell ^ p.γ) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hellpow _) hxpow
  nlinarith [mul_le_mul_of_nonneg_left hprod hχ0]
theorem chiPosRectangleFloorRate_pos
    {p : CMParams} {M C L : ℝ}
    (hC : 0 < C) (hCL : C < L) (hgap : 0 < chiPosFloorGap p M L) :
    0 < chiPosRectangleFloorRate p M C L := by
  unfold chiPosRectangleFloorRate
  exact div_pos (mul_pos hC hgap) (by linarith)
theorem chiPosRectangleFloorRate_mul_gap_le
    {p : CMParams} {M C L : ℝ}
    (hC : 0 < C) (hCL : C < L) (hgap : 0 < chiPosFloorGap p M L) :
    chiPosRectangleFloorRate p M C L * (L - C) ≤
      C * chiPosFloorGap p M L := by
  have hden : 0 < L - C + 1 := by linarith
  have hfrac : (L - C) / (L - C + 1) ≤ 1 :=
    (div_le_one hden).2 (by linarith)
  unfold chiPosRectangleFloorRate
  calc
    (C * chiPosFloorGap p M L / (L - C + 1)) * (L - C) =
        (C * chiPosFloorGap p M L) * ((L - C) / (L - C + 1)) := by ring
    _ ≤ (C * chiPosFloorGap p M L) * 1 :=
      mul_le_mul_of_nonneg_left hfrac (mul_pos hC hgap).le
    _ = C * chiPosFloorGap p M L := mul_one _
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Sharp bound on the equilibrium height: `M ^ α < 2` whenever `χ < 1/2` and
the exponent is supercritical.  This is what makes the floor margin positive at
the equilibrium (for `m = 1` it reads exactly `χ * M ^ γ < 1`). -/
theorem chiPos_equilibrium_rpow_alpha_lt_two
    (p : CMParams) (hχ0 : 0 ≤ p.χ) (hχ : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    {M : ℝ} (hM : 1 ≤ M) (heq : chiPosEquilibriumEq p M = 0) :
    M ^ p.α < 2 := by
  have hM0 : (0 : ℝ) < M := zero_lt_one.trans_le hM
  have hq0 : (0 : ℝ) ≤ p.m + p.γ - 1 := by linarith [p.hm, p.hγ]
  have hα0 : (0 : ℝ) < p.α := lt_of_lt_of_le zero_lt_one p.hα
  have hkey : M ^ p.α = 1 + p.χ * M ^ (p.m + p.γ - 1) := by
    unfold chiPosEquilibriumEq at heq
    linarith
  by_contra hcon
  push Not at hcon
  -- from `M ^ α ≥ 2` the equilibrium forces `χ ≥ (M ^ α) / (2 M ^ q)`
  have hq1 : (1 : ℝ) ≤ M ^ (p.m + p.γ - 1) := Real.one_le_rpow hM hq0
  have hqα : M ^ (p.m + p.γ - 1) < M ^ p.α ∨ M = 1 := by
    rcases eq_or_lt_of_le hM with h1 | h1
    · exact Or.inr h1.symm
    · exact Or.inl (Real.rpow_lt_rpow_of_exponent_lt h1 hsuper)
  rcases hqα with hlt | hone
  · -- `M > 1`: the equilibrium gives `χ M^q = M^α − 1 ≥ M^α/2 > M^q/2`
    have hhalf : M ^ p.α / 2 ≤ M ^ p.α - 1 := by linarith
    have hchain : p.χ * M ^ (p.m + p.γ - 1) ≥ M ^ p.α / 2 := by
      rw [hkey] at hhalf ⊢
      linarith
    have hpos : (0 : ℝ) < M ^ (p.m + p.γ - 1) := by linarith
    nlinarith [hchain, hlt, hpos]
  · -- `M = 1` contradicts `M ^ α ≥ 2`
    rw [hone] at hcon
    simp at hcon
/-- At the equilibrium height the ceiling margin is an exact positive product:
`chiPosCeilingGap p ℓ M = χ * M ^ (m-1) * ℓ ^ γ`. -/
theorem chiPosCeilingGap_at_equilibrium
    (p : CMParams) {M ℓ : ℝ} (hM : 0 < M)
    (heq : chiPosEquilibriumEq p M = 0) :
    chiPosCeilingGap p ℓ M = p.χ * (M ^ (p.m - 1) * ℓ ^ p.γ) := by
  have hsplit : M ^ (p.m - 1) * M ^ p.γ = M ^ (p.m + p.γ - 1) := by
    rw [← Real.rpow_add hM]
    congr 1
    ring
  have hkey : M ^ p.α = 1 + p.χ * M ^ (p.m + p.γ - 1) := by
    unfold chiPosEquilibriumEq at heq
    linarith
  unfold chiPosCeilingGap
  rw [hkey, mul_sub, hsplit]
  ring
/-- Consequently the ceiling margin at the equilibrium is strictly positive for
every positive floor. -/
theorem chiPosCeilingGap_pos_at_equilibrium
    (p : CMParams) {M ℓ : ℝ} (hM : 0 < M) (hχ : 0 < p.χ) (hℓ : 0 < ℓ)
    (heq : chiPosEquilibriumEq p M = 0) :
    0 < chiPosCeilingGap p ℓ M := by
  rw [chiPosCeilingGap_at_equilibrium p hM heq]
  have h1 : (0 : ℝ) < M ^ (p.m - 1) := Real.rpow_pos_of_pos hM _
  have h2 : (0 : ℝ) < ℓ ^ p.γ := Real.rpow_pos_of_pos hℓ _
  positivity
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem chiPosEquilibriumCeiling_one_le
    (p : CMParams) (hχ : 0 ≤ p.χ)
    (hsuper : p.m + p.γ - 1 < p.α) :
    1 ≤ chiPosEquilibriumCeiling p := by
  rw [chiPosEquilibriumCeiling, dif_pos ⟨hχ, hsuper⟩]
  exact (Classical.choose_spec
    (exists_chiPosEquilibriumRoot p hχ hsuper)).1
theorem chiPosEquilibriumCeiling_eq_zero
    (p : CMParams) (hχ : 0 ≤ p.χ)
    (hsuper : p.m + p.γ - 1 < p.α) :
    chiPosEquilibriumEq p (chiPosEquilibriumCeiling p) = 0 := by
  rw [chiPosEquilibriumCeiling, dif_pos ⟨hχ, hsuper⟩]
  exact (Classical.choose_spec
    (exists_chiPosEquilibriumRoot p hχ hsuper)).2.2
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyChiPosEquilibriumDescent_zero
    (p : CMParams) (C : ℝ) :
    wholeLineCauchyChiPosEquilibriumDescent p C 0 = C := by
  simp [wholeLineCauchyChiPosEquilibriumDescent]
theorem wholeLineCauchyChiPosEquilibriumDescent_base_le
    {p : CMParams} {C : ℝ}
    (hC : chiPosEquilibriumCeiling p ≤ C) (t : ℝ) :
    chiPosEquilibriumCeiling p ≤
      wholeLineCauchyChiPosEquilibriumDescent p C t := by
  unfold wholeLineCauchyChiPosEquilibriumDescent
  have hexp : 0 < Real.exp
      (-wholeLineCauchyChiPosSupercriticalRate p * t) := Real.exp_pos _
  nlinarith [sub_nonneg.mpr hC, hexp.le]
theorem wholeLineCauchyChiPosEquilibriumDescent_le
    {p : CMParams} {C t : ℝ}
    (hC : chiPosEquilibriumCeiling p ≤ C)
    (hsuper : p.m + p.γ - 1 < p.α) (ht : 0 ≤ t) :
    wholeLineCauchyChiPosEquilibriumDescent p C t ≤ C := by
  unfold wholeLineCauchyChiPosEquilibriumDescent
  have hrate := wholeLineCauchyChiPosSupercriticalRate_pos hsuper
  have hexp_le : Real.exp
      (-wholeLineCauchyChiPosSupercriticalRate p * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  nlinarith [sub_nonneg.mpr hC]
theorem wholeLineCauchyChiPosEquilibriumDescent_restart
    (p : CMParams) (C a s : ℝ) :
    wholeLineCauchyChiPosEquilibriumDescent p
        (wholeLineCauchyChiPosEquilibriumDescent p C a) s =
      wholeLineCauchyChiPosEquilibriumDescent p C (a + s) := by
  unfold wholeLineCauchyChiPosEquilibriumDescent
  have hexp : Real.exp (-wholeLineCauchyChiPosSupercriticalRate p * a) *
      Real.exp (-wholeLineCauchyChiPosSupercriticalRate p * s) =
      Real.exp (-wholeLineCauchyChiPosSupercriticalRate p * (a + s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← hexp]
  ring
/-- Time continuity passes the supercritical ceiling estimate to the closed
construction endpoint. -/
theorem wholeLineCauchyBUCMildFixedPoint_chiPosEquilibriumDescent_Icc
    (p : CMParams) (hχ_pos : 0 < p.χ)
    (hsuper : p.m + p.γ - 1 < p.α)
    {M T C : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    (hC : chiPosEquilibriumCeiling p ≤ C)
    (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineBUCTrajectoryExtend hT.le
        (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall) t).1 x ≤
          wholeLineCauchyChiPosEquilibriumDescent p C t := by
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall
  have hIco :=
    wholeLineCauchyBUCMildFixedPoint_chiPosEquilibriumDescent_Ico
      p hχ_pos hsuper hM hT u₀ hsmall hstrip hC hinit
  have hjoint : Continuous (fun q : ℝ × ℝ =>
      (wholeLineBUCTrajectoryExtend hT.le U q.1).1 q.2) := by
    have hmap : Continuous
        (fun q : ℝ × ℝ => (Set.projIcc 0 T hT.le q.1, q.2)) :=
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
    exact (wholeLineBUCTrajectory_jointContinuous U).comp hmap
  intro t ht x
  by_cases htT : t < T
  · simpa [U] using hIco t ⟨ht.1, htT⟩ x
  have hteq : t = T := by linarith [ht.2]
  subst t
  let f : ℝ → ℝ := fun s =>
    (wholeLineBUCTrajectoryExtend hT.le U s).1 x -
      wholeLineCauchyChiPosEquilibriumDescent p C s
  have hfcont : Continuous f := by
    have hucont : Continuous (fun s =>
        (wholeLineBUCTrajectoryExtend hT.le U s).1 x) :=
      hjoint.comp (continuous_id.prodMk continuous_const)
    have hbcont : Continuous
        (wholeLineCauchyChiPosEquilibriumDescent p C) := by
      change Continuous fun t =>
        chiPosEquilibriumCeiling p +
          (C - chiPosEquilibriumCeiling p) *
            Real.exp (-wholeLineCauchyChiPosSupercriticalRate p * t)
      fun_prop
    exact hucont.sub hbcont
  have hlim : Tendsto f (𝓝[<] T) (𝓝 (f T)) :=
    hfcont.continuousAt.tendsto.mono_left inf_le_left
  have hleft : ∀ᶠ s in 𝓝[<] T, s < T := self_mem_nhdsWithin
  have hposNhds : ∀ᶠ s in 𝓝 T, 0 < s := Ioi_mem_nhds hT
  have hpos : ∀ᶠ s in 𝓝[<] T, 0 < s :=
    hposNhds.filter_mono inf_le_left
  have hbound : ∀ᶠ s in 𝓝[<] T, f s ∈ Set.Iic 0 := by
    filter_upwards [hleft, hpos] with s hsT hs0
    exact sub_nonpos.mpr (by
      simpa [U] using hIco s ⟨hs0.le, hsT⟩ x)
  have hfT : f T ≤ 0 := Set.mem_Iic.mp
    (isClosed_Iic.mem_of_tendsto hlim hbound)
  have hfinal := sub_nonpos.mp hfT
  simpa [f, U] using hfinal
theorem wholeLineCauchyStepChiPosEquilibriumDescent_base_le
    (p : CMParams) (u₀ : WholeLineBUC) {C : ℝ}
    (hC : chiPosEquilibriumCeiling p ≤ C) (n : ℕ) :
    chiPosEquilibriumCeiling p ≤
      wholeLineCauchyStepChiPosEquilibriumDescent p u₀ C n :=
  wholeLineCauchyChiPosEquilibriumDescent_base_le hC _
theorem wholeLineCauchyStepChiPosEquilibriumDescent_succ
    (p : CMParams) (u₀ : WholeLineBUC) (C : ℝ) (n : ℕ) :
    wholeLineCauchyChiPosEquilibriumDescent p
        (wholeLineCauchyStepChiPosEquilibriumDescent p u₀ C n)
        (wholeLineCauchyGlobalStep p u₀) =
      wholeLineCauchyStepChiPosEquilibriumDescent p u₀ C (n + 1) := by
  rw [wholeLineCauchyStepChiPosEquilibriumDescent,
    wholeLineCauchyChiPosEquilibriumDescent_restart]
  unfold wholeLineCauchyStepChiPosEquilibriumDescent
  congr 1
  push_cast [Nat.cast_add, Nat.cast_one]
  ring
/-- The supercritical ceiling propagates through every recursive restart datum
and every complete canonical segment. -/
theorem wholeLineCauchyGlobalDatum_segment_le_chiPosEquilibriumDescent
    (p : CMParams) (hχ_pos : 0 < p.χ)
    (hsuper : p.m + p.γ - 1 < p.α)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (C : ℝ) (hC : chiPosEquilibriumCeiling p ≤ C)
    (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ n,
      (∀ x, (wholeLineCauchyGlobalDatum p u₀ n).1 x ≤
        wholeLineCauchyStepChiPosEquilibriumDescent p u₀ C n) ∧
      (∀ z x, (wholeLineCauchyGlobalSegment p u₀ n z).1 x ≤
        wholeLineCauchyChiPosEquilibriumDescent p
          (wholeLineCauchyStepChiPosEquilibriumDescent p u₀ C n) z.1) := by
  intro n
  induction n with
  | zero =>
      have hdatum : ∀ x,
          (wholeLineCauchyGlobalDatum p u₀ 0).1 x ≤
            wholeLineCauchyStepChiPosEquilibriumDescent p u₀ C 0 := by
        intro x
        simpa [wholeLineCauchyGlobalDatum,
          wholeLineCauchyStepChiPosEquilibriumDescent,
          wholeLineCauchyChiPosEquilibriumDescent_zero] using hinit x
      refine ⟨hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ 0).2.1
      have hclosed :=
        wholeLineCauchyBUCMildFixedPoint_chiPosEquilibriumDescent_Icc
          p hχ_pos hsuper
          (wholeLineCauchyGlobalClamp_pos p u₀).le
          (wholeLineCauchyGlobalSegmentTime_pos p u₀)
          (wholeLineCauchyGlobalDatum p u₀ 0)
          (wholeLineCauchyGlobalSegmentTime_rate p u₀)
          (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
          (wholeLineCauchyStepChiPosEquilibriumDescent_base_le
            p u₀ hC 0)
          hdatum
      have hext := wholeLineBUCTrajectoryExtend_eq
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalSegment p u₀ 0) z.2
      rw [← hext]
      simpa [wholeLineCauchyGlobalSegment] using hclosed z.1 z.2 x
  | succ n ih =>
      let δ := wholeLineCauchyGlobalStep p u₀
      let zδ : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
        ⟨δ, (wholeLineCauchyGlobalStep_pos p u₀).le,
          by
            dsimp [δ, wholeLineCauchyGlobalStep]
            linarith [wholeLineCauchyGlobalSegmentTime_pos p u₀]⟩
      have hdatum : ∀ x,
          (wholeLineCauchyGlobalDatum p u₀ (n + 1)).1 x ≤
            wholeLineCauchyStepChiPosEquilibriumDescent p u₀ C (n + 1) := by
        intro x
        rw [← wholeLineCauchyStepChiPosEquilibriumDescent_succ p u₀ C n]
        simpa [wholeLineCauchyGlobalDatum, wholeLineCauchyGlobalSegment,
          zδ, δ] using ih.2 zδ x
      refine ⟨by simpa [Nat.succ_eq_add_one] using hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ (n + 1)).2.1
      have hclosed :=
        wholeLineCauchyBUCMildFixedPoint_chiPosEquilibriumDescent_Icc
          p hχ_pos hsuper
          (wholeLineCauchyGlobalClamp_pos p u₀).le
          (wholeLineCauchyGlobalSegmentTime_pos p u₀)
          (wholeLineCauchyGlobalDatum p u₀ (n + 1))
          (wholeLineCauchyGlobalSegmentTime_rate p u₀)
          (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
          (wholeLineCauchyStepChiPosEquilibriumDescent_base_le
            p u₀ hC (n + 1))
          hdatum
      have hext := wholeLineBUCTrajectoryExtend_eq
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalSegment p u₀ (n + 1)) z.2
      rw [← hext]
      simpa [wholeLineCauchyGlobalSegment] using hclosed z.1 z.2 x
/-- Quantitative global decay of the canonical solution toward the
supercritical parameter ceiling. -/
theorem wholeLineCauchyGlobal_le_chiPosEquilibriumDescent_of_chi_pos
    (p : CMParams) (hχ_pos : 0 < p.χ)
    (hsuper : p.m + p.γ - 1 < p.α)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (C : ℝ) (hC : chiPosEquilibriumCeiling p ≤ C)
    (hinit : ∀ x, u₀.1 x ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    wholeLineCauchyGlobalU p u₀ t x ≤
      wholeLineCauchyChiPosEquilibriumDescent p C t := by
  let n := wholeLineCauchyGlobalIndex p u₀ t
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  let δ := wholeLineCauchyGlobalStep p u₀
  let z : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨q, wholeLineCauchyGlobalLocalTime_nonneg p u₀ ht,
      (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht).le⟩
  have hbound :=
    (wholeLineCauchyGlobalDatum_segment_le_chiPosEquilibriumDescent
      p hχ_pos hsuper hregime u₀ hu₀ C hC hinit n).2 z x
  have heq := congrArg (fun w : WholeLineBUC => w.1 x)
    (wholeLineCauchyGlobalBUC_eq_segment p u₀ ht)
  have heq' : (wholeLineCauchyGlobalBUC p u₀ t).1 x =
      (wholeLineCauchyGlobalSegment p u₀ n z).1 x := by
    simpa [n, q, z] using heq
  have hrestart := wholeLineCauchyChiPosEquilibriumDescent_restart p C
    ((n : ℝ) * δ) q
  change (wholeLineCauchyGlobalBUC p u₀ t).1 x ≤
    wholeLineCauchyChiPosEquilibriumDescent p C t
  rw [heq']
  calc
    (wholeLineCauchyGlobalSegment p u₀ n z).1 x
        ≤ wholeLineCauchyChiPosEquilibriumDescent p
            (wholeLineCauchyStepChiPosEquilibriumDescent p u₀ C n) q :=
      hbound
    _ = wholeLineCauchyChiPosEquilibriumDescent p C
        (((n : ℝ) * δ) + q) := by
      simpa [wholeLineCauchyStepChiPosEquilibriumDescent, δ] using hrestart
    _ = wholeLineCauchyChiPosEquilibriumDescent p C t := by
      congr 1
      dsimp [q, n, δ, wholeLineCauchyGlobalLocalTime]
      ring
/-- The uniform limsup of the canonical solution is at most the explicit
parameter ceiling in the positive-sensitivity supercritical branch. -/
theorem wholeLineCauchyGlobal_uniformLimsupLe_equilibriumCeiling_of_chi_pos_supercritical
    (p : CMParams) (hχ_pos : 0 < p.χ)
    (hsuper : p.m + p.γ - 1 < p.α)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x) :
    UniformLimsupLe (wholeLineCauchyGlobalU p u₀)
      (chiPosEquilibriumCeiling p) := by
  let hregime : WholeLineCauchyCeilingRegime p :=
    Or.inr ⟨hχ_pos.le, Or.inl hsuper⟩
  let C : ℝ := max (chiPosEquilibriumCeiling p) ‖u₀‖
  have hC : chiPosEquilibriumCeiling p ≤ C := le_max_left _ _
  have hinit : ∀ x, u₀.1 x ≤ C := by
    intro x
    exact (WholeLineBUC.apply_le_norm u₀ x).trans (le_max_right _ _)
  have hrate_pos : 0 < wholeLineCauchyChiPosSupercriticalRate p :=
    wholeLineCauchyChiPosSupercriticalRate_pos hsuper
  have hdecay : Tendsto (fun t : ℝ =>
      (C - chiPosEquilibriumCeiling p) *
        Real.exp (-wholeLineCauchyChiPosSupercriticalRate p * t))
      atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ =>
        Real.exp (-wholeLineCauchyChiPosSupercriticalRate p * t))
        atTop (𝓝 0) := by
      have hcomp : (fun t : ℝ =>
          Real.exp (-wholeLineCauchyChiPosSupercriticalRate p * t)) =
          (fun t : ℝ => Real.exp (-t)) ∘
            (fun t : ℝ => wholeLineCauchyChiPosSupercriticalRate p * t) := by
        ext t
        simp [mul_comm (wholeLineCauchyChiPosSupercriticalRate p) t]
      rw [hcomp]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.tendsto_atTop_atTop_of_monotone
          (fun a b hab => by nlinarith)
          (fun b =>
            ⟨b / wholeLineCauchyChiPosSupercriticalRate p,
              le_of_eq (by field_simp)⟩))
    simpa using tendsto_const_nhds.mul hexp
  intro ε hε
  have hepsNhds : Set.Iio ε ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hε
  have hsmall : ∀ᶠ t : ℝ in atTop,
      (C - chiPosEquilibriumCeiling p) *
          Real.exp (-wholeLineCauchyChiPosSupercriticalRate p * t) < ε :=
    hdecay.eventually hepsNhds
  filter_upwards [hsmall, eventually_ge_atTop (0 : ℝ)] with t htε ht0
  intro x
  have hbound :=
    wholeLineCauchyGlobal_le_chiPosEquilibriumDescent_of_chi_pos
      p hχ_pos hsuper hregime u₀ hu₀ C hC hinit ht0 x
  dsimp [wholeLineCauchyChiPosEquilibriumDescent] at hbound
  linarith
/-- The canonical global solution is bounded by the larger of the explicit
supercritical parameter ceiling and the norm of its initial datum. -/
theorem wholeLineCauchyGlobal_le_max_equilibriumCeiling_of_chi_pos_supercritical
    (p : CMParams) (hχ_pos : 0 < p.χ)
    (hsuper : p.m + p.γ - 1 < p.α)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    wholeLineCauchyGlobalU p u₀ t x ≤
      max (chiPosEquilibriumCeiling p) ‖u₀‖ := by
  let hregime : WholeLineCauchyCeilingRegime p :=
    Or.inr ⟨hχ_pos.le, Or.inl hsuper⟩
  let C : ℝ := max (chiPosEquilibriumCeiling p) ‖u₀‖
  have hC : chiPosEquilibriumCeiling p ≤ C := by
    dsimp [C]
    exact le_max_left _ _
  have hinit : ∀ y, u₀.1 y ≤ C := by
    intro y
    exact (WholeLineBUC.apply_le_norm u₀ y).trans (le_max_right _ _)
  exact
    (wholeLineCauchyGlobal_le_chiPosEquilibriumDescent_of_chi_pos
      p hχ_pos hsuper hregime u₀ hu₀ C hC hinit ht x).trans
      (wholeLineCauchyChiPosEquilibriumDescent_le hC hsuper ht)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Algebraic fixed-point expansion of the paper wave operator at a positive
population value.  This is the exact nondivergence form consumed by the
buffered half-line comparison. -/
theorem paperWaveOperator_fixedPoint_eq_bufferedForm_of_pos
    (p : CMParams) {c : ℝ} {q : ℝ → ℝ} {x : ℝ}
    (hqx : 0 < q x) :
    paperWaveOperator p c q q x =
      iteratedDeriv 2 q x + c * deriv q x -
        p.χ *
          (p.m * (q x) ^ (p.m - 1) * deriv q x *
              deriv (frozenElliptic p q) x +
            (q x) ^ p.m *
              (frozenElliptic p q x - (q x) ^ p.γ)) +
        reactionFun p.α (q x) := by
  have hpow_m : (q x) ^ p.m = q x * (q x) ^ (p.m - 1) := by
    calc
      (q x) ^ p.m = (q x) ^ (1 + (p.m - 1)) := by congr 1; ring
      _ = (q x) ^ (1 : ℝ) * (q x) ^ (p.m - 1) := by
        rw [Real.rpow_add hqx]
      _ = q x * (q x) ^ (p.m - 1) := by rw [Real.rpow_one]
  have hpow_tail :
      q x * (q x) ^ (p.m + p.γ - 1) =
        (q x) ^ p.m * (q x) ^ p.γ := by
    calc
      q x * (q x) ^ (p.m + p.γ - 1) =
          (q x) ^ (1 : ℝ) * (q x) ^ (p.m + p.γ - 1) := by
            rw [Real.rpow_one]
      _ = (q x) ^ ((1 : ℝ) + (p.m + p.γ - 1)) := by
            rw [← Real.rpow_add hqx]
      _ = (q x) ^ (p.m + p.γ) := by congr 1; ring
      _ = (q x) ^ p.m * (q x) ^ p.γ := by
            rw [Real.rpow_add hqx]
  unfold paperWaveOperator reactionFun
  dsimp only
  linear_combination
    p.χ * frozenElliptic p q x * hpow_m + p.χ * hpow_tail
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- The time derivative of packaged restart data, stated using `deriv`. -/
theorem WholeLineChiPosCanonicalRestartData.time_hasDerivAt
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    {s x : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r : ℝ => d.q r x)
      (deriv (fun r : ℝ => d.q r x) s) s :=
  (d.time_operator hs).differentiableAt.hasDerivAt
/-- First spatial differentiability of every positive restart slice. -/
theorem WholeLineChiPosCanonicalRestartData.space_hasDerivAt
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    {s x : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y : ℝ => d.q s y)
      (deriv (fun y : ℝ => d.q s y) x) x :=
  ((d.slice_contDiff_two hs).differentiable (by norm_num)).differentiableAt.hasDerivAt
/-- Second spatial differentiability of every positive restart slice. -/
theorem WholeLineChiPosCanonicalRestartData.space_deriv_hasDerivAt
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    {s x : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => d.q s z) y)
      (deriv (fun y : ℝ => deriv (fun z : ℝ => d.q s z) y) x) x :=
  (d.slice_contDiff_two hs).differentiable_deriv_two.differentiableAt.hasDerivAt
/-- Expanded nondivergence-form PDE satisfied by packaged restart data. -/
theorem WholeLineChiPosCanonicalRestartData.expanded_pde
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    {s x : ℝ} (hs : 0 < s) :
    deriv (fun r : ℝ => d.q r x) s =
      deriv (fun y : ℝ => deriv (fun z : ℝ => d.q s z) y) x +
        (0 : ℝ) * deriv (fun y : ℝ => d.q s y) x -
        p.χ *
          (p.m * (d.q s x) ^ (p.m - 1) *
              deriv (fun y : ℝ => d.q s y) x *
              deriv (frozenElliptic p (d.q s)) x +
            (d.q s x) ^ p.m *
              (frozenElliptic p (d.q s) x - (d.q s x) ^ p.γ)) +
        reactionFun p.α (d.q s x) := by
  have hiter : iteratedDeriv 2 (d.q s) x =
      deriv (fun y : ℝ => deriv (fun z : ℝ => d.q s z) y) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
  calc
    deriv (fun r : ℝ => d.q r x) s =
        paperWaveOperator p 0 (d.q s) (d.q s) x := (d.time_operator hs).deriv
    _ = iteratedDeriv 2 (d.q s) x +
          (0 : ℝ) * deriv (d.q s) x -
          p.χ *
            (p.m * (d.q s x) ^ (p.m - 1) * deriv (d.q s) x *
                deriv (frozenElliptic p (d.q s)) x +
              (d.q s x) ^ p.m *
                (frozenElliptic p (d.q s) x - (d.q s x) ^ p.γ)) +
          reactionFun p.α (d.q s x) :=
      paperWaveOperator_fixedPoint_eq_bufferedForm_of_pos p (d.positive hs)
    _ = _ := by rw [hiter]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real Function
noncomputable section
namespace Chemotaxis.Paper1
/-- An eventual population ceiling gives the corresponding frozen resolver
ceiling on every positive restarted slice. -/
theorem WholeLineChiPosCanonicalRestartData.frozenElliptic_le_of_le
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G M : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    (hM : 0 ≤ M)
    (hqM : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ x, d.q s x ≤ M)
    {s x : ℝ} (hs : 0 < s) :
    frozenElliptic p (d.q s) x ≤ M ^ p.γ := by
  apply frozenElliptic_le_of_rpow_le p
    (Real.rpow_nonneg hM p.γ)
    ((d.slice_contDiff_two hs).continuous)
    (fun y => (d.mem_Icc hs.le y).1)
  intro y
  exact Real.rpow_le_rpow (d.mem_Icc hs.le y).1 (hqM hs.le y)
    (zero_le_one.trans p.hγ)
/-- Forward-time wrapper around the coupled whole-line floor comparison. -/
theorem WholeLineChiPosCanonicalRestartData.ge_of_coupled_subsolution
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G Dup : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    (hchi : 0 < p.χ) (hG : 0 ≤ G) {b : ℝ → ℝ}
    (hcontb : Continuous b)
    (hbrange : ∀ s, 0 ≤ s → b s ∈ Set.Icc (0 : ℝ) G)
    (hinit : ∀ x, b 0 ≤ d.q 0 x)
    (htimeb : ∀ ⦃s : ℝ⦄, 0 < s → HasDerivAt b (deriv b s) s)
    (hresolver : ∀ ⦃s x : ℝ⦄, 0 < s →
      frozenElliptic p (d.q s) x ≤ Dup)
    (hpdeb : ∀ ⦃s : ℝ⦄, 0 < s →
      deriv b s + p.χ * (b s) ^ p.m * (Dup - (b s) ^ p.γ) ≤
        reactionFun p.α (b s)) :
    ∀ s, 0 ≤ s → ∀ x, b s ≤ d.q s x := by
  intro s hs x
  let T : ℝ := s + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have hcomp := wholeLine_ge_of_coupled_resolver_reaction_subsolution
    p hchi hT hG d.continuous hcontb
    (fun t ht y => d.mem_Icc ht.1 y)
    (fun t ht => hbrange t ht.1)
    hinit
    (fun _t _y ht => d.time_hasDerivAt ht.1)
    (fun _t _y ht => d.space_hasDerivAt ht.1)
    (fun _t _y ht => d.space_deriv_hasDerivAt ht.1)
    (fun _t ht => htimeb ht.1)
    (fun _t _y ht => by simpa using d.expanded_pde ht.1)
    (fun _t _y ht => hresolver ht.1)
    (fun _t ht => hpdeb ht.1)
  exact hcomp s ⟨hs, by dsimp [T]; linarith⟩ x
/-- Forward-time wrapper around the item-0 weighted resolver floor
comparison, used for the crude pre-burn-in decay floor. -/
theorem WholeLineChiPosCanonicalRestartData.ge_of_weighted_subsolution
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G Dup : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    (hchi : 0 < p.χ) (hG : 0 ≤ G) {b : ℝ → ℝ}
    (hcontb : Continuous b)
    (hbrange : ∀ s, 0 ≤ s → b s ∈ Set.Icc (0 : ℝ) G)
    (hinit : ∀ x, b 0 ≤ d.q 0 x)
    (htimeb : ∀ ⦃s : ℝ⦄, 0 < s → HasDerivAt b (deriv b s) s)
    (hresolver : ∀ ⦃s x : ℝ⦄, 0 < s →
      frozenElliptic p (d.q s) x ≤ Dup)
    (hpdeb : ∀ ⦃s : ℝ⦄, 0 < s →
      deriv b s + p.χ * (b s) ^ p.m * Dup ≤ reactionFun p.α (b s)) :
    ∀ s, 0 ≤ s → ∀ x, b s ≤ d.q s x := by
  intro s hs x
  let T : ℝ := s + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have hcomp := wholeLine_ge_of_weighted_resolver_reaction_subsolution
    p hchi hT hG d.continuous hcontb
    (fun t ht y => d.mem_Icc ht.1 y)
    (fun t ht => hbrange t ht.1)
    hinit
    (fun _t _y ht => d.time_hasDerivAt ht.1)
    (fun _t _y ht => d.space_hasDerivAt ht.1)
    (fun _t _y ht => d.space_deriv_hasDerivAt ht.1)
    (fun _t ht => htimeb ht.1)
    (fun _t _y ht => by simpa using d.expanded_pde ht.1)
    (fun _t _y ht => hresolver ht.1)
    (fun _t ht => hpdeb ht.1)
  exact hcomp s ⟨hs, by dsimp [T]; linarith⟩ x
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real Function
noncomputable section
namespace Chemotaxis.Paper1
theorem chiPosSupercriticalQ_pos (p : CMParams) :
    0 < chiPosSupercriticalQ p := by
  unfold chiPosSupercriticalQ
  linarith [p.hm, p.hγ]
theorem chiPosSupercriticalD_pos
    {p : CMParams} (hsuper : p.m + p.γ - 1 < p.α) :
    0 < chiPosSupercriticalD p := by
  unfold chiPosSupercriticalD chiPosSupercriticalQ
  linarith
theorem chiPosSupercriticalFloorThreshold_pos
    {p : CMParams} (hχ : 0 < p.χ) :
    0 < chiPosSupercriticalFloorThreshold p := by
  unfold chiPosSupercriticalFloorThreshold
  have hq := chiPosSupercriticalQ_pos p
  have hα : 0 < p.α := zero_lt_one.trans_le p.hα
  exact Real.rpow_pos_of_pos (div_pos (mul_pos hχ hq) hα)
    (1 / chiPosSupercriticalD p)
theorem chiPosSupercriticalFloorThreshold_rpow_d
    {p : CMParams} (hχ : 0 < p.χ)
    (hsuper : p.m + p.γ - 1 < p.α) :
    chiPosSupercriticalFloorThreshold p ^ chiPosSupercriticalD p =
      p.χ * chiPosSupercriticalQ p / p.α := by
  have hbase : 0 ≤ p.χ * chiPosSupercriticalQ p / p.α := by
    exact div_nonneg (mul_nonneg hχ.le (chiPosSupercriticalQ_pos p).le)
      (zero_le_one.trans p.hα)
  have hd := chiPosSupercriticalD_pos hsuper
  unfold chiPosSupercriticalFloorThreshold
  rw [one_div, Real.rpow_inv_rpow hbase hd.ne']
theorem chiPosSupercriticalFloorThreshold_lt_one
    {p : CMParams} (hχ : 0 < p.χ) (hχhalf : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α) :
    chiPosSupercriticalFloorThreshold p < 1 := by
  have hq : 0 < chiPosSupercriticalQ p := chiPosSupercriticalQ_pos p
  have hα : 0 < p.α := zero_lt_one.trans_le p.hα
  have hqα : chiPosSupercriticalQ p < p.α := by
    simpa [chiPosSupercriticalQ] using hsuper
  have hbase0 : 0 ≤ p.χ * chiPosSupercriticalQ p / p.α := by
    positivity
  have hbaseχ : p.χ * chiPosSupercriticalQ p / p.α < p.χ := by
    rw [div_lt_iff₀ hα]
    nlinarith
  have hbase1 : p.χ * chiPosSupercriticalQ p / p.α < 1 :=
    hbaseχ.trans (by linarith)
  exact Real.rpow_lt_one hbase0 hbase1
    (one_div_pos.mpr (chiPosSupercriticalD_pos hsuper))
/-- General expansion of the floor residual into the three relevant powers. -/
theorem chiPosFloorGap_supercritical_expansion
    (p : CMParams) {M x : ℝ} (hx : 0 < x) :
    chiPosFloorGap p M x =
      1 - x ^ p.α - p.χ * M ^ p.γ * x ^ (p.m - 1) +
        p.χ * x ^ chiPosSupercriticalQ p := by
  have hpow : x ^ (p.m - 1) * x ^ p.γ =
      x ^ chiPosSupercriticalQ p := by
    rw [← Real.rpow_add hx]
    congr 1
    unfold chiPosSupercriticalQ
    ring
  unfold chiPosFloorGap
  rw [mul_sub, hpow]
  ring
/-- The sharp equilibrium height bound makes the below-threshold floor
reserve positive. -/
theorem chiPosSupercriticalFloorReserve_pos
    {p : CMParams} (hχ0 : 0 ≤ p.χ) (hχhalf : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    {M : ℝ} (hM1 : 1 ≤ M) (hMα : M ^ p.α < 2) :
    0 < chiPosSupercriticalFloorReserve p M := by
  have hγα : p.γ ≤ p.α := by
    linarith [p.hm]
  have hMγα : M ^ p.γ ≤ M ^ p.α :=
    Real.rpow_le_rpow_of_exponent_le hM1 hγα
  unfold chiPosSupercriticalFloorReserve
  nlinarith [mul_nonneg hχ0 (Real.rpow_nonneg (zero_le_one.trans hM1) p.γ)]
/-- Below the monotonicity threshold the floor residual is strictly larger
than its reserve. -/
theorem chiPosSupercriticalFloorReserve_lt_gap
    {p : CMParams} (hχ : 0 < p.χ) (hχhalf : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    {M x : ℝ} (hM0 : 0 ≤ M) (hx : 0 < x)
    (hxθ : x ≤ chiPosSupercriticalFloorThreshold p) :
    chiPosSupercriticalFloorReserve p M < chiPosFloorGap p M x := by
  let q : ℝ := chiPosSupercriticalQ p
  let d : ℝ := chiPosSupercriticalD p
  let θ : ℝ := chiPosSupercriticalFloorThreshold p
  have hθ1 : θ < 1 := by
    exact chiPosSupercriticalFloorThreshold_lt_one hχ hχhalf hsuper
  have hx1 : x < 1 := hxθ.trans_lt hθ1
  have hs0 : (0 : ℝ) ≤ p.m - 1 := sub_nonneg.mpr p.hm
  have hxs1 : x ^ (p.m - 1) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hx.le hx1.le hs0
  have hd : 0 < d := chiPosSupercriticalD_pos hsuper
  have hxdθ : x ^ d ≤ θ ^ d :=
    Real.rpow_le_rpow hx.le hxθ hd.le
  have hθd : θ ^ d = p.χ * q / p.α := by
    simpa [θ, d, q] using
      chiPosSupercriticalFloorThreshold_rpow_d hχ hsuper
  have hqα : q < p.α := by
    simpa [q, chiPosSupercriticalQ] using hsuper
  have hα : 0 < p.α := zero_lt_one.trans_le p.hα
  have hθdχ : θ ^ d < p.χ := by
    rw [hθd, div_lt_iff₀ hα]
    nlinarith
  have hxdχ : x ^ d < p.χ := hxdθ.trans_lt hθdχ
  have hq0 : 0 < q := by simpa [q] using chiPosSupercriticalQ_pos p
  have hxq : 0 < x ^ q := Real.rpow_pos_of_pos hx q
  have hMγ : 0 ≤ M ^ p.γ := Real.rpow_nonneg hM0 p.γ
  have hsplit : x ^ p.α = x ^ q * x ^ d := by
    rw [← Real.rpow_add hx]
    congr 1
    dsimp [q, d]
    unfold chiPosSupercriticalD
    ring
  rw [chiPosFloorGap_supercritical_expansion p hx]
  unfold chiPosSupercriticalFloorReserve
  change 1 - p.χ * M ^ p.γ <
    1 - x ^ p.α - p.χ * M ^ p.γ * x ^ (p.m - 1) + p.χ * x ^ q
  rw [hsplit]
  have hreserveTerm :
      0 ≤ p.χ * M ^ p.γ * (1 - x ^ (p.m - 1)) := by
    exact mul_nonneg
      (mul_nonneg hχ.le (Real.rpow_nonneg hM0 p.γ))
      (sub_nonneg.mpr hxs1)
  have hpowerTerm : 0 < x ^ q * (p.χ - x ^ d) := by
    exact mul_pos hxq (sub_pos.mpr hxdχ)
  nlinarith
/-- Derivative of the supercritical floor residual at a positive point. -/
theorem chiPosFloorGap_hasDerivAt_supercritical
    (p : CMParams) (M : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (chiPosFloorGap p M)
      (-p.α * x ^ (p.α - 1) -
          p.χ * M ^ p.γ * (p.m - 1) * x ^ (p.m - 2) +
        p.χ * chiPosSupercriticalQ p *
          x ^ (chiPosSupercriticalQ p - 1)) x := by
  have hα : HasDerivAt (fun y : ℝ => y ^ p.α)
      (p.α * x ^ (p.α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hm : HasDerivAt (fun y : ℝ => y ^ (p.m - 1))
      ((p.m - 1) * x ^ (p.m - 2)) x := by
    refine (Real.hasDerivAt_rpow_const
      (x := x) (p := p.m - 1) (Or.inl hx.ne')).congr_deriv ?_
    ring_nf
  have hq : HasDerivAt (fun y : ℝ => y ^ chiPosSupercriticalQ p)
      (chiPosSupercriticalQ p *
        x ^ (chiPosSupercriticalQ p - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  let f : ℝ → ℝ := fun y =>
    1 - y ^ p.α - p.χ * M ^ p.γ * y ^ (p.m - 1) +
      p.χ * y ^ chiPosSupercriticalQ p
  have hf : HasDerivAt f
      (-p.α * x ^ (p.α - 1) -
          p.χ * M ^ p.γ * (p.m - 1) * x ^ (p.m - 2) +
        p.χ * chiPosSupercriticalQ p *
          x ^ (chiPosSupercriticalQ p - 1)) x := by
    dsimp [f]
    refine ((((hasDerivAt_const x (1 : ℝ)).sub hα).sub
      (hm.const_mul (p.χ * M ^ p.γ))).add (hq.const_mul p.χ)).congr_deriv ?_
    ring
  have heq : chiPosFloorGap p M =ᶠ[nhds x] f := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact chiPosFloorGap_supercritical_expansion p hy
  exact hf.congr_of_eventuallyEq heq
/-- Above the explicit threshold the floor residual is strictly decreasing. -/
theorem chiPosFloorGap_strictAntiOn_threshold_one
    {p : CMParams} (hχ : 0 < p.χ) (hχhalf : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    {M : ℝ} (hM0 : 0 ≤ M) :
    StrictAntiOn (chiPosFloorGap p M)
      (Set.Icc (chiPosSupercriticalFloorThreshold p) 1) := by
  have _ := hχhalf
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (chiPosFloorGap_continuous p M).continuousOn
  intro x hxint
  rw [interior_Icc] at hxint
  let q : ℝ := chiPosSupercriticalQ p
  let d : ℝ := chiPosSupercriticalD p
  let θ : ℝ := chiPosSupercriticalFloorThreshold p
  have hθ0 : 0 < θ := by
    simpa [θ] using chiPosSupercriticalFloorThreshold_pos hχ
  have hx0 : 0 < x := hθ0.trans hxint.1
  have hd : 0 < d := chiPosSupercriticalD_pos hsuper
  have hθd : θ ^ d = p.χ * q / p.α := by
    simpa [θ, d, q] using
      chiPosSupercriticalFloorThreshold_rpow_d hχ hsuper
  have hxd : θ ^ d < x ^ d :=
    Real.rpow_lt_rpow hθ0.le hxint.1 hd
  have hα : 0 < p.α := zero_lt_one.trans_le p.hα
  have hcoef : p.χ * q < p.α * x ^ d := by
    rw [hθd] at hxd
    have := mul_lt_mul_of_pos_left hxd hα
    field_simp at this
    exact this
  have hxq : 0 < x ^ (q - 1) := Real.rpow_pos_of_pos hx0 _
  have hlead :
      p.χ * q * x ^ (q - 1) < p.α * x ^ (p.α - 1) := by
    have hmul := mul_lt_mul_of_pos_right hcoef hxq
    have hsplit : x ^ (p.α - 1) = x ^ (q - 1) * x ^ d := by
      rw [← Real.rpow_add hx0]
      congr 1
      dsimp [q, d]
      unfold chiPosSupercriticalD
      ring
    rw [hsplit]
    nlinarith
  have htail :
      0 ≤ p.χ * M ^ p.γ * (p.m - 1) * x ^ (p.m - 2) := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg hχ.le (Real.rpow_nonneg hM0 p.γ))
        (sub_nonneg.mpr p.hm))
      (Real.rpow_nonneg hx0.le _)
  rw [(chiPosFloorGap_hasDerivAt_supercritical p M hx0).deriv]
  change -p.α * x ^ (p.α - 1) -
      p.χ * M ^ p.γ * (p.m - 1) * x ^ (p.m - 2) +
    p.χ * q * x ^ (q - 1) < 0
  linarith
/-- A capped floor is a weighted subsolution whenever its endpoint residual
is bounded above by every residual traversed by the barrier. -/
theorem chiZeroKPPFloor_weighted_subsolution_of_gap_mono
    {p : CMParams} {M C L t : ℝ}
    (hC : 0 < C) (hCL : C < L)
    (hgap : 0 < chiPosFloorGap p M L)
    (hgapMono : ∀ B ∈ Set.Icc C L,
      chiPosFloorGap p M L ≤ chiPosFloorGap p M B)
    (ht : 0 ≤ t) :
    deriv (chiZeroKPPFloor C L (chiPosRectangleFloorRate p M C L)) t +
        p.χ * (chiZeroKPPFloor C L
          (chiPosRectangleFloorRate p M C L) t) ^ p.m *
          (M ^ p.γ - (chiZeroKPPFloor C L
            (chiPosRectangleFloorRate p M C L) t) ^ p.γ) ≤
      reactionFun p.α
        (chiZeroKPPFloor C L (chiPosRectangleFloorRate p M C L) t) := by
  let lam : ℝ := chiPosRectangleFloorRate p M C L
  let B : ℝ := chiZeroKPPFloor C L lam t
  have hlam : 0 < lam := chiPosRectangleFloorRate_pos hC hCL hgap
  have hBderiv : deriv (chiZeroKPPFloor C L lam) t = lam * (L - B) := by
    simpa [B] using (chiZeroKPPFloor_hasDerivAt C L lam t).deriv
  have hBge : C ≤ B := chiZeroKPPFloor_ge_start hCL.le hlam.le ht
  have hBle : B ≤ L := chiZeroKPPFloor_le_target hCL.le
  have hBpos : 0 < B := hC.trans_le hBge
  have hgapMonoB : chiPosFloorGap p M L ≤ chiPosFloorGap p M B :=
    hgapMono B ⟨hBge, hBle⟩
  have htime : lam * (L - B) ≤ lam * (L - C) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hBge L) hlam.le
  have hbudget : lam * (L - C) ≤ C * chiPosFloorGap p M L := by
    simpa [lam] using chiPosRectangleFloorRate_mul_gap_le hC hCL hgap
  have hprod : C * chiPosFloorGap p M L ≤ B * chiPosFloorGap p M B := by
    calc
      C * chiPosFloorGap p M L ≤ B * chiPosFloorGap p M L :=
        mul_le_mul_of_nonneg_right hBge hgap.le
      _ ≤ B * chiPosFloorGap p M B :=
        mul_le_mul_of_nonneg_left hgapMonoB hBpos.le
  have hweighted : B * chiPosFloorGap p M B =
      reactionFun p.α B - p.χ * B ^ p.m * (M ^ p.γ - B ^ p.γ) := by
    have hm : B * B ^ (p.m - 1) = B ^ p.m :=
      mul_rpow_sub_one p.m p.hm hBpos.le
    unfold chiPosFloorGap reactionFun
    calc
      B * (1 - B ^ p.α -
          p.χ * (B ^ (p.m - 1) * (M ^ p.γ - B ^ p.γ))) =
          B * (1 - B ^ p.α) -
            p.χ * (B * B ^ (p.m - 1)) * (M ^ p.γ - B ^ p.γ) := by ring
      _ = B * (1 - B ^ p.α) -
          p.χ * B ^ p.m * (M ^ p.γ - B ^ p.γ) := by rw [hm]
  change deriv (chiZeroKPPFloor C L lam) t +
      p.χ * B ^ p.m * (M ^ p.γ - B ^ p.γ) ≤ reactionFun p.α B
  rw [hBderiv]
  linarith [htime, hbudget, hprod, hweighted]
/-- The raw floor target is below every residual traversed from the old floor. -/
theorem ChiPosSupercriticalRectangleRoundTargets.floor_gap_le_on
    {p : CMParams} {ell M δ C : ℝ}
    (r : ChiPosSupercriticalRectangleRoundTargets p ell M δ)
    (hχ : 0 < p.χ) (hχhalf : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    (hC : 0 < C) (hM0 : 0 ≤ M) :
    ∀ B ∈ Set.Icc C r.Lraw,
      chiPosFloorGap p M r.Lraw ≤ chiPosFloorGap p M B := by
  intro B hB
  let θ : ℝ := chiPosSupercriticalFloorThreshold p
  by_cases hBθ : B ≤ θ
  · exact (r.floor_raw_margin_lt_reserve.trans
      (chiPosSupercriticalFloorReserve_lt_gap hχ hχhalf hsuper hM0
        (hC.trans_le hB.1) hBθ)).le
  · have hθB : θ < B := lt_of_not_ge hBθ
    by_cases hEq : B = r.Lraw
    · simp [hEq]
    · have hBL : B < r.Lraw := lt_of_le_of_ne hB.2 hEq
      exact (chiPosFloorGap_strictAntiOn_threshold_one hχ hχhalf hsuper hM0
        ⟨hθB.le, hB.2.trans r.Lraw_le_one⟩
        ⟨r.threshold_lt_L.le.trans r.L_lt_Lraw.le, r.Lraw_le_one⟩
        hBL).le
theorem chiPosEquilibriumCeiling_lt
    {p : CMParams} (hχ : 0 < p.χ)
    (hsuper : p.m + p.γ - 1 < p.α) :
    1 < chiPosEquilibriumCeiling p := by
  have hM1 := chiPosEquilibriumCeiling_one_le p hχ.le hsuper
  have heq := chiPosEquilibriumCeiling_eq_zero p hχ.le hsuper
  have hne : chiPosEquilibriumCeiling p ≠ 1 := by
    intro hEq
    rw [hEq, chiPosEquilibriumEq_one] at heq
    linarith
  exact lt_of_le_of_ne hM1 hne.symm
/-- A height immediately above the exact equilibrium retains both the sharp
power bound and a positive ceiling margin at the floor threshold. -/
theorem exists_chiPos_supercritical_seed_height
    (p : CMParams) (hχ : 0 < p.χ) (hχhalf : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α) :
    ∃ M, chiPosEquilibriumCeiling p < M ∧ M ^ p.α < 2 ∧
      0 < chiPosCeilingGap p (chiPosSupercriticalFloorThreshold p) M := by
  let Mstar : ℝ := chiPosEquilibriumCeiling p
  let θ : ℝ := chiPosSupercriticalFloorThreshold p
  have hMstar1 : 1 ≤ Mstar := by
    dsimp [Mstar]
    exact chiPosEquilibriumCeiling_one_le p hχ.le hsuper
  have hMstar0 : 0 < Mstar := zero_lt_one.trans_le hMstar1
  have hMstarEq : chiPosEquilibriumEq p Mstar = 0 := by
    dsimp [Mstar]
    exact chiPosEquilibriumCeiling_eq_zero p hχ.le hsuper
  have hMstarPow : Mstar ^ p.α < 2 :=
    chiPos_equilibrium_rpow_alpha_lt_two p hχ.le hχhalf hsuper
      hMstar1 hMstarEq
  have hθ0 : 0 < θ := by
    simpa [θ] using chiPosSupercriticalFloorThreshold_pos hχ
  have hgapStar : 0 < chiPosCeilingGap p θ Mstar :=
    chiPosCeilingGap_pos_at_equilibrium p hMstar0 hχ hθ0 hMstarEq
  have hpowEventually : ∀ᶠ M : ℝ in nhds Mstar, M ^ p.α < 2 :=
    (Real.continuous_rpow_const (zero_le_one.trans p.hα)).continuousAt.eventually
      (Iio_mem_nhds hMstarPow)
  have hgapEventually : ∀ᶠ M : ℝ in nhds Mstar,
      0 < chiPosCeilingGap p θ M :=
    (chiPosCeilingGap_continuous p θ).continuousAt.eventually
      (Ioi_mem_nhds hgapStar)
  have hboth : {M : ℝ | M ^ p.α < 2 ∧
      0 < chiPosCeilingGap p θ M} ∈ nhds Mstar := by
    filter_upwards [hpowEventually, hgapEventually] with M hpow hgap
    exact ⟨hpow, hgap⟩
  rcases mem_nhds_iff_exists_Ioo_subset.mp hboth with
    ⟨lo, hi, hMmem, hsub⟩
  let M : ℝ := (Mstar + hi) / 2
  have hMstarM : Mstar < M := by
    dsimp [M]
    linarith [hMmem.2]
  have hMhi : M < hi := by
    dsimp [M]
    linarith [hMmem.2]
  have hloM : lo < M := hMmem.1.trans hMstarM
  have hprops := hsub ⟨hloM, hMhi⟩
  exact ⟨M, hMstarM, hprops.1, hprops.2⟩
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology Set Real Function
open Chemotaxis

theorem solution
    (p : CMParams) (hchi : 0 < p.χ) (hchi_half : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hpositive : UniformlyPositive u₀.1) :
    Nonempty (ChiPosWholeLineSupercriticalRectangle p
      (wholeLineCauchyGlobalU p u₀)) := by
  let θ : ℝ := chiPosSupercriticalFloorThreshold p
  let Mstar : ℝ := chiPosEquilibriumCeiling p
  obtain ⟨M, hMstarM, hMα, hceilingθM⟩ :=
    exists_chiPos_supercritical_seed_height p hchi hchi_half hsuper
  have hMstar1 : 1 < Mstar := by
    dsimp [Mstar]
    exact chiPosEquilibriumCeiling_lt hchi hsuper
  have hM1 : 1 < M := hMstar1.trans hMstarM
  have hθ0 : 0 < θ := by
    simpa [θ] using chiPosSupercriticalFloorThreshold_pos hchi
  have hθ1 : θ < 1 := by
    simpa [θ] using
      chiPosSupercriticalFloorThreshold_lt_one hchi hchi_half hsuper
  have hreserve : 0 < chiPosSupercriticalFloorReserve p M :=
    chiPosSupercriticalFloorReserve_pos hchi.le hchi_half hsuper hM1.le hMα
  have hfloorθM : 0 < chiPosFloorGap p M θ :=
    hreserve.trans
      (chiPosSupercriticalFloorReserve_lt_gap hchi hchi_half hsuper
        (zero_le_one.trans hM1.le) hθ0 le_rfl)
  obtain ⟨targets⟩ := exists_chiPos_supercritical_rectangle_round_targets
    hchi hchi_half hsuper hθ0 hθ1 hM1 hMα hfloorθM hceilingθM
      (by norm_num : (0 : ℝ) < 1)
  have hceilingLM : 0 < chiPosCeilingGap p targets.L M :=
    hceilingθM.trans_le
      (chiPosCeilingGap_mono_resolver_floor hchi.le hθ0.le
        targets.threshold_lt_L.le (zero_le_one.trans hM1.le))
  let G : ℝ := max Mstar ‖u₀‖
  have hG : 0 ≤ G :=
    (zero_lt_one.trans hMstar1).le.trans (le_max_left Mstar ‖u₀‖)
  have hglobal : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x,
      wholeLineCauchyGlobalU p u₀ t x ≤ G := by
    intro t ht x
    exact wholeLineCauchyGlobal_le_max_equilibriumCeiling_of_chi_pos_supercritical
      p hchi hsuper u₀ hu₀ ht x
  have hleft : StrictlyPositiveAtLeft u₀.1 :=
    hpositive.strictlyPositiveAtLeft
  rcases hpositive with ⟨d₀, hd₀, hd₀le⟩
  let C₀ : ℝ := d₀ / 2
  have hC₀ : 0 < C₀ := by dsimp [C₀]; linarith
  have hd₀norm : d₀ ≤ ‖u₀‖ :=
    (hd₀le 0).trans (WholeLineBUC.apply_le_norm u₀ 0)
  have hC₀G : C₀ ≤ G := by
    calc
      C₀ = d₀ / 2 := rfl
      _ ≤ d₀ := by linarith
      _ ≤ ‖u₀‖ := hd₀norm
      _ ≤ G := le_max_right Mstar ‖u₀‖
  obtain ⟨tau, htau, htrace⟩ :=
    wholeLineCauchyGlobal_hasUniformInitialTrace p u₀ C₀ hC₀
  let t₀ : ℝ := tau / 2
  have ht₀ : 0 < t₀ := by dsimp [t₀]; linarith
  have ht₀tau : t₀ < tau := by dsimp [t₀]; linarith
  have hUfloor₀ : ∀ x, C₀ ≤ wholeLineCauchyGlobalU p u₀ t₀ x := by
    intro x
    have hclose := htrace t₀ x ht₀.le ht₀tau
    have hlower := neg_lt_of_abs_lt hclose
    have hdatum := hd₀le x
    dsimp [C₀] at hlower ⊢
    linarith
  let decayData := wholeLineCauchyGlobal_positiveRestartData
    p hregime u₀ hu₀ hleft ht₀ hglobal
  let decayRate : ℝ := chiPosDecayFloorRate p G
  let decayBarrier : ℝ → ℝ := chiPosDecayFloor C₀ decayRate
  have hdecayRate : 0 < decayRate :=
    chiPosDecayFloorRate_pos hchi.le hG
  have hdecayRange : ∀ s, 0 ≤ s →
      decayBarrier s ∈ Set.Icc (0 : ℝ) G := by
    intro s hs
    exact ⟨(chiPosDecayFloor_pos hC₀).le,
      (chiPosDecayFloor_le_start hC₀.le hdecayRate.le hs).trans hC₀G⟩
  have hdecayAll : ∀ s, 0 ≤ s → ∀ x,
      decayBarrier s ≤ decayData.q s x := by
    apply decayData.ge_of_weighted_subsolution
      (Dup := G ^ p.γ) (b := decayBarrier) hchi hG
    · rw [continuous_iff_continuousAt]
      intro s
      exact (chiPosDecayFloor_hasDerivAt C₀ decayRate s).continuousAt
    · exact hdecayRange
    · intro x
      rw [show decayBarrier 0 = C₀ by simp [decayBarrier]]
      rw [decayData.eq_global (s := 0) le_rfl x]
      simpa using hUfloor₀ x
    · intro s hs
      exact (chiPosDecayFloor_hasDerivAt
        C₀ decayRate s).differentiableAt.hasDerivAt
    · intro s x hs
      exact decayData.frozenElliptic_le_of_le
        (M := G) (s := s) (x := x) hG
        (fun _r hr y => (decayData.mem_Icc hr y).2) hs
    · intro s hs
      exact chiPosDecayFloor_weighted_subsolution hchi.le hG hC₀ hC₀G hs.le
  have hlimsup :=
    wholeLineCauchyGlobal_uniformLimsupLe_equilibriumCeiling_of_chi_pos_supercritical
      p hchi hsuper u₀ hu₀
  have hMgap : 0 < M - Mstar := sub_pos.mpr hMstarM
  obtain ⟨Tupper, hTupper⟩ := eventually_atTop.1 (hlimsup _ hMgap)
  let t₁ : ℝ := max Tupper t₀
  have ht₁ : 0 < t₁ := ht₀.trans_le (le_max_right Tupper t₀)
  have hTupper_t₁ : Tupper ≤ t₁ := le_max_left Tupper t₀
  have ht₀_t₁ : t₀ ≤ t₁ := le_max_right Tupper t₀
  let s₁ : ℝ := t₁ - t₀
  have hs₁ : 0 ≤ s₁ := sub_nonneg.mpr ht₀_t₁
  have hdecayAt := hdecayAll s₁ hs₁ 0
  have hdecayAtPhysical : decayBarrier s₁ ≤
      wholeLineCauchyGlobalU p u₀ t₁ 0 := by
    rw [decayData.eq_global hs₁ 0] at hdecayAt
    have heq : t₀ + s₁ = t₁ := by dsimp [s₁]; ring
    simpa [heq] using hdecayAt
  let C₁ : ℝ := min (decayBarrier s₁ / 2) (θ / 2)
  have hdecayS₁ : 0 < decayBarrier s₁ := chiPosDecayFloor_pos hC₀
  have hC₁ : 0 < C₁ := by
    dsimp [C₁]
    exact lt_min (half_pos hdecayS₁) (half_pos hθ0)
  have hC₁_decay : C₁ ≤ decayBarrier s₁ := by
    have hhalf : C₁ ≤ decayBarrier s₁ / 2 := by
      dsimp [C₁]
      exact min_le_left _ _
    linarith
  have hC₁θ : C₁ < θ := by
    have hhalf : C₁ ≤ θ / 2 := by
      dsimp [C₁]
      exact min_le_right _ _
    linarith
  have hC₁Lraw : C₁ < targets.Lraw :=
    hC₁θ.trans (targets.threshold_lt_L.trans targets.L_lt_Lraw)
  let H : ℝ := max G M
  have hH : 0 ≤ H := hG.trans (le_max_left G M)
  have hMH : M ≤ H := le_max_right G M
  have hglobalH : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x,
      wholeLineCauchyGlobalU p u₀ t x ≤ H := by
    intro t ht x
    exact (hglobal ht x).trans (le_max_left G M)
  let seedData := wholeLineCauchyGlobal_positiveRestartData
    p hregime u₀ hu₀ hleft ht₁ hglobalH
  have hseedDataM : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ x,
      seedData.q s x ≤ M := by
    intro s hs x
    rw [seedData.eq_global hs x]
    have ht : Tupper ≤ t₁ + s :=
      hTupper_t₁.trans (le_add_of_nonneg_right hs)
    have := hTupper (t₁ + s) ht x
    simpa [Mstar] using this
  let seedRate : ℝ := chiPosRectangleFloorRate p M C₁ targets.Lraw
  let seedBarrier : ℝ → ℝ := chiZeroKPPFloor C₁ targets.Lraw seedRate
  have hseedRate : 0 < seedRate :=
    chiPosRectangleFloorRate_pos hC₁ hC₁Lraw targets.floor_raw_margin
  have hseedRange : ∀ s, 0 ≤ s →
      seedBarrier s ∈ Set.Icc (0 : ℝ) H := by
    intro s hs
    have hge : C₁ ≤ seedBarrier s :=
      chiZeroKPPFloor_ge_start hC₁Lraw.le hseedRate.le hs
    have hle : seedBarrier s ≤ targets.Lraw :=
      chiZeroKPPFloor_le_target hC₁Lraw.le
    exact ⟨hC₁.le.trans hge,
      hle.trans (targets.Lraw_le_one.trans (hM1.le.trans hMH))⟩
  have hseedAll : ∀ s, 0 ≤ s → ∀ x,
      seedBarrier s ≤ seedData.q s x := by
    apply seedData.ge_of_coupled_subsolution
      (Dup := M ^ p.γ) (b := seedBarrier) hchi hH
    · rw [continuous_iff_continuousAt]
      intro s
      exact (chiZeroKPPFloor_hasDerivAt C₁ targets.Lraw seedRate s).continuousAt
    · exact hseedRange
    · intro x
      rw [show seedBarrier 0 = C₁ by simp [seedBarrier]]
      rw [seedData.eq_global (s := 0) le_rfl x]
      have hdecayAtX := hdecayAll s₁ hs₁ x
      rw [decayData.eq_global hs₁ x] at hdecayAtX
      have heq : t₀ + s₁ = t₁ := by dsimp [s₁]; ring
      rw [heq] at hdecayAtX
      simpa only [add_zero] using hC₁_decay.trans hdecayAtX
    · intro s hs
      exact (chiZeroKPPFloor_hasDerivAt
        C₁ targets.Lraw seedRate s).differentiableAt.hasDerivAt
    · intro s x hs
      exact seedData.frozenElliptic_le_of_le
        (M := M) (s := s) (x := x)
        (zero_le_one.trans hM1.le) hseedDataM hs
    · intro s hs
      exact chiZeroKPPFloor_weighted_subsolution_of_gap_mono
        hC₁ hC₁Lraw targets.floor_raw_margin
        (targets.floor_gap_le_on hchi hchi_half hsuper hC₁
          (zero_le_one.trans hM1.le)) hs.le
  have hseedTend : Tendsto seedBarrier atTop (nhds targets.Lraw) :=
    chiZeroKPPFloor_tendsto_target hseedRate
  have hseedNhd : Set.Ioi targets.L ∈ nhds targets.Lraw :=
    Ioi_mem_nhds targets.L_lt_Lraw
  obtain ⟨Sseed, hSseed⟩ := eventually_atTop.1
    (hseedTend.eventually hseedNhd)
  let sseed : ℝ := max Sseed 0
  have hsseed : 0 ≤ sseed := le_max_right Sseed 0
  have hS_sseed : Sseed ≤ sseed := le_max_left Sseed 0
  refine ⟨
    { ell := targets.L
      M := M
      start := t₁ + sseed
      ell_pos := hθ0.trans targets.threshold_lt_L
      ell_lt_one := targets.L_lt_Lraw.trans_le targets.Lraw_le_one
      one_lt_M := hM1
      floor_margin :=
        targets.floor_raw_margin.trans
          ((chiPosFloorGap_strictAntiOn_threshold_one hchi hchi_half hsuper
            (zero_le_one.trans hM1.le))
            ⟨targets.threshold_lt_L.le,
              (targets.L_lt_Lraw.trans_le targets.Lraw_le_one).le⟩
            ⟨targets.threshold_lt_L.le.trans targets.L_lt_Lraw.le,
              targets.Lraw_le_one⟩ targets.L_lt_Lraw)
      ceiling_margin := hceilingLM
      M_rpow_alpha_lt_two := hMα
      bounds := ?_ }⟩
  intro t ht x
  let s : ℝ := t - t₁
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hss : sseed ≤ s := by dsimp [s]; linarith
  have hlowerBarrier : targets.L ≤ seedBarrier s :=
    (hSseed s (hS_sseed.trans hss)).le
  have hlowerComp := hseedAll s hs x
  have heq : t₁ + s = t := by dsimp [s]; ring
  rw [seedData.eq_global hs x, heq] at hlowerComp
  have hupper : wholeLineCauchyGlobalU p u₀ t x ≤ M := by
    have htUpper : Tupper ≤ t := hTupper_t₁.trans (by linarith)
    have := hTupper t htUpper x
    simpa [Mstar] using this
  exact ⟨hlowerBarrier.trans hlowerComp, hupper⟩
