-- Prove2me | solution 1 for Chemotaxis.Paper1.exists_initial_chiPosWholeLineRectangle
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:23:42.077332+00:00
-- url     : https://prove2.me/submissions/2a2988d1-d14e-4a5a-bf94-5dc9756ee541

import Definitions.hex_c2.hex_d5.Def_Chemotaxis_Paper1_WholeLineChiPosCanonicalRestartNatural
import Definitions.hex_3c.hex_41.Def_Chemotaxis_Paper1_WholeLineChiPosDecayFloorNatural
import Definitions.hex_ad.hex_79.Def_Chemotaxis_Paper1_WholeLineChiPosRectangleSqueeze
import Definitions.hex_3f.hex_e0.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityChiZeroKPPFloorNatural
import Mathlib
import Theorems.hex_60.hex_74.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_chiPosCeiling_Ico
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
open Filter Topology
namespace Chemotaxis.Paper1
noncomputable section
/-- Strictly positive sensitivity pushes the positive-branch normalization above
`1`. -/
theorem one_lt_MChi_of_chi_pos_lt_one
    (p : CMParams) (hχ_pos : 0 < p.χ) (hχ_lt : p.χ < 1) :
    1 < MChi p := by
  have hden_pos : 0 < 1 - p.χ := by linarith
  have hbase_gt : 1 < 1 / (1 - p.χ) := by
    rw [lt_div_iff₀ hden_pos]
    linarith
  have hα_pos : 0 < p.α := lt_of_lt_of_le zero_lt_one p.hα
  have hexp_pos : 0 < 1 / p.α := div_pos one_pos hα_pos
  rw [MChi_eq_rpow_of_chi_pos p hχ_pos]
  exact Real.one_lt_rpow hbase_gt hexp_pos
end
end Chemotaxis.Paper1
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
open Filter Topology Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyChiPosCeiling_zero (p : CMParams) (C : ℝ) :
    wholeLineCauchyChiPosCeiling p C 0 = C := by
  simp [wholeLineCauchyChiPosCeiling]
theorem wholeLineCauchyChiPosCeiling_MChi_le
    {p : CMParams} {C : ℝ} (hC : MChi p ≤ C) (t : ℝ) :
    MChi p ≤ wholeLineCauchyChiPosCeiling p C t := by
  unfold wholeLineCauchyChiPosCeiling
  have hmul : 0 ≤ (C - MChi p) * Real.exp (-p.α * t) :=
    mul_nonneg (sub_nonneg.mpr hC) (Real.exp_nonneg _)
  linarith
theorem wholeLineCauchyChiPosCeiling_le
    {p : CMParams} {C t : ℝ} (hC : MChi p ≤ C) (ht : 0 ≤ t) :
    wholeLineCauchyChiPosCeiling p C t ≤ C := by
  have hexp : Real.exp (-p.α * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [p.hα]
  unfold wholeLineCauchyChiPosCeiling
  nlinarith [sub_nonneg.mpr hC, Real.exp_pos (-p.α * t)]
theorem wholeLineCauchyChiPosCeiling_restart (p : CMParams) (C a s : ℝ) :
    wholeLineCauchyChiPosCeiling p (wholeLineCauchyChiPosCeiling p C a) s =
      wholeLineCauchyChiPosCeiling p C (a + s) := by
  simp only [wholeLineCauchyChiPosCeiling]
  have hexp : Real.exp (-p.α * a) * Real.exp (-p.α * s) = Real.exp (-p.α * (a + s)) := by
    rw [← Real.exp_add]; ring_nf
  have : (C - MChi p) * Real.exp (-p.α * a) * Real.exp (-p.α * s) =
         (C - MChi p) * Real.exp (-p.α * (a + s)) := by
    rw [mul_assoc, hexp]
  linarith
/-- Time continuity passes the chiPos ceiling to the closed construction
endpoint.  Mirrors `wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Icc`. -/
theorem wholeLineCauchyBUCMildFixedPoint_chiPosCeiling_Icc
    (p : CMParams) (hχ_pos : 0 < p.χ) (hχ_lt : p.χ < 1)
    (halpha : p.α = p.m + p.γ - 1)
    {M T C : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    (hC : MChi p ≤ C) (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineBUCTrajectoryExtend hT.le
        (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall) t).1 x ≤
          wholeLineCauchyChiPosCeiling p C t := by
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall
  have hIco := wholeLineCauchyBUCMildFixedPoint_chiPosCeiling_Ico
    p hχ_pos hχ_lt halpha hM hT u₀ hsmall hstrip hC hinit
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
      wholeLineCauchyChiPosCeiling p C s
  have hfcont : Continuous f := by
    have hucont : Continuous (fun s =>
        (wholeLineBUCTrajectoryExtend hT.le U s).1 x) :=
      hjoint.comp (continuous_id.prodMk continuous_const)
    have hbcont : Continuous (wholeLineCauchyChiPosCeiling p C) := by
      change Continuous fun t =>
        MChi p + (C - MChi p) * Real.exp (-p.α * t)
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
theorem wholeLineCauchyStepChiPosCeiling_MChi_le
    (p : CMParams) (u₀ : WholeLineBUC) {C : ℝ} (hC : MChi p ≤ C) (n : ℕ) :
    MChi p ≤ wholeLineCauchyStepChiPosCeiling p u₀ C n :=
  wholeLineCauchyChiPosCeiling_MChi_le hC _
theorem wholeLineCauchyStepChiPosCeiling_succ
    (p : CMParams) (u₀ : WholeLineBUC) (C : ℝ) (n : ℕ) :
    wholeLineCauchyChiPosCeiling p
        (wholeLineCauchyStepChiPosCeiling p u₀ C n)
        (wholeLineCauchyGlobalStep p u₀) =
      wholeLineCauchyStepChiPosCeiling p u₀ C (n + 1) := by
  rw [wholeLineCauchyStepChiPosCeiling, wholeLineCauchyChiPosCeiling_restart]
  unfold wholeLineCauchyStepChiPosCeiling
  congr 1
  push_cast [Nat.cast_add, Nat.cast_one]
  ring
/-- The chiPos ceiling is propagated through every recursive restart datum and
every complete canonical segment.
Mirrors `wholeLineCauchyGlobalDatum_segment_le_expCeiling`. -/
theorem wholeLineCauchyGlobalDatum_segment_le_chiPosCeiling
    (p : CMParams) (hχ_pos : 0 < p.χ) (hχ_lt : p.χ < 1)
    (halpha : p.α = p.m + p.γ - 1)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (C : ℝ) (hC : MChi p ≤ C) (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ n,
      (∀ x, (wholeLineCauchyGlobalDatum p u₀ n).1 x ≤
        wholeLineCauchyStepChiPosCeiling p u₀ C n) ∧
      (∀ z x, (wholeLineCauchyGlobalSegment p u₀ n z).1 x ≤
        wholeLineCauchyChiPosCeiling p
          (wholeLineCauchyStepChiPosCeiling p u₀ C n) z.1) := by
  intro n
  induction n with
  | zero =>
      have hdatum : ∀ x,
          (wholeLineCauchyGlobalDatum p u₀ 0).1 x ≤
            wholeLineCauchyStepChiPosCeiling p u₀ C 0 := by
        intro x
        simpa [wholeLineCauchyGlobalDatum, wholeLineCauchyStepChiPosCeiling,
          wholeLineCauchyChiPosCeiling_zero] using
          hinit x
      refine ⟨hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ 0).2.1
      have hclosed := wholeLineCauchyBUCMildFixedPoint_chiPosCeiling_Icc
        p hχ_pos hχ_lt halpha
        (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀)
        (wholeLineCauchyGlobalDatum p u₀ 0)
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
        (wholeLineCauchyStepChiPosCeiling_MChi_le p u₀ hC 0) hdatum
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
            wholeLineCauchyStepChiPosCeiling p u₀ C (n + 1) := by
        intro x
        rw [← wholeLineCauchyStepChiPosCeiling_succ p u₀ C n]
        simpa [wholeLineCauchyGlobalDatum, wholeLineCauchyGlobalSegment,
          zδ, δ] using ih.2 zδ x
      refine ⟨by simpa [Nat.succ_eq_add_one] using hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ (n + 1)).2.1
      have hclosed := wholeLineCauchyBUCMildFixedPoint_chiPosCeiling_Icc
        p hχ_pos hχ_lt halpha
        (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀)
        (wholeLineCauchyGlobalDatum p u₀ (n + 1))
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
        (wholeLineCauchyStepChiPosCeiling_MChi_le p u₀ hC (n + 1)) hdatum
      have hext := wholeLineBUCTrajectoryExtend_eq
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalSegment p u₀ (n + 1)) z.2
      rw [← hext]
      simpa [wholeLineCauchyGlobalSegment] using hclosed z.1 z.2 x
/-- Quantitative global decay of the canonical solution toward the chiPos
ceiling MChi.  Mirrors `wholeLineCauchyGlobal_le_expCeiling_of_chi_nonpos`. -/
theorem wholeLineCauchyGlobal_le_chiPosCeiling_of_chi_pos
    (p : CMParams) (hχ_pos : 0 < p.χ) (hχ_lt : p.χ < 1)
    (halpha : p.α = p.m + p.γ - 1)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (C : ℝ) (hC : MChi p ≤ C) (hinit : ∀ x, u₀.1 x ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    wholeLineCauchyGlobalU p u₀ t x ≤ wholeLineCauchyChiPosCeiling p C t := by
  let n := wholeLineCauchyGlobalIndex p u₀ t
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  let δ := wholeLineCauchyGlobalStep p u₀
  let z : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨q, wholeLineCauchyGlobalLocalTime_nonneg p u₀ ht,
      (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht).le⟩
  have hbound :=
    (wholeLineCauchyGlobalDatum_segment_le_chiPosCeiling
      p hχ_pos hχ_lt halpha hregime u₀ hu₀ C hC hinit n).2 z x
  have heq := congrArg (fun w : WholeLineBUC => w.1 x)
    (wholeLineCauchyGlobalBUC_eq_segment p u₀ ht)
  have heq' : (wholeLineCauchyGlobalBUC p u₀ t).1 x =
      (wholeLineCauchyGlobalSegment p u₀ n z).1 x := by
    simpa [n, q, z] using heq
  have hrestart := wholeLineCauchyChiPosCeiling_restart p C
    ((n : ℝ) * δ) q
  change (wholeLineCauchyGlobalBUC p u₀ t).1 x ≤
    wholeLineCauchyChiPosCeiling p C t
  rw [heq']
  calc
    (wholeLineCauchyGlobalSegment p u₀ n z).1 x
        ≤ wholeLineCauchyChiPosCeiling p
            (wholeLineCauchyStepChiPosCeiling p u₀ C n) q := hbound
    _ = wholeLineCauchyChiPosCeiling p C (((n : ℝ) * δ) + q) := by
      simpa [wholeLineCauchyStepChiPosCeiling, δ] using hrestart
    _ = wholeLineCauchyChiPosCeiling p C t := by
      congr 1
      dsimp [q, n, δ, wholeLineCauchyGlobalLocalTime]
      ring
/-- The limsup of the canonical solution is at most MChi when χ>0.
Mirrors `wholeLineCauchyGlobal_uniformLimsupLe_one_of_chi_nonpos`. -/
theorem wholeLineCauchyGlobal_uniformLimsupLe_MChi_of_chi_pos
    (p : CMParams) (hχ_pos : 0 < p.χ) (hχ_lt : p.χ < 1)
    (halpha : p.α = p.m + p.γ - 1)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x) :
    UniformLimsupLe (wholeLineCauchyGlobalU p u₀) (MChi p) := by
  let C : ℝ := max (MChi p) ‖u₀‖
  have hC : MChi p ≤ C := le_max_left _ _
  have hinit : ∀ x, u₀.1 x ≤ C := by
    intro x
    exact (WholeLineBUC.apply_le_norm u₀ x).trans (le_max_right _ _)
  have hα_pos : 0 < p.α := by linarith [p.hα]
  have hdecay : Tendsto (fun t : ℝ =>
      (C - MChi p) * Real.exp (-p.α * t)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ => Real.exp (-p.α * t)) atTop (𝓝 0) := by
      have : (fun t : ℝ => Real.exp (-p.α * t)) =
          (fun t : ℝ => Real.exp (-t)) ∘ (fun t : ℝ => p.α * t) := by
        ext t; simp [mul_comm p.α t]
      rw [this]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.tendsto_atTop_atTop_of_monotone
          (fun a b h => by nlinarith)
          (fun b => ⟨b / p.α, le_of_eq (by field_simp)⟩))
    simpa using tendsto_const_nhds.mul hexp
  intro ε hε
  have hepsNhds : Set.Iio ε ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hε
  have hsmall : ∀ᶠ t : ℝ in atTop, (C - MChi p) * Real.exp (-p.α * t) < ε :=
    hdecay.eventually hepsNhds
  filter_upwards [hsmall, eventually_ge_atTop (0 : ℝ)] with t htε ht0
  intro x
  have hbound := wholeLineCauchyGlobal_le_chiPosCeiling_of_chi_pos
    p hχ_pos hχ_lt halpha hregime u₀ hu₀ C hC hinit ht0 x
  dsimp [wholeLineCauchyChiPosCeiling] at hbound
  linarith
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The canonical global solution is bounded by the larger of `MChi p` and
the norm of its initial datum when `0 < p.χ < 1`. -/
theorem wholeLineCauchyGlobal_le_max_of_chi_pos
    (p : CMParams) (hχ_pos : 0 < p.χ) (hχ_lt : p.χ < 1)
    (halpha : p.α = p.m + p.γ - 1)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    wholeLineCauchyGlobalU p u₀ t x ≤ max (MChi p) ‖u₀‖ := by
  let C : ℝ := max (MChi p) ‖u₀‖
  have hC : MChi p ≤ C := by
    dsimp [C]
    exact le_max_left _ _
  have hinit : ∀ y, u₀.1 y ≤ C := by
    intro y
    exact (WholeLineBUC.apply_le_norm u₀ y).trans (le_max_right _ _)
  exact
    (wholeLineCauchyGlobal_le_chiPosCeiling_of_chi_pos
      p hχ_pos hχ_lt halpha hregime u₀ hu₀ C hC hinit ht x).trans
      (wholeLineCauchyChiPosCeiling_le hC ht)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- In the critical `m = 1` case, the canonical ceiling lies strictly below
the threshold at which the zero-floor reaction margin vanishes. -/
theorem chi_mul_MChi_rpow_gamma_lt_one_of_m_eq_one
    (p : CMParams) (hchi : 0 < p.χ) (hchi_half : p.χ < 1 / 2)
    (hcritical : p.α = p.m + p.γ - 1) (hm : p.m = 1) :
    p.χ * (MChi p) ^ p.γ < 1 := by
  have hchi_one : p.χ < 1 := by linarith
  have halpha_gamma : p.α = p.γ := by
    rw [hm] at hcritical
    linarith
  have hpow : (MChi p) ^ p.α = 1 / (1 - p.χ) :=
    MChi_rpow_alpha_eq_one_div_one_sub_chi p hchi.le hchi_one
  have hden : 0 < 1 - p.χ := sub_pos.mpr hchi_one
  calc
    p.χ * (MChi p) ^ p.γ = p.χ * (1 / (1 - p.χ)) := by
      rw [← halpha_gamma, hpow]
    _ = p.χ / (1 - p.χ) := by ring
    _ < 1 := (div_lt_one hden).2 (by linarith)
/-- There is a ceiling strictly above both `MChi` and `1` which retains the
zero-floor margin required in the exceptional case `m = 1`. -/
theorem exists_M_gt_MChi_with_m_one_margin
    (p : CMParams) (hchi : 0 < p.χ) (hchi_half : p.χ < 1 / 2)
    (hcritical : p.α = p.m + p.γ - 1) :
    ∃ M : ℝ,
      MChi p < M ∧ 1 < M ∧
        (p.m = 1 → p.χ * M ^ p.γ < 1) := by
  have hchi_one : p.χ < 1 := by linarith
  have hMChi_one : 1 ≤ MChi p :=
    one_le_MChi_of_chi_nonneg_lt_one p hchi.le hchi_one
  by_cases hm : p.m = 1
  · let f : ℝ → ℝ := fun R => p.χ * R ^ p.γ
    have hbase : f (MChi p) < 1 := by
      simpa [f] using
        chi_mul_MChi_rpow_gamma_lt_one_of_m_eq_one
          p hchi hchi_half hcritical hm
    have hgamma_nonneg : 0 ≤ p.γ := zero_le_one.trans p.hγ
    have hcont : ContinuousAt f (MChi p) := by
      dsimp [f]
      exact continuousAt_const.mul
        (Real.continuous_rpow_const hgamma_nonneg).continuousAt
    have hpre : f ⁻¹' Iio 1 ∈ 𝓝 (MChi p) :=
      hcont (Iio_mem_nhds hbase)
    rcases Metric.mem_nhds_iff.mp hpre with ⟨delta, hdelta, hball⟩
    let M : ℝ := MChi p + delta / 2
    have hMChi_lt : MChi p < M := by
      dsimp [M]
      linarith
    have hMmem : M ∈ Metric.ball (MChi p) delta := by
      rw [Metric.mem_ball, Real.dist_eq]
      dsimp [M]
      rw [abs_of_nonneg (by linarith : 0 ≤ MChi p + delta / 2 - MChi p)]
      linarith
    refine ⟨M, hMChi_lt, hMChi_one.trans_lt hMChi_lt, ?_⟩
    intro _hm
    exact hball hMmem
  · refine ⟨MChi p + 1, by linarith, by linarith, ?_⟩
    intro hm'
    exact (hm hm').elim
/-- Every ceiling strictly above `MChi` has a strict critical ceiling-gap
margin, for any nonnegative resolver floor. -/
theorem chiPos_rectangle_ceiling_margin_pos_of_MChi_lt
    (p : CMParams) (hchi : 0 < p.χ) (hchi_one : p.χ < 1)
    (hcritical : p.α = p.m + p.γ - 1)
    {M ell : ℝ} (hMChi_lt : MChi p < M) (hell : 0 ≤ ell) :
    0 < M ^ p.α - 1 -
      p.χ * M ^ (p.m - 1) * (M ^ p.γ - ell ^ p.γ) := by
  have hMChi_pos : 0 < MChi p :=
    MChi_pos_of_chi_lt_one p hchi_one
  have hM_pos : 0 < M := hMChi_pos.trans hMChi_lt
  have halpha_pos : 0 < p.α := zero_lt_one.trans_le p.hα
  have hden_pos : 0 < 1 - p.χ := sub_pos.mpr hchi_one
  have hMChi_pow : (MChi p) ^ p.α = 1 / (1 - p.χ) :=
    MChi_rpow_alpha_eq_one_div_one_sub_chi p hchi.le hchi_one
  have hpow_lt : (MChi p) ^ p.α < M ^ p.α :=
    Real.rpow_lt_rpow hMChi_pos.le hMChi_lt halpha_pos
  have hroot : (1 - p.χ) * (MChi p) ^ p.α = 1 := by
    rw [hMChi_pow]
    field_simp
  have hlead : 1 < (1 - p.χ) * M ^ p.α := by
    have := mul_lt_mul_of_pos_left hpow_lt hden_pos
    linarith
  have hpow_combine :
      M ^ (p.m - 1) * M ^ p.γ = M ^ p.α := by
    rw [← Real.rpow_add hM_pos]
    congr 1
    linarith
  have htail : 0 ≤ p.χ * M ^ (p.m - 1) * ell ^ p.γ :=
    mul_nonneg
      (mul_nonneg hchi.le (Real.rpow_nonneg hM_pos.le _))
      (Real.rpow_nonneg hell _)
  have hpow_scaled :
      p.χ * M ^ (p.m - 1) * M ^ p.γ = p.χ * M ^ p.α := by
    calc
      p.χ * M ^ (p.m - 1) * M ^ p.γ =
          p.χ * (M ^ (p.m - 1) * M ^ p.γ) := mul_assoc _ _ _
      _ = p.χ * M ^ p.α := by rw [hpow_combine]
  calc
    0 < (1 - p.χ) * M ^ p.α - 1 +
        p.χ * M ^ (p.m - 1) * ell ^ p.γ := by linarith
    _ = M ^ p.α - 1 -
        p.χ * M ^ (p.m - 1) * (M ^ p.γ - ell ^ p.γ) := by
      rw [mul_sub, hpow_scaled]
      ring
/-- Any ceiling with the exceptional `m = 1` margin admits a small positive
floor on which the weighted rectangle reaction margin is strictly positive. -/
theorem exists_ell_with_positive_rectangle_floor_margin
    (p : CMParams) {M : ℝ}
    (hm_one_margin : p.m = 1 → p.χ * M ^ p.γ < 1) :
    ∃ ell : ℝ,
      0 < ell ∧ ell < 1 ∧
        0 < 1 - ell ^ p.α -
          p.χ * ell ^ (p.m - 1) * (M ^ p.γ - ell ^ p.γ) := by
  let phi : ℝ → ℝ := fun ell =>
    1 - ell ^ p.α -
      p.χ * ell ^ (p.m - 1) * (M ^ p.γ - ell ^ p.γ)
  have halpha_pos : 0 < p.α := zero_lt_one.trans_le p.hα
  have hgamma_pos : 0 < p.γ := zero_lt_one.trans_le p.hγ
  have hm_sub_nonneg : 0 ≤ p.m - 1 := sub_nonneg.mpr p.hm
  have hphi_zero : 0 < phi 0 := by
    by_cases hm : p.m = 1
    · have hmargin := sub_pos.mpr (hm_one_margin hm)
      simpa [phi, hm, Real.zero_rpow halpha_pos.ne',
        Real.zero_rpow hgamma_pos.ne'] using hmargin
    · have hm_sub_pos : 0 < p.m - 1 :=
        sub_pos.mpr (lt_of_le_of_ne p.hm (Ne.symm hm))
      simp [phi, Real.zero_rpow halpha_pos.ne',
        Real.zero_rpow hgamma_pos.ne', Real.zero_rpow hm_sub_pos.ne']
  have hpow_alpha : ContinuousAt (fun ell : ℝ => ell ^ p.α) 0 :=
    (Real.continuous_rpow_const halpha_pos.le).continuousAt
  have hpow_m_sub_one :
      ContinuousAt (fun ell : ℝ => ell ^ (p.m - 1)) 0 :=
    (Real.continuous_rpow_const hm_sub_nonneg).continuousAt
  have hpow_gamma : ContinuousAt (fun ell : ℝ => ell ^ p.γ) 0 :=
    (Real.continuous_rpow_const hgamma_pos.le).continuousAt
  have hcont : ContinuousAt phi 0 := by
    dsimp [phi]
    exact (continuousAt_const.sub hpow_alpha).sub
      ((continuousAt_const.mul hpow_m_sub_one).mul
        (continuousAt_const.sub hpow_gamma))
  have hpre : phi ⁻¹' Ioi 0 ∈ 𝓝 0 :=
    hcont (Ioi_mem_nhds hphi_zero)
  rcases Metric.mem_nhds_iff.mp hpre with ⟨delta, hdelta, hball⟩
  let ell : ℝ := min (delta / 2) (1 / 2)
  have hell_pos : 0 < ell := by
    dsimp [ell]
    exact lt_min (by linarith) (by norm_num)
  have hell_delta : ell < delta :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hell_one : ell < 1 :=
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hell_mem : ell ∈ Metric.ball (0 : ℝ) delta := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hell_pos]
    exact hell_delta
  exact ⟨ell, hell_pos, hell_one, hball hell_mem⟩
/-- Combined algebraic/topological seed for the first positive-sensitivity
rectangle round. -/
theorem exists_chiPos_rectangle_seed
    (p : CMParams) (hchi : 0 < p.χ) (hchi_half : p.χ < 1 / 2)
    (hcritical : p.α = p.m + p.γ - 1) :
    ∃ M ell : ℝ,
      MChi p < M ∧ 1 < M ∧
      (p.m = 1 → p.χ * M ^ p.γ < 1) ∧
      0 < ell ∧ ell < 1 ∧
      0 < 1 - ell ^ p.α -
        p.χ * ell ^ (p.m - 1) * (M ^ p.γ - ell ^ p.γ) := by
  rcases exists_M_gt_MChi_with_m_one_margin
      p hchi hchi_half hcritical with ⟨M, hMChi, hM_one, hm_margin⟩
  rcases exists_ell_with_positive_rectangle_floor_margin
      p hm_margin with ⟨ell, hell_pos, hell_one, hell_margin⟩
  exact ⟨M, ell, hMChi, hM_one, hm_margin,
    hell_pos, hell_one, hell_margin⟩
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
theorem chiPosFloorGap_critical
    {p : CMParams} {M x : ℝ} (hcritical : p.α = p.m + p.γ - 1)
    (hx : 0 < x) :
    chiPosFloorGap p M x =
      1 - (1 - p.χ) * x ^ p.α - p.χ * M ^ p.γ * x ^ (p.m - 1) := by
  have hpow : x ^ (p.m - 1) * x ^ p.γ = x ^ p.α := by
    rw [← Real.rpow_add hx]
    congr 1
    linarith
  unfold chiPosFloorGap
  rw [mul_sub]
  rw [hpow]
  ring
theorem chiPosFloorGap_strictAntiOn_Ioi
    {p : CMParams} {M : ℝ} (hcritical : p.α = p.m + p.γ - 1)
    (hχ0 : 0 ≤ p.χ) (hχ1 : p.χ < 1) (hM : 0 ≤ M) :
    StrictAntiOn (chiPosFloorGap p M) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hαpos : 0 < p.α := lt_of_lt_of_le zero_lt_one p.hα
  have hm1 : 0 ≤ p.m - 1 := by linarith [p.hm]
  have hpowα : x ^ p.α < y ^ p.α :=
    Real.rpow_lt_rpow hx.le hxy hαpos
  have hpowm : x ^ (p.m - 1) ≤ y ^ (p.m - 1) :=
    Real.rpow_le_rpow hx.le hxy.le hm1
  have hlead :
      (1 - p.χ) * x ^ p.α < (1 - p.χ) * y ^ p.α :=
    mul_lt_mul_of_pos_left hpowα (sub_pos.mpr hχ1)
  have htail :
      p.χ * M ^ p.γ * x ^ (p.m - 1) ≤
        p.χ * M ^ p.γ * y ^ (p.m - 1) :=
    mul_le_mul_of_nonneg_left hpowm
      (mul_nonneg hχ0 (Real.rpow_nonneg hM _))
  rw [chiPosFloorGap_critical hcritical hx,
    chiPosFloorGap_critical hcritical hy]
  linarith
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
/-- The target-capped floor is a subsolution after retaining the weighted
resolver-ceiling defect `χ b^m (M^γ-b^γ)`. -/
theorem chiZeroKPPFloor_weighted_subsolution
    {p : CMParams} {M C L t : ℝ}
    (hcritical : p.α = p.m + p.γ - 1)
    (hχ0 : 0 ≤ p.χ) (hχ1 : p.χ < 1)
    (hC : 0 < C) (hCL : C < L) (hL1 : L ≤ 1) (h1M : 1 ≤ M)
    (hgap : 0 < chiPosFloorGap p M L) (ht : 0 ≤ t) :
    deriv (chiZeroKPPFloor C L (chiPosRectangleFloorRate p M C L)) t +
        p.χ * (chiZeroKPPFloor C L
          (chiPosRectangleFloorRate p M C L) t) ^ p.m *
          (M ^ p.γ - (chiZeroKPPFloor C L
            (chiPosRectangleFloorRate p M C L) t) ^ p.γ) ≤
      reactionFun p.α
        (chiZeroKPPFloor C L (chiPosRectangleFloorRate p M C L) t) := by
  have _ := hL1
  let lam : ℝ := chiPosRectangleFloorRate p M C L
  let B : ℝ := chiZeroKPPFloor C L lam t
  have hlam : 0 < lam := chiPosRectangleFloorRate_pos hC hCL hgap
  have hBderiv : deriv (chiZeroKPPFloor C L lam) t = lam * (L - B) := by
    simpa [B] using (chiZeroKPPFloor_hasDerivAt C L lam t).deriv
  have hBge : C ≤ B := chiZeroKPPFloor_ge_start hCL.le hlam.le ht
  have hBle : B ≤ L := chiZeroKPPFloor_le_target hCL.le
  have hBpos : 0 < B := hC.trans_le hBge
  have hBmem : B ∈ Set.Ioi (0 : ℝ) := hBpos
  have hLmem : L ∈ Set.Ioi (0 : ℝ) := hC.trans hCL
  have hgapMono : chiPosFloorGap p M L ≤ chiPosFloorGap p M B := by
    by_cases hEq : B = L
    · simp [hEq]
    · exact (chiPosFloorGap_strictAntiOn_Ioi hcritical hχ0 hχ1
        (zero_le_one.trans h1M)
        hBmem hLmem (lt_of_le_of_ne hBle hEq)).le
  have htime : lam * (L - B) ≤ lam * (L - C) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hBge L) hlam.le
  have hbudget : lam * (L - C) ≤ C * chiPosFloorGap p M L := by
    simpa [lam] using chiPosRectangleFloorRate_mul_gap_le hC hCL hgap
  have hprod :
      C * chiPosFloorGap p M L ≤ B * chiPosFloorGap p M B := by
    calc
      C * chiPosFloorGap p M L ≤ B * chiPosFloorGap p M L :=
        mul_le_mul_of_nonneg_right hBge hgap.le
      _ ≤ B * chiPosFloorGap p M B :=
        mul_le_mul_of_nonneg_left hgapMono hBpos.le
  have hweighted :
      B * chiPosFloorGap p M B =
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

open Chemotaxis.Paper1
open Filter Topology Set Real Function
open Chemotaxis

theorem solution
    (p : CMParams) (hchi : 0 < p.χ) (hchi_half : p.χ < 1 / 2)
    (hcritical : p.α = p.m + p.γ - 1)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hpositive : UniformlyPositive u₀.1) :
    Nonempty (ChiPosWholeLineRectangle p
      (wholeLineCauchyGlobalU p u₀)) := by
  have hchi_lt : p.χ < 1 := by linarith
  obtain ⟨M, ellRaw, hMChi, hM1, _hmMargin,
      hellRaw, hellRaw1, hfloorRawExpanded⟩ :=
    exists_chiPos_rectangle_seed p hchi hchi_half hcritical
  have hfloorRaw : 0 < chiPosFloorGap p M ellRaw := by
    simpa [chiPosFloorGap, mul_assoc] using hfloorRawExpanded
  let G : ℝ := max (MChi p) ‖u₀‖
  have hMChiPos : 0 < MChi p := MChi_pos_of_chi_lt_one p hchi_lt
  have hG : 0 ≤ G := hMChiPos.le.trans (le_max_left (MChi p) ‖u₀‖)
  have hG1 : 1 ≤ G :=
    (one_lt_MChi_of_chi_pos_lt_one p hchi hchi_lt).le.trans
      (le_max_left (MChi p) ‖u₀‖)
  have hglobal : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x,
      wholeLineCauchyGlobalU p u₀ t x ≤ G := by
    intro t ht x
    exact wholeLineCauchyGlobal_le_max_of_chi_pos
      p hchi hchi_lt hcritical hregime u₀ hu₀ ht x
  have hleft : StrictlyPositiveAtLeft u₀.1 :=
    hpositive.strictlyPositiveAtLeft
  rcases hpositive with ⟨d₀, hd₀, hd₀le⟩
  let C₀ : ℝ := d₀ / 2
  have hC₀ : 0 < C₀ := by dsimp [C₀]; linarith
  have hd₀norm : d₀ ≤ ‖u₀‖ := by
    exact (hd₀le 0).trans (WholeLineBUC.apply_le_norm u₀ 0)
  have hC₀G : C₀ ≤ G := by
    calc
      C₀ = d₀ / 2 := rfl
      _ ≤ d₀ := by linarith
      _ ≤ ‖u₀‖ := hd₀norm
      _ ≤ G := le_max_right (MChi p) ‖u₀‖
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
  have hlimsup := wholeLineCauchyGlobal_uniformLimsupLe_MChi_of_chi_pos
    p hchi hchi_lt hcritical hregime u₀ hu₀
  have hMgap : 0 < M - MChi p := sub_pos.mpr hMChi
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
  let C₁ : ℝ := min (decayBarrier s₁ / 2) (ellRaw / 2)
  have hdecayS₁ : 0 < decayBarrier s₁ := chiPosDecayFloor_pos hC₀
  have hC₁ : 0 < C₁ := by
    dsimp [C₁]
    exact lt_min (half_pos hdecayS₁) (half_pos hellRaw)
  have hC₁_decay : C₁ ≤ decayBarrier s₁ := by
    have hhalf : C₁ ≤ decayBarrier s₁ / 2 := by
      dsimp [C₁]
      exact min_le_left _ _
    linarith
  have hC₁ell : C₁ < ellRaw := by
    have hhalf : C₁ ≤ ellRaw / 2 := by
      dsimp [C₁]
      exact min_le_right _ _
    linarith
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
    simpa using this
  let seedRate : ℝ := chiPosRectangleFloorRate p M C₁ ellRaw
  let seedBarrier : ℝ → ℝ := chiZeroKPPFloor C₁ ellRaw seedRate
  have hseedRate : 0 < seedRate :=
    chiPosRectangleFloorRate_pos hC₁ hC₁ell hfloorRaw
  have hseedRange : ∀ s, 0 ≤ s →
      seedBarrier s ∈ Set.Icc (0 : ℝ) H := by
    intro s hs
    have hge : C₁ ≤ seedBarrier s :=
      chiZeroKPPFloor_ge_start hC₁ell.le hseedRate.le hs
    have hle : seedBarrier s ≤ ellRaw :=
      chiZeroKPPFloor_le_target hC₁ell.le
    exact ⟨hC₁.le.trans hge,
      hle.trans (hellRaw1.le.trans (hM1.le.trans hMH))⟩
  have hseedAll : ∀ s, 0 ≤ s → ∀ x,
      seedBarrier s ≤ seedData.q s x := by
    apply seedData.ge_of_coupled_subsolution
      (Dup := M ^ p.γ) (b := seedBarrier) hchi hH
    · rw [continuous_iff_continuousAt]
      intro s
      exact (chiZeroKPPFloor_hasDerivAt C₁ ellRaw seedRate s).continuousAt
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
        C₁ ellRaw seedRate s).differentiableAt.hasDerivAt
    · intro s x hs
      exact seedData.frozenElliptic_le_of_le
        (M := M) (s := s) (x := x)
        (zero_le_one.trans hM1.le) hseedDataM hs
    · intro s hs
      exact chiZeroKPPFloor_weighted_subsolution hcritical hchi.le hchi_lt
        hC₁ hC₁ell hellRaw1.le hM1.le hfloorRaw hs.le
  have hseedTend : Tendsto seedBarrier atTop (nhds ellRaw) :=
    chiZeroKPPFloor_tendsto_target hseedRate
  let ell : ℝ := ellRaw / 2
  have hell : 0 < ell := by dsimp [ell]; positivity
  have hellRawLt : ell < ellRaw := by dsimp [ell]; linarith
  have hseedNhd : Set.Ioi ell ∈ nhds ellRaw := Ioi_mem_nhds hellRawLt
  obtain ⟨Sseed, hSseed⟩ := eventually_atTop.1
    (hseedTend.eventually hseedNhd)
  let sseed : ℝ := max Sseed 0
  have hsseed : 0 ≤ sseed := le_max_right Sseed 0
  have hS_sseed : Sseed ≤ sseed := le_max_left Sseed 0
  have hfloorMargin : 0 < chiPosFloorGap p M ell := by
    have hanti := chiPosFloorGap_strictAntiOn_Ioi
      hcritical hchi.le hchi_lt (zero_le_one.trans hM1.le)
      (show ell ∈ Set.Ioi (0 : ℝ) from hell)
      (show ellRaw ∈ Set.Ioi (0 : ℝ) from hellRaw) hellRawLt
    exact hfloorRaw.trans hanti
  have hceilingMargin : 0 < chiPosCeilingGap p ell M := by
    simpa [chiPosCeilingGap, mul_assoc] using
      chiPos_rectangle_ceiling_margin_pos_of_MChi_lt
        p hchi hchi_lt hcritical hMChi hell.le
  refine ⟨
    { ell := ell
      M := M
      start := t₁ + sseed
      ell_pos := hell
      ell_lt_one := hellRawLt.trans hellRaw1
      one_lt_M := hM1
      floor_margin := hfloorMargin
      ceiling_margin := hceilingMargin
      bounds := ?_ }⟩
  intro t ht x
  let s : ℝ := t - t₁
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hss : sseed ≤ s := by dsimp [s]; linarith
  have hlowerBarrier : ell ≤ seedBarrier s :=
    (hSseed s (hS_sseed.trans hss)).le
  have hlowerComp := hseedAll s hs x
  have heq : t₁ + s = t := by dsimp [s]; ring
  rw [seedData.eq_global hs x, heq] at hlowerComp
  have hupper : wholeLineCauchyGlobalU p u₀ t x ≤ M := by
    have htUpper : Tupper ≤ t := by
      exact hTupper_t₁.trans (by linarith)
    have := hTupper t htUpper x
    simpa using this
  exact ⟨hlowerBarrier.trans hlowerComp, hupper⟩
