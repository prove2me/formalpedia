-- Prove2me | solution 1 for Chemotaxis.Paper1.exists_eventual_chiPos_halfLine_floor
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:24:03.044646+00:00
-- url     : https://prove2.me/submissions/6d25e224-41f6-4c55-8bc2-bfac16bb0f04

import Definitions.hex_b9.hex_6c.Def_Chemotaxis_Paper1_WholeLineChiPosHalfLineRectangle
import Definitions.hex_fa.hex_bf.Def_Chemotaxis_Paper1_WholeLineChiPosHalfLineSuccessor
import Definitions.hex_1b.hex_cb.Def_Chemotaxis_Paper1_WholeLineChiPosHalfLineTargets
import Definitions.hex_3f.hex_e0.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityChiZeroKPPFloorNatural
import Mathlib
import Theorems.hex_59.hex_59.Thm_Chemotaxis_Paper1_leftHalfLine_ge_of_coupled_resolver_reaction_subsolution

set_option maxSynthPendingDepth 3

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
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Upper-tail bound: for `R' ≤ x`, `∫_{y > R'... }`... we instead bound the
right tail `∫_{y ≥ R'} e^{-|x-y|}` for `x ≤ R'`.  Here `x ≤ y` so
`|x-y| = y-x`, and `e^{-(y-x)} = e^{x}·e^{-y}`. -/
theorem exp_neg_abs_sub_Ici_le {x R' : ℝ} (hxR' : x ≤ R') :
    ∫ y in Ici R', Real.exp (-|x - y|) ≤ Real.exp x * Real.exp (-R') := by
  have hsub : ∫ y in Ici R', Real.exp (-|x - y|)
            = ∫ y in Ici R', Real.exp x * Real.exp (-1 * y) := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro y hy
    have hyR' : R' ≤ y := hy
    have hxy : x ≤ y := le_trans hxR' hyR'
    change Real.exp (-|x - y|) = Real.exp x * Real.exp (-1 * y)
    have habs : |x - y| = y - x := by rw [abs_of_nonpos (by linarith)]; ring
    rw [habs, show -(y - x) = x + (-1) * y by ring, Real.exp_add]
  rw [hsub, integral_const_mul]
  have hIci : ∫ y in Ici R', Real.exp (-1 * y) = ∫ y in Ioi R', Real.exp (-1 * y) := by
    rw [← integral_Ici_eq_integral_Ioi]
  rw [hIci, integral_exp_mul_Ioi (a := -1) (by norm_num) R']
  rw [show (-Real.exp (-1 * R') / -1) = Real.exp (-R') by rw [neg_div_neg_eq, div_one]; ring_nf]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
/-- A population ceiling on `(-∞, z₀]`, together with a global ceiling, gives
an explicit upper bound for the frozen elliptic resolver at points at least
`R` to the left of `z₀`. -/
theorem frozenElliptic_upper_of_left_halfLine_ceiling
    (p : CMParams) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ y, 0 ≤ u y)
    {M G z₀ R x : ℝ} (hM : 0 ≤ M) (hMG : M ≤ G)
    (hglobal : ∀ y, u y ≤ G)
    (hceiling : ∀ y, y ≤ z₀ → u y ≤ M)
    (hR : 0 ≤ R) (hx : x ≤ z₀ - R) :
    frozenElliptic p u x ≤
      (1 - Real.exp (-R) / 2) * M ^ p.γ +
        (Real.exp (-R) / 2) * G ^ p.γ := by
  let K : ℝ → ℝ := fun y => Real.exp (-|x - y|)
  have hgamma0 : 0 ≤ p.γ := by linarith [p.hγ]
  have hG : 0 ≤ G := hM.trans hMG
  have hMpow0 : 0 ≤ M ^ p.γ := Real.rpow_nonneg hM p.γ
  have hpowGap : 0 ≤ G ^ p.γ - M ^ p.γ := by
    exact sub_nonneg.mpr (Real.rpow_le_rpow hM hMG hgamma0)
  have hxz₀ : x ≤ z₀ := by linarith
  have hKint : Integrable K := by
    simpa only [K] using exp_neg_abs_sub_integrable x
  have hsource : IsCUnifBdd (fun y => (u y) ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hu hu_nonneg
  have hKsource : Integrable (fun y => K y * (u y) ^ p.γ) := by
    have hraw := Psi_kernel_integrable_of_isCUnifBdd
      (u := fun y => (u y) ^ p.γ) (l := 1) one_pos hsource x
    simpa only [K, Real.sqrt_one, neg_mul, one_mul] using hraw
  have htail0 := exp_neg_abs_sub_Ici_le (x := x) (R' := z₀) hxz₀
  have htailFactor : Real.exp x * Real.exp (-z₀) ≤ Real.exp (-R) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have htailIci :
      (∫ y in Set.Ici z₀, K y) ≤ Real.exp (-R) := by
    have htail0' :
        (∫ y in Set.Ici z₀, K y) ≤ Real.exp x * Real.exp (-z₀) := by
      simpa only [K] using htail0
    exact htail0'.trans htailFactor
  have htail :
      (∫ y in Set.Ioi z₀, K y) ≤ Real.exp (-R) := by
    rw [← MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact htailIci
  have hsplitK := MeasureTheory.integral_add_compl
    (μ := volume) (s := Set.Iic z₀) measurableSet_Iic hKint
  rw [Set.compl_Iic,
    show (∫ y, K y) = 2 by
      simpa only [K] using exp_neg_abs_sub_integral_eq x] at hsplitK
  have hlocalMass :
      (∫ y in Set.Iic z₀, K y) = 2 - ∫ y in Set.Ioi z₀, K y := by
    linarith
  have hMconst : Integrable (fun y => K y * M ^ p.γ) :=
    hKint.mul_const (M ^ p.γ)
  have hGconst : Integrable (fun y => K y * G ^ p.γ) :=
    hKint.mul_const (G ^ p.γ)
  have hlocalMono :
      (∫ y in Set.Iic z₀, K y * (u y) ^ p.γ) ≤
        ∫ y in Set.Iic z₀, K y * M ^ p.γ := by
    exact MeasureTheory.setIntegral_mono_on
      hKsource.integrableOn hMconst.integrableOn measurableSet_Iic
        (fun y hy => mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hu_nonneg y) (hceiling y hy) hgamma0)
          (Real.exp_nonneg _))
  have htailMono :
      (∫ y in Set.Ioi z₀, K y * (u y) ^ p.γ) ≤
        ∫ y in Set.Ioi z₀, K y * G ^ p.γ := by
    exact MeasureTheory.setIntegral_mono_on
      hKsource.integrableOn hGconst.integrableOn measurableSet_Ioi
        (fun y _hy => mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hu_nonneg y) (hglobal y) hgamma0)
          (Real.exp_nonneg _))
  have hsplitSource := MeasureTheory.integral_add_compl
    (μ := volume) (s := Set.Iic z₀) measurableSet_Iic hKsource
  rw [Set.compl_Iic] at hsplitSource
  have hsourceBound :
      (∫ y, K y * (u y) ^ p.γ) ≤
        2 * M ^ p.γ + Real.exp (-R) * (G ^ p.γ - M ^ p.γ) := by
    calc
      (∫ y, K y * (u y) ^ p.γ) =
          (∫ y in Set.Iic z₀, K y * (u y) ^ p.γ) +
            ∫ y in Set.Ioi z₀, K y * (u y) ^ p.γ := hsplitSource.symm
      _ ≤ (∫ y in Set.Iic z₀, K y * M ^ p.γ) +
            ∫ y in Set.Ioi z₀, K y * G ^ p.γ := add_le_add hlocalMono htailMono
      _ = (∫ y in Set.Iic z₀, K y) * M ^ p.γ +
            (∫ y in Set.Ioi z₀, K y) * G ^ p.γ := by
              rw [MeasureTheory.integral_mul_const,
                MeasureTheory.integral_mul_const]
      _ = 2 * M ^ p.γ +
            (∫ y in Set.Ioi z₀, K y) * (G ^ p.γ - M ^ p.γ) := by
              rw [hlocalMass]
              ring
      _ ≤ 2 * M ^ p.γ +
            Real.exp (-R) * (G ^ p.γ - M ^ p.γ) := by
              exact add_le_add_right
                (mul_le_mul_of_nonneg_right htail hpowGap) _
  unfold frozenElliptic Psi
  dsimp only [K] at hsourceBound ⊢
  simp only [Real.sqrt_one, neg_mul, one_mul]
  nlinarith
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Exact-tail weighted scalar floor.  The far-tail resolver charge is the
exact excess `tau * (G ^ γ - M ^ γ)` coming from
`Dup - b ^ γ = (M ^ γ - b ^ γ) + tau * (G ^ γ - M ^ γ)`, instead of the
overcharged `tau * G ^ γ`.  This weakens the barrier ODE budget and hence
tightens every finite-`R` constant; the `R → ∞` threshold is unchanged. -/
theorem leftHalfLine_ge_of_weighted_buffered_chiPos_floor_exact_tail
    (p : CMParams) (hchi_pos : 0 < p.χ)
    {T x₀ R c ell M G : ℝ} {q : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hT : 0 < T) (hR : 0 ≤ R)
    (hell : 0 ≤ ell) (hM : 0 ≤ M) (_hellM : ell ≤ M) (hMG : M ≤ G)
    (hcontq : Continuous (fun z : ℝ × ℝ => q z.1 z.2))
    (hcontb : Continuous b)
    (hqglobal : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      q t x ∈ Set.Icc (0 : ℝ) G)
    (hqlocal : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      x ≤ x₀ + R → q t x ∈ Set.Icc ell M)
    (hbrange : ∀ t ∈ Set.Icc (0 : ℝ) T,
      b t ∈ Set.Icc (0 : ℝ) M)
    (hinit : ∀ x ∈ Set.Iic x₀, b 0 ≤ q 0 x)
    (hbuffer : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ x ∈ Set.Icc x₀ (x₀ + R), b t ≤ q t x)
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
    (hpdeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T → x < x₀ →
      deriv (fun s : ℝ => q s x) t =
        deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x +
          c * deriv (fun y : ℝ => q t y) x -
          p.χ *
            (p.m * (q t x) ^ (p.m - 1) *
                deriv (fun y : ℝ => q t y) x *
                deriv (frozenElliptic p (q t)) x +
              (q t x) ^ p.m *
                (frozenElliptic p (q t) x - (q t x) ^ p.γ)) +
          reactionFun p.α (q t x))
    (hpdeb : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      deriv b t ≤
        b t * (1 - (b t) ^ p.α) -
          p.χ * (b t) ^ p.m * (M ^ p.γ - (b t) ^ p.γ) -
          p.χ * (b t) ^ p.m * (Real.exp (-R) / 2) *
            (G ^ p.γ - M ^ p.γ)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic x₀, b t ≤ q t x := by
  let tau : ℝ := Real.exp (-R) / 2
  let Dup : ℝ := (1 - tau) * M ^ p.γ + tau * G ^ p.γ
  have hG : 0 ≤ G := hM.trans hMG
  have htau : 0 ≤ tau := by
    dsimp [tau]
    positivity
  refine leftHalfLine_ge_of_coupled_resolver_reaction_subsolution
    p hchi_pos (T := T) (x₀ := x₀) (c := c) (M := M) (G := G)
      (Dup := Dup) (q := q) (b := b) hT hM hMG hcontq hcontb hqglobal
      ?_ hbrange hinit ?_ htimeq hspace1q hspace2q htimeb hpdeq ?_ ?_
  · intro t ht x hx
    have hxR : x ≤ x₀ + R := hx.trans (by linarith)
    have hlocal := hqlocal t ht x hxR
    exact ⟨hell.trans hlocal.1, hlocal.2⟩
  · intro t ht
    exact hbuffer t ht x₀ ⟨le_rfl, by linarith⟩
  · intro t x ht hx
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    have hsliceCont : Continuous (q t) :=
      hcontq.comp (continuous_const.prodMk continuous_id)
    have hsliceC : IsCUnifBdd (q t) := by
      refine ⟨hsliceCont, ⟨G, ?_⟩⟩
      intro y
      rw [abs_of_nonneg (hqglobal t htIcc y).1]
      exact (hqglobal t htIcc y).2
    dsimp [Dup, tau]
    apply frozenElliptic_upper_of_left_halfLine_ceiling
      p hsliceC (fun y => (hqglobal t htIcc y).1) hM hMG
      (fun y => (hqglobal t htIcc y).2)
      (fun y hy => (hqlocal t htIcc y hy).2) hR
    linarith
  · intro t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    have hb0 : 0 ≤ b t := (hbrange t htIcc).1
    have hweighted : p.χ * (b t) ^ p.m * (Dup - (b t) ^ p.γ) =
        p.χ * (b t) ^ p.m * (M ^ p.γ - (b t) ^ p.γ) +
          p.χ * (b t) ^ p.m * tau * (G ^ p.γ - M ^ p.γ) := by
      dsimp [Dup]
      ring
    have hbudget := hpdeb ht
    rw [show b t * (1 - (b t) ^ p.α) = reactionFun p.α (b t) by rfl]
      at hbudget
    dsimp [tau] at hbudget hweighted
    linarith
/-- A weighted scalar floor stays below a positive-sensitivity solution on a
buffered left half-line.  The resolver tail is charged at the barrier value
`b ^ m`; in particular, no constant-in-`b` defect is introduced. -/
theorem leftHalfLine_ge_of_weighted_buffered_chiPos_floor
    (p : CMParams) (hchi_pos : 0 < p.χ)
    {T x₀ R c ell M G : ℝ} {q : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hT : 0 < T) (hR : 0 ≤ R)
    (hell : 0 ≤ ell) (hM : 0 ≤ M) (_hellM : ell ≤ M) (hMG : M ≤ G)
    (hcontq : Continuous (fun z : ℝ × ℝ => q z.1 z.2))
    (hcontb : Continuous b)
    (hqglobal : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      q t x ∈ Set.Icc (0 : ℝ) G)
    (hqlocal : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      x ≤ x₀ + R → q t x ∈ Set.Icc ell M)
    (hbrange : ∀ t ∈ Set.Icc (0 : ℝ) T,
      b t ∈ Set.Icc (0 : ℝ) M)
    (hinit : ∀ x ∈ Set.Iic x₀, b 0 ≤ q 0 x)
    (hbuffer : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ x ∈ Set.Icc x₀ (x₀ + R), b t ≤ q t x)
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
    (hpdeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T → x < x₀ →
      deriv (fun s : ℝ => q s x) t =
        deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x +
          c * deriv (fun y : ℝ => q t y) x -
          p.χ *
            (p.m * (q t x) ^ (p.m - 1) *
                deriv (fun y : ℝ => q t y) x *
                deriv (frozenElliptic p (q t)) x +
              (q t x) ^ p.m *
                (frozenElliptic p (q t) x - (q t x) ^ p.γ)) +
          reactionFun p.α (q t x))
    (hpdeb : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      deriv b t ≤
        b t * (1 - (b t) ^ p.α) -
          p.χ * (b t) ^ p.m * (M ^ p.γ - (b t) ^ p.γ) -
          p.χ * (b t) ^ p.m * (Real.exp (-R) / 2) * G ^ p.γ) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic x₀, b t ≤ q t x := by
  refine leftHalfLine_ge_of_weighted_buffered_chiPos_floor_exact_tail
    p hchi_pos hT hR hell hM _hellM hMG hcontq hcontb hqglobal hqlocal
      hbrange hinit hbuffer htimeq hspace1q hspace2q htimeb hpdeq ?_
  intro t ht
  have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
  have hb0 : 0 ≤ b t := (hbrange t htIcc).1
  have hMpow : 0 ≤ M ^ p.γ := Real.rpow_nonneg hM _
  have hcoeff : 0 ≤ p.χ * (b t) ^ p.m * (Real.exp (-R) / 2) := by
    have hbm : 0 ≤ (b t) ^ p.m := Real.rpow_nonneg hb0 _
    have hexp : 0 ≤ Real.exp (-R) / 2 := by positivity
    exact mul_nonneg (mul_nonneg hchi_pos.le hbm) hexp
  have hbudget := hpdeb ht
  nlinarith [mul_nonneg hcoeff hMpow]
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
open Filter Topology Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem chiPosHalfLineFloorReserve_pos_of_tail_lt
    {p : CMParams} {M L tau G : ℝ}
    (htail : p.χ * L ^ (p.m - 1) * tau * G ^ p.γ <
      chiPosFloorGap p M L) :
    0 < chiPosHalfLineFloorReserve p M L tau G := by
  unfold chiPosHalfLineFloorReserve
  linarith
theorem chiPosHalfLineFloorRate_pos
    {p : CMParams} {M C L tau G : ℝ}
    (hC : 0 < C) (hCL : C < L)
    (hreserve : 0 < chiPosHalfLineFloorReserve p M L tau G) :
    0 < chiPosHalfLineFloorRate p M C L tau G := by
  unfold chiPosHalfLineFloorRate
  exact div_pos (mul_pos hC hreserve) (by linarith)
theorem chiPosHalfLineFloorRate_mul_relaxation_le
    {p : CMParams} {M C L tau G : ℝ}
    (hC : 0 < C) (hCL : C < L)
    (hreserve : 0 < chiPosHalfLineFloorReserve p M L tau G) :
    chiPosHalfLineFloorRate p M C L tau G * (L - C) ≤
      C * chiPosHalfLineFloorReserve p M L tau G := by
  have hden : 0 < L - C + 1 := by linarith
  have hfrac : (L - C) / (L - C + 1) ≤ 1 :=
    (div_le_one hden).2 (by linarith)
  unfold chiPosHalfLineFloorRate
  calc
    (C * chiPosHalfLineFloorReserve p M L tau G / (L - C + 1)) *
          (L - C) =
        (C * chiPosHalfLineFloorReserve p M L tau G) *
          ((L - C) / (L - C + 1)) := by ring
    _ ≤ (C * chiPosHalfLineFloorReserve p M L tau G) * 1 :=
      mul_le_mul_of_nonneg_left hfrac (mul_pos hC hreserve).le
    _ = C * chiPosHalfLineFloorReserve p M L tau G := mul_one _
/-- The target-capped floor pays both the local resolver-ceiling defect and
the weighted far-field tail `chi * b^m * tau * G^gamma`. -/
theorem chiZeroKPPFloor_tail_weighted_subsolution
    {p : CMParams} {M C L tau G t : ℝ}
    (hcritical : p.α = p.m + p.γ - 1)
    (hchi0 : 0 ≤ p.χ) (hchi1 : p.χ < 1)
    (hC : 0 < C) (hCL : C < L) (_hL1 : L ≤ 1) (h1M : 1 ≤ M)
    (htau : 0 ≤ tau) (hG : 0 ≤ G)
    (hreserve : 0 < chiPosHalfLineFloorReserve p M L tau G)
    (ht : 0 ≤ t) :
    deriv (chiZeroKPPFloor C L
        (chiPosHalfLineFloorRate p M C L tau G)) t +
        p.χ * (chiZeroKPPFloor C L
          (chiPosHalfLineFloorRate p M C L tau G) t) ^ p.m *
          (M ^ p.γ - (chiZeroKPPFloor C L
            (chiPosHalfLineFloorRate p M C L tau G) t) ^ p.γ) +
        p.χ * (chiZeroKPPFloor C L
          (chiPosHalfLineFloorRate p M C L tau G) t) ^ p.m *
          tau * G ^ p.γ ≤
      reactionFun p.α
        (chiZeroKPPFloor C L
          (chiPosHalfLineFloorRate p M C L tau G) t) := by
  let lam : ℝ := chiPosHalfLineFloorRate p M C L tau G
  let B : ℝ := chiZeroKPPFloor C L lam t
  have hlam : 0 < lam :=
    chiPosHalfLineFloorRate_pos hC hCL hreserve
  have hBderiv : deriv (chiZeroKPPFloor C L lam) t = lam * (L - B) := by
    simpa [B] using (chiZeroKPPFloor_hasDerivAt C L lam t).deriv
  have hBge : C ≤ B := chiZeroKPPFloor_ge_start hCL.le hlam.le ht
  have hBle : B ≤ L := chiZeroKPPFloor_le_target hCL.le
  have hBpos : 0 < B := hC.trans_le hBge
  have hgapMono : chiPosFloorGap p M L ≤ chiPosFloorGap p M B := by
    by_cases hEq : B = L
    · simp [hEq]
    · exact (chiPosFloorGap_strictAntiOn_Ioi hcritical hchi0 hchi1
        (zero_le_one.trans h1M)
        hBpos (hC.trans hCL) (lt_of_le_of_ne hBle hEq)).le
  have hpowMono : B ^ (p.m - 1) ≤ L ^ (p.m - 1) :=
    Real.rpow_le_rpow hBpos.le hBle (sub_nonneg.mpr p.hm)
  have htailMono :
      p.χ * B ^ (p.m - 1) * tau * G ^ p.γ ≤
        p.χ * L ^ (p.m - 1) * tau * G ^ p.γ := by
    have hcoef : 0 ≤ p.χ * tau * G ^ p.γ :=
      mul_nonneg (mul_nonneg hchi0 htau) (Real.rpow_nonneg hG _)
    calc
      p.χ * B ^ (p.m - 1) * tau * G ^ p.γ =
          (p.χ * tau * G ^ p.γ) * B ^ (p.m - 1) := by ring
      _ ≤ (p.χ * tau * G ^ p.γ) * L ^ (p.m - 1) :=
        mul_le_mul_of_nonneg_left hpowMono hcoef
      _ = p.χ * L ^ (p.m - 1) * tau * G ^ p.γ := by ring
  have hreserveMono :
      chiPosHalfLineFloorReserve p M L tau G ≤
        chiPosHalfLineFloorReserve p M B tau G := by
    unfold chiPosHalfLineFloorReserve
    linarith
  have htime : lam * (L - B) ≤ lam * (L - C) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hBge L) hlam.le
  have hbudget :
      lam * (L - C) ≤
        C * chiPosHalfLineFloorReserve p M L tau G := by
    simpa [lam] using
      chiPosHalfLineFloorRate_mul_relaxation_le hC hCL hreserve
  have hprod :
      C * chiPosHalfLineFloorReserve p M L tau G ≤
        B * chiPosHalfLineFloorReserve p M B tau G := by
    calc
      C * chiPosHalfLineFloorReserve p M L tau G ≤
          B * chiPosHalfLineFloorReserve p M L tau G :=
        mul_le_mul_of_nonneg_right hBge hreserve.le
      _ ≤ B * chiPosHalfLineFloorReserve p M B tau G :=
        mul_le_mul_of_nonneg_left hreserveMono hBpos.le
  have hm : B * B ^ (p.m - 1) = B ^ p.m :=
    mul_rpow_sub_one p.m p.hm hBpos.le
  have hbase :
      B * chiPosFloorGap p M B =
        reactionFun p.α B -
          p.χ * B ^ p.m * (M ^ p.γ - B ^ p.γ) := by
    unfold chiPosFloorGap reactionFun
    calc
      B * (1 - B ^ p.α -
          p.χ * (B ^ (p.m - 1) * (M ^ p.γ - B ^ p.γ))) =
          B * (1 - B ^ p.α) -
            p.χ * (B * B ^ (p.m - 1)) *
              (M ^ p.γ - B ^ p.γ) := by ring
      _ = B * (1 - B ^ p.α) -
          p.χ * B ^ p.m * (M ^ p.γ - B ^ p.γ) := by rw [hm]
  have hweighted :
      B * chiPosHalfLineFloorReserve p M B tau G =
        reactionFun p.α B -
          p.χ * B ^ p.m * (M ^ p.γ - B ^ p.γ) -
          p.χ * B ^ p.m * tau * G ^ p.γ := by
    unfold chiPosHalfLineFloorReserve
    rw [mul_sub, hbase]
    rw [show B * (p.χ * B ^ (p.m - 1) * tau * G ^ p.γ) =
        p.χ * B ^ p.m * tau * G ^ p.γ by rw [← hm]; ring]
  change deriv (chiZeroKPPFloor C L lam) t +
      p.χ * B ^ p.m * (M ^ p.γ - B ^ p.γ) +
      p.χ * B ^ p.m * tau * G ^ p.γ ≤ reactionFun p.α B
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
theorem WholeLineChiPosCoMovingRestartData.time_hasDerivAt
    {p : CMParams} {u₀ : WholeLineBUC} {c t₀ G : ℝ}
    (d : WholeLineChiPosCoMovingRestartData p u₀ c t₀ G)
    {s z : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r : ℝ => d.q r z)
      (deriv (fun r : ℝ => d.q r z) s) s :=
  (d.time_operator hs).differentiableAt.hasDerivAt
theorem WholeLineChiPosCoMovingRestartData.space_hasDerivAt
    {p : CMParams} {u₀ : WholeLineBUC} {c t₀ G : ℝ}
    (d : WholeLineChiPosCoMovingRestartData p u₀ c t₀ G)
    {s z : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y : ℝ => d.q s y)
      (deriv (fun y : ℝ => d.q s y) z) z :=
  ((d.slice_contDiff_two hs).differentiable (by norm_num)).differentiableAt.hasDerivAt
theorem WholeLineChiPosCoMovingRestartData.space_deriv_hasDerivAt
    {p : CMParams} {u₀ : WholeLineBUC} {c t₀ G : ℝ}
    (d : WholeLineChiPosCoMovingRestartData p u₀ c t₀ G)
    {s z : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y : ℝ => deriv (fun x : ℝ => d.q s x) y)
      (deriv (fun y : ℝ => deriv (fun x : ℝ => d.q s x) y) z) z :=
  (d.slice_contDiff_two hs).differentiable_deriv_two.differentiableAt.hasDerivAt
/-- Expanded nondivergence-form PDE for a co-moving restart. -/
theorem WholeLineChiPosCoMovingRestartData.expanded_pde
    {p : CMParams} {u₀ : WholeLineBUC} {c t₀ G : ℝ}
    (d : WholeLineChiPosCoMovingRestartData p u₀ c t₀ G)
    {s z : ℝ} (hs : 0 < s) :
    deriv (fun r : ℝ => d.q r z) s =
      deriv (fun y : ℝ => deriv (fun x : ℝ => d.q s x) y) z +
        c * deriv (fun y : ℝ => d.q s y) z -
        p.χ *
          (p.m * (d.q s z) ^ (p.m - 1) *
              deriv (fun y : ℝ => d.q s y) z *
              deriv (frozenElliptic p (d.q s)) z +
            (d.q s z) ^ p.m *
              (frozenElliptic p (d.q s) z - (d.q s z) ^ p.γ)) +
        reactionFun p.α (d.q s z) := by
  have hiter : iteratedDeriv 2 (d.q s) z =
      deriv (fun y : ℝ => deriv (fun x : ℝ => d.q s x) y) z := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
  calc
    deriv (fun r : ℝ => d.q r z) s =
        paperWaveOperator p c (d.q s) (d.q s) z :=
      (d.time_operator hs).deriv
    _ = iteratedDeriv 2 (d.q s) z + c * deriv (d.q s) z -
          p.χ *
            (p.m * (d.q s z) ^ (p.m - 1) * deriv (d.q s) z *
                deriv (frozenElliptic p (d.q s)) z +
              (d.q s z) ^ p.m *
                (frozenElliptic p (d.q s) z - (d.q s z) ^ p.γ)) +
          reactionFun p.α (d.q s z) :=
      paperWaveOperator_fixedPoint_eq_bufferedForm_of_pos p (d.positive hs)
    _ = _ := by rw [hiter]
/-- Apply the finite-slab weighted floor comparison on an arbitrary forward
time, using the regularity stored in a co-moving restart. -/
theorem WholeLineChiPosCoMovingRestartData.ge_of_weighted_buffered_floor
    {p : CMParams} {u₀ : WholeLineBUC} {c t₀ G : ℝ}
    (d : WholeLineChiPosCoMovingRestartData p u₀ c t₀ G)
    (hchi : 0 < p.χ) {x₀ R ell M : ℝ} {b : ℝ → ℝ}
    (hR : 0 ≤ R) (hell : 0 ≤ ell) (hM : 0 ≤ M)
    (hellM : ell ≤ M) (hMG : M ≤ G)
    (hcontb : Continuous b)
    (hqlocal : ∀ s, 0 ≤ s → ∀ x, x ≤ x₀ + R →
      d.q s x ∈ Set.Icc ell M)
    (hbrange : ∀ s, 0 ≤ s → b s ∈ Set.Icc (0 : ℝ) M)
    (hinit : ∀ x ∈ Set.Iic x₀, b 0 ≤ d.q 0 x)
    (hbuffer : ∀ s, 0 ≤ s →
      ∀ x ∈ Set.Icc x₀ (x₀ + R), b s ≤ d.q s x)
    (htimeb : ∀ ⦃s : ℝ⦄, 0 < s → HasDerivAt b (deriv b s) s)
    (hpdeb : ∀ ⦃s : ℝ⦄, 0 < s →
      deriv b s ≤ b s * (1 - (b s) ^ p.α) -
        p.χ * (b s) ^ p.m * (M ^ p.γ - (b s) ^ p.γ) -
        p.χ * (b s) ^ p.m * (Real.exp (-R) / 2) * G ^ p.γ) :
    ∀ s, 0 ≤ s → ∀ x ∈ Set.Iic x₀, b s ≤ d.q s x := by
  intro s hs x hx
  let T : ℝ := s + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have hcomp := leftHalfLine_ge_of_weighted_buffered_chiPos_floor
    p hchi (T := T) (x₀ := x₀) (R := R) (c := c)
      (ell := ell) (M := M) (G := G) (q := d.q) (b := b)
      hT hR hell hM hellM hMG d.continuous hcontb
      (fun r hr y => d.mem_Icc hr.1 y)
      (fun r hr y hy => hqlocal r hr.1 y hy)
      (fun r hr => hbrange r hr.1) hinit
      (fun r hr y hy => hbuffer r hr.1 y hy)
      (fun _r _y hr => d.time_hasDerivAt hr.1)
      (fun _r _y hr => d.space_hasDerivAt hr.1)
      (fun _r _y hr => d.space_deriv_hasDerivAt hr.1)
      (fun _r hr => htimeb hr.1)
      (fun _r _y hr _hy => d.expanded_pde hr.1)
      (fun _r hr => hpdeb hr.1)
  exact hcomp s ⟨hs, by dsimp [T]; linarith⟩ x hx
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology Set Real
open Chemotaxis

theorem solution
    (p : CMParams) (hchi : 0 < p.χ) (hchi_lt : p.χ < 1)
    (hcritical : p.α = p.m + p.γ - 1)
    (hceiling : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft : StrictlyPositiveAtLeft u₀.1) (c : ℝ)
    {G delta R cut Tbuf : ℝ}
    (old : ChiPosHalfLineRectangle p c
      (wholeLineCauchyGlobalU p u₀))
    (hG : 0 ≤ G) (hMG : old.M ≤ G)
    (hglobal : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x,
      wholeLineCauchyGlobalU p u₀ t x ≤ G)
    (hR : 0 ≤ R) (hcutR_old : cut + R ≤ old.cut)
    (targets : ChiPosHalfLineRoundTargets p old.ell old.M delta)
    (hbuffer : ∀ t, Tbuf ≤ t → ∀ z ∈ Set.Icc cut (cut + R),
      coMovingPath c (wholeLineCauchyGlobalU p u₀) t z ∈
        Set.Ioo targets.Lraw targets.Araw)
    (htail : p.χ * targets.Lraw ^ (p.m - 1) *
        (Real.exp (-R) / 2) * G ^ p.γ <
      chiPosFloorGap p old.M targets.Lraw) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ old.start ≤ t₁ ∧ Tbuf ≤ t₁ ∧
      ∀ t, t₁ ≤ t → ∀ z, z ≤ cut →
        targets.L ≤
          coMovingPath c (wholeLineCauchyGlobalU p u₀) t z := by
  let tau : ℝ := Real.exp (-R) / 2
  have htau : 0 ≤ tau := by dsimp [tau]; positivity
  have hM : 0 ≤ old.M := zero_le_one.trans old.one_lt_M.le
  have hreserve :
      0 < chiPosHalfLineFloorReserve p old.M targets.Lraw tau G :=
    chiPosHalfLineFloorReserve_pos_of_tail_lt (by simpa [tau] using htail)
  let t₀ : ℝ := max (max old.start Tbuf) 1
  have ht₀ : 0 < t₀ :=
    zero_lt_one.trans_le (le_max_right (max old.start Tbuf) 1)
  have hold_t₀ : old.start ≤ t₀ :=
    (le_max_left old.start Tbuf).trans
      (le_max_left (max old.start Tbuf) 1)
  have hTbuf_t₀ : Tbuf ≤ t₀ :=
    (le_max_right old.start Tbuf).trans
      (le_max_left (max old.start Tbuf) 1)
  let floorData := wholeLineCauchyGlobal_positiveCoMovingRestartData
    p hceiling u₀ hu₀ hleft c ht₀ hglobal
  have hfloorLocal : ∀ s, 0 ≤ s → ∀ z, z ≤ cut + R →
      floorData.q s z ∈ Set.Icc old.ell old.M := by
    intro s hs z hz
    rw [floorData.eq_global hs z]
    exact old.bounds (t₀ + s)
      (hold_t₀.trans (le_add_of_nonneg_right hs)) z
      (hz.trans hcutR_old)
  have hfloorBuffer : ∀ s, 0 ≤ s →
      ∀ z ∈ Set.Icc cut (cut + R), targets.Lraw < floorData.q s z := by
    intro s hs z hz
    rw [floorData.eq_global hs z]
    exact (hbuffer (t₀ + s)
      (hTbuf_t₀.trans (le_add_of_nonneg_right hs)) z hz).1
  let floorRate : ℝ :=
    chiPosHalfLineFloorRate p old.M old.ell targets.Lraw tau G
  let floorBarrier : ℝ → ℝ :=
    chiZeroKPPFloor old.ell targets.Lraw floorRate
  have hfloorRate : 0 < floorRate := by
    exact chiPosHalfLineFloorRate_pos old.ell_pos
      (targets.ell_lt_L.trans targets.L_lt_Lraw) hreserve
  have hfloorInit : ∀ z ∈ Set.Iic cut,
      floorBarrier 0 ≤ floorData.q 0 z := by
    intro z hz
    rw [show floorBarrier 0 = old.ell by simp [floorBarrier]]
    rw [floorData.eq_global (s := 0) le_rfl z]
    have hcut_old : cut ≤ old.cut := by
      have hcutR : cut ≤ cut + R := by linarith
      exact hcutR.trans hcutR_old
    simpa using (old.bounds t₀ hold_t₀ z (hz.trans hcut_old)).1
  have hfloorRange : ∀ s, 0 ≤ s →
      floorBarrier s ∈ Set.Icc (0 : ℝ) old.M := by
    intro s hs
    have hlo : old.ell ≤ floorBarrier s :=
      chiZeroKPPFloor_ge_start
        (targets.ell_lt_L.trans targets.L_lt_Lraw).le
        hfloorRate.le hs
    have hhi : floorBarrier s ≤ targets.Lraw :=
      chiZeroKPPFloor_le_target
        (targets.ell_lt_L.trans targets.L_lt_Lraw).le
    exact ⟨old.ell_pos.le.trans hlo,
      hhi.trans (targets.Lraw_lt_one.le.trans old.one_lt_M.le)⟩
  have hfloorAll : ∀ s, 0 ≤ s → ∀ z ∈ Set.Iic cut,
      floorBarrier s ≤ floorData.q s z := by
    apply floorData.ge_of_weighted_buffered_floor
        (x₀ := cut) (R := R) (ell := old.ell) (M := old.M)
        (b := floorBarrier) hchi hR old.ell_pos.le hM
        (old.ell_lt_one.trans old.one_lt_M).le hMG
    · rw [continuous_iff_continuousAt]
      intro s
      exact (chiZeroKPPFloor_hasDerivAt
        old.ell targets.Lraw floorRate s).continuousAt
    · exact hfloorLocal
    · exact hfloorRange
    · exact hfloorInit
    · intro s hs z hz
      exact (chiZeroKPPFloor_le_target
        (targets.ell_lt_L.trans targets.L_lt_Lraw).le).trans
          (hfloorBuffer s hs z hz).le
    · intro s hs
      exact (chiZeroKPPFloor_hasDerivAt
        old.ell targets.Lraw floorRate s).differentiableAt.hasDerivAt
    · intro s hs
      have hb := chiZeroKPPFloor_tail_weighted_subsolution
        (p := p) (M := old.M) (C := old.ell) (L := targets.Lraw)
        (tau := tau) (G := G) (t := s) hcritical hchi.le hchi_lt
        old.ell_pos (targets.ell_lt_L.trans targets.L_lt_Lraw)
        targets.Lraw_lt_one.le old.one_lt_M.le htau hG hreserve hs.le
      dsimp [floorBarrier, floorRate, tau] at hb ⊢
      unfold reactionFun at hb
      linarith
  have hfloorTend : Tendsto floorBarrier atTop (nhds targets.Lraw) :=
    chiZeroKPPFloor_tendsto_target hfloorRate
  have hfloorNhd : Set.Ioi targets.L ∈ nhds targets.Lraw :=
    Ioi_mem_nhds targets.L_lt_Lraw
  obtain ⟨Sfloor, hSfloor⟩ := eventually_atTop.1
    (hfloorTend.eventually hfloorNhd)
  let sfloor : ℝ := max Sfloor 0
  have hsfloor : 0 ≤ sfloor := le_max_right Sfloor 0
  have hS_sfloor : Sfloor ≤ sfloor := le_max_left Sfloor 0
  let t₁ : ℝ := t₀ + sfloor
  refine ⟨t₁, by dsimp [t₁]; linarith, ?_, ?_, ?_⟩
  · dsimp [t₁]
    exact hold_t₀.trans (le_add_of_nonneg_right hsfloor)
  · dsimp [t₁]
    exact hTbuf_t₀.trans (le_add_of_nonneg_right hsfloor)
  · intro t ht z hz
    let s : ℝ := t - t₀
    have hs : 0 ≤ s := by dsimp [s, t₁] at ht ⊢; linarith
    have hsettled : Sfloor ≤ s := by
      dsimp [s, t₁] at ht ⊢
      linarith
    have hcomp := hfloorAll s hs z (Set.mem_Iic.mpr hz)
    have hbarrier := (hSfloor s hsettled).le
    rw [floorData.eq_global hs z] at hcomp
    have htime : t₀ + s = t := by dsimp [s]; ring
    rw [htime] at hcomp
    exact hbarrier.trans hcomp
