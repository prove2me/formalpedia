-- Prove2me | solution 1 for Chemotaxis.Paper1.leftHalfLine_le_of_weighted_resolver_reaction_supersolution
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:39:05.977801+00:00
-- url     : https://prove2.me/submissions/5acdba98-fba0-4aa3-81b3-b30dfcc2d4e2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Definitions.hex_b1.hex_55.Def_Chemotaxis_Paper1_WaveRotheStep
import Mathlib
import Theorems.hex_69.hex_8b.Thm_Chemotaxis_Paper1_leftHalfLine_nonpos_of_linear_abs_pde

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real
open Chemotaxis

theorem solution
    (p : CMParams) (hchi_pos : 0 < p.χ)
    {T x₀ c M G Dlo : ℝ} {q : ℝ → ℝ → ℝ} {a : ℝ → ℝ}
    (hT : 0 < T) (hM : 0 ≤ M) (hMG : M ≤ G)
    (hcontq : Continuous (fun z : ℝ × ℝ => q z.1 z.2))
    (hconta : Continuous a)
    (hqglobal : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      q t x ∈ Set.Icc (0 : ℝ) G)
    (hqleft : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic x₀,
      q t x ∈ Set.Icc (0 : ℝ) M)
    (harange : ∀ t ∈ Set.Icc (0 : ℝ) T,
      a t ∈ Set.Icc (0 : ℝ) M)
    (hinit : ∀ x ∈ Set.Iic x₀, q 0 x ≤ a 0)
    (hboundary : ∀ t ∈ Set.Icc (0 : ℝ) T, q t x₀ ≤ a t)
    (htimeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => q s x)
        (deriv (fun s : ℝ => q s x) t) t)
    (hspace1q : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => q t y)
        (deriv (fun y : ℝ => q t y) x) x)
    (hspace2q : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => q t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x) x)
    (htimea : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt a (deriv a t) t)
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
    (hresolver : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T → x < x₀ →
      Dlo ≤ frozenElliptic p (q t) x)
    (hpdea : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      reactionFun p.α (a t) +
          p.χ * (a t) ^ p.m * ((a t) ^ p.γ - Dlo) ≤
        deriv a t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic x₀, q t x ≤ a t := by
  let d : ℝ → ℝ → ℝ := fun t x => q t x - a t
  let Kbase : ℝ := reactionLip p.α M
  let Kpow : ℝ := p.χ *
    (rpowLip (p.m + p.γ) M + |Dlo| * rpowLip p.m M)
  let Ksource : ℝ := Kbase + Kpow
  let Kgrad : ℝ :=
    |p.χ| * p.m * M ^ (p.m - 1) * G ^ p.γ
  let K : ℝ := |c| + Kgrad
  have hG : 0 ≤ G := hM.trans hMG
  have hmγ : 1 ≤ p.m + p.γ := by linarith [p.hm, p.hγ]
  have hKbase : 0 ≤ Kbase := reactionLip_nonneg p.hα hM
  have hKpow : 0 ≤ Kpow := by
    dsimp [Kpow]
    exact mul_nonneg hchi_pos.le (add_nonneg
      (rpowLip_nonneg hmγ hM)
      (mul_nonneg (abs_nonneg _) (rpowLip_nonneg p.hm hM)))
  have hKsource : 0 ≤ Ksource := add_nonneg hKbase hKpow
  have hKgrad : 0 ≤ Kgrad := by
    dsimp [Kgrad]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (abs_nonneg _) (zero_le_one.trans p.hm))
          (Real.rpow_nonneg hM _))
      (Real.rpow_nonneg hG _)
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hcontd : Continuous (fun z : ℝ × ℝ => d z.1 z.2) := by
    exact hcontq.sub (hconta.comp continuous_fst)
  have hupperd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic x₀,
      d t x ≤ M := by
    intro t ht x hx
    dsimp [d]
    linarith [(hqleft t ht x hx).2, (harange t ht).1]
  have hinitd : ∀ x ∈ Set.Iic x₀, d 0 x ≤ 0 := by
    intro x hx
    exact sub_nonpos.mpr (hinit x hx)
  have hboundaryd : ∀ t ∈ Set.Icc (0 : ℝ) T, d t x₀ ≤ 0 := by
    intro t ht
    exact sub_nonpos.mpr (hboundary t ht)
  have htimed : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => d s x)
        (deriv (fun s : ℝ => d s x) t) t := by
    intro t x ht
    have hraw := (htimeq (t := t) (x := x) ht).sub (htimea ht)
    exact hraw.differentiableAt.hasDerivAt
  have hspace1d : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => d t y)
        (deriv (fun y : ℝ => d t y) x) x := by
    intro t x ht
    have hraw := (hspace1q (t := t) (x := x) ht).sub_const (a t)
    simpa [d] using hraw.differentiableAt.hasDerivAt
  have hderivd : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T → ∀ y,
      deriv (fun z : ℝ => d t z) y =
        deriv (fun z : ℝ => q t z) y := by
    intro t ht y
    have hraw := (hspace1q (t := t) (x := y) ht).sub_const (a t)
    exact hraw.deriv
  have hspace2d : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => d t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => d t z) y) x) x := by
    intro t x ht
    have hfun : (fun y : ℝ => deriv (fun z : ℝ => d t z) y) =
        fun y => deriv (fun z : ℝ => q t z) y := by
      funext y
      exact hderivd ht y
    rw [hfun]
    exact hspace2q ht
  have hpderd : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T → x < x₀ →
      deriv (fun s : ℝ => d s x) t ≤
        deriv (fun y : ℝ => deriv (fun z : ℝ => d t z) y) x +
          K * |deriv (fun y : ℝ => d t y) x| +
            Ksource * |d t x| := by
    intro t x ht hx
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    have hqx := hqleft t htIcc x (Set.mem_Iic.mpr hx.le)
    have ha := harange t htIcc
    have hsliceCont : Continuous (q t) :=
      hcontq.comp (continuous_const.prodMk continuous_id)
    have hsliceC : IsCUnifBdd (q t) := by
      refine ⟨hsliceCont, ⟨G, ?_⟩⟩
      intro y
      rw [abs_of_nonneg (hqglobal t htIcc y).1]
      exact (hqglobal t htIcc y).2
    have hvG : frozenElliptic p (q t) x ≤ G ^ p.γ := by
      apply frozenElliptic_le_of_rpow_le p
        (Real.rpow_nonneg hG p.γ) hsliceCont
        (fun y => (hqglobal t htIcc y).1)
      intro y
      exact Real.rpow_le_rpow (hqglobal t htIcc y).1
        (hqglobal t htIcc y).2 (zero_le_one.trans p.hγ)
    have hvxG : |deriv (frozenElliptic p (q t)) x| ≤ G ^ p.γ :=
      (frozenElliptic_deriv_abs_le p hsliceC
        (fun y => (hqglobal t htIcc y).1) x).trans hvG
    have hqmM : (q t x) ^ (p.m - 1) ≤ M ^ (p.m - 1) :=
      Real.rpow_le_rpow hqx.1 hqx.2 (sub_nonneg.mpr p.hm)
    have hdx : deriv (fun y : ℝ => d t y) x =
        deriv (fun y : ℝ => q t y) x := hderivd ht x
    have hchemGrad :
        -(p.χ * (p.m * (q t x) ^ (p.m - 1) *
            deriv (fun y : ℝ => q t y) x *
            deriv (frozenElliptic p (q t)) x)) ≤
          Kgrad * |deriv (fun y : ℝ => d t y) x| := by
      calc
        -(p.χ * (p.m * (q t x) ^ (p.m - 1) *
              deriv (fun y : ℝ => q t y) x *
              deriv (frozenElliptic p (q t)) x))
            ≤ |p.χ * (p.m * (q t x) ^ (p.m - 1) *
              deriv (fun y : ℝ => q t y) x *
              deriv (frozenElliptic p (q t)) x)| :=
          (le_abs_self _).trans_eq (abs_neg _)
        _ = |p.χ| * p.m * (q t x) ^ (p.m - 1) *
              |deriv (fun y : ℝ => d t y) x| *
              |deriv (frozenElliptic p (q t)) x| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (zero_le_one.trans p.hm),
            abs_of_nonneg (Real.rpow_nonneg hqx.1 _), hdx]
          ring
        _ ≤ Kgrad * |deriv (fun y : ℝ => d t y) x| := by
          have hcoef0 : 0 ≤ |p.χ| * p.m :=
            mul_nonneg (abs_nonneg _) (zero_le_one.trans p.hm)
          have hdx0 : 0 ≤ |deriv (fun y : ℝ => d t y) x| := abs_nonneg _
          have hpowV :
              (q t x) ^ (p.m - 1) *
                  |deriv (frozenElliptic p (q t)) x| ≤
                M ^ (p.m - 1) * G ^ p.γ :=
            mul_le_mul hqmM hvxG (abs_nonneg _)
              (Real.rpow_nonneg hM _)
          dsimp [Kgrad]
          calc
            |p.χ| * p.m * (q t x) ^ (p.m - 1) *
                  |deriv (fun y : ℝ => d t y) x| *
                  |deriv (frozenElliptic p (q t)) x| =
                (|p.χ| * p.m) * |deriv (fun y : ℝ => d t y) x| *
                  ((q t x) ^ (p.m - 1) *
                    |deriv (frozenElliptic p (q t)) x|) := by ring
            _ ≤ (|p.χ| * p.m) * |deriv (fun y : ℝ => d t y) x| *
                  (M ^ (p.m - 1) * G ^ p.γ) :=
              mul_le_mul_of_nonneg_left hpowV (mul_nonneg hcoef0 hdx0)
            _ = |p.χ| * p.m * M ^ (p.m - 1) * G ^ p.γ *
                  |deriv (fun y : ℝ => d t y) x| := by ring
    have habsd : |d t x| = |q t x - a t| := rfl
    have hpowAdd : ∀ {z : ℝ}, 0 ≤ z →
        z ^ p.m * z ^ p.γ = z ^ (p.m + p.γ) := by
      intro z hz
      by_cases hz0 : z = 0
      · subst z
        rw [Real.zero_rpow (by linarith [p.hm] : p.m ≠ 0),
          Real.zero_rpow (by linarith [p.hγ] : p.γ ≠ 0),
          Real.zero_rpow (by linarith [p.hm, p.hγ] : p.m + p.γ ≠ 0)]
        ring
      · exact (Real.rpow_add (lt_of_le_of_ne hz (Ne.symm hz0)) p.m p.γ).symm
    have hpowMLip := (rpow_m_lipschitz_on_Icc
      (m := p.m) (M := M) p.hm hM).dist_le_mul
        (q t x) hqx (a t) ha
    rw [Real.coe_toNNReal _ (rpowLip_nonneg p.hm hM)] at hpowMLip
    have hpowMAbs : |(q t x) ^ p.m - (a t) ^ p.m| ≤
        rpowLip p.m M * |q t x - a t| := by
      simpa [Real.dist_eq] using hpowMLip
    have hpowMγLip := (rpow_m_lipschitz_on_Icc
      (m := p.m + p.γ) (M := M) hmγ hM).dist_le_mul
        (q t x) hqx (a t) ha
    rw [Real.coe_toNNReal _ (rpowLip_nonneg hmγ hM)] at hpowMγLip
    have hpowMγAbs :
        |(q t x) ^ (p.m + p.γ) - (a t) ^ (p.m + p.γ)| ≤
          rpowLip (p.m + p.γ) M * |q t x - a t| := by
      simpa [Real.dist_eq] using hpowMγLip
    have hDloTerm :
        -(Dlo * ((q t x) ^ p.m - (a t) ^ p.m)) ≤
          |Dlo| * |(q t x) ^ p.m - (a t) ^ p.m| := by
      calc
        -(Dlo * ((q t x) ^ p.m - (a t) ^ p.m)) ≤
            |-(Dlo * ((q t x) ^ p.m - (a t) ^ p.m))| := le_abs_self _
        _ = |Dlo| * |(q t x) ^ p.m - (a t) ^ p.m| := by
          rw [abs_neg, abs_mul]
    have hcore :
        ((q t x) ^ (p.m + p.γ) - (a t) ^ (p.m + p.γ)) -
            Dlo * ((q t x) ^ p.m - (a t) ^ p.m) ≤
          (rpowLip (p.m + p.γ) M + |Dlo| * rpowLip p.m M) *
            |q t x - a t| := by
      have hDloBound := mul_le_mul_of_nonneg_left hpowMAbs (abs_nonneg Dlo)
      calc
        ((q t x) ^ (p.m + p.γ) - (a t) ^ (p.m + p.γ)) -
              Dlo * ((q t x) ^ p.m - (a t) ^ p.m) ≤
            |(q t x) ^ (p.m + p.γ) - (a t) ^ (p.m + p.γ)| +
              |Dlo| * |(q t x) ^ p.m - (a t) ^ p.m| :=
          add_le_add (le_abs_self _) hDloTerm
        _ ≤ rpowLip (p.m + p.γ) M * |q t x - a t| +
              |Dlo| * (rpowLip p.m M * |q t x - a t|) :=
          add_le_add hpowMγAbs hDloBound
        _ = (rpowLip (p.m + p.γ) M + |Dlo| * rpowLip p.m M) *
              |q t x - a t| := by ring
    have hcoupledDiff :
        p.χ * (q t x) ^ p.m * ((q t x) ^ p.γ - Dlo) -
            p.χ * (a t) ^ p.m * ((a t) ^ p.γ - Dlo) ≤
          Kpow * |d t x| := by
      calc
        p.χ * (q t x) ^ p.m * ((q t x) ^ p.γ - Dlo) -
              p.χ * (a t) ^ p.m * ((a t) ^ p.γ - Dlo) =
            p.χ *
              (((q t x) ^ (p.m + p.γ) - (a t) ^ (p.m + p.γ)) -
                Dlo * ((q t x) ^ p.m - (a t) ^ p.m)) := by
          rw [← hpowAdd hqx.1, ← hpowAdd ha.1]
          ring
        _ ≤ p.χ *
              ((rpowLip (p.m + p.γ) M + |Dlo| * rpowLip p.m M) *
                |q t x - a t|) :=
          mul_le_mul_of_nonneg_left hcore hchi_pos.le
        _ = Kpow * |d t x| := by
          rw [habsd]
          dsimp [Kpow]
          ring
    have hchemResolver :
        p.χ * (q t x) ^ p.m *
            ((q t x) ^ p.γ - frozenElliptic p (q t) x) ≤
          p.χ * (q t x) ^ p.m * ((q t x) ^ p.γ - Dlo) := by
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left (hresolver (t := t) (x := x) ht hx) ((q t x) ^ p.γ))
        (mul_nonneg hchi_pos.le (Real.rpow_nonneg hqx.1 _))
    have hLip := (reaction_lipschitz_on_Icc
      (a := p.α) (M := M) p.hα hM).dist_le_mul
        (q t x) hqx (a t) ha
    rw [Real.coe_toNNReal _ hKbase] at hLip
    have hreaction :
        reactionFun p.α (q t x) - reactionFun p.α (a t) ≤
          Kbase * |d t x| := by
      exact (le_abs_self _).trans (by simpa [d, Real.dist_eq] using hLip)
    have hsource :
        p.χ * (q t x) ^ p.m *
              ((q t x) ^ p.γ - frozenElliptic p (q t) x) +
            reactionFun p.α (q t x) - deriv a t ≤
          Ksource * |d t x| := by
      dsimp [Ksource]
      nlinarith [hchemResolver, hcoupledDiff, hreaction, hpdea ht]
    have hdt : deriv (fun s : ℝ => d s x) t =
        deriv (fun s : ℝ => q s x) t - deriv a t := by
      exact ((htimeq (t := t) (x := x) ht).sub (htimea ht)).deriv
    have hfun : (fun y : ℝ => deriv (fun z : ℝ => d t z) y) =
        fun y => deriv (fun z : ℝ => q t z) y := by
      funext y
      exact hderivd ht y
    have hdxx : deriv (fun y : ℝ => deriv (fun z : ℝ => d t z) y) x =
        deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x := by
      rw [hfun]
    have hcdrift : c * deriv (fun y : ℝ => d t y) x ≤
        |c| * |deriv (fun y : ℝ => d t y) x| := by
      exact (le_abs_self _).trans (by rw [abs_mul])
    have hcEq : c * deriv (fun y : ℝ => q t y) x =
        c * deriv (fun y : ℝ => d t y) x := by
      rw [hdx]
    rw [hdt, hpdeq ht hx, hdxx]
    dsimp [K]
    nlinarith [hchemGrad, hsource, hcdrift, hcEq]
  have hdnonpos := leftHalfLine_nonpos_of_linear_abs_pde
    hT hM hK hKsource hcontd hupperd hinitd hboundaryd htimed hspace1d
      hspace2d hpderd
  intro t ht x hx
  exact sub_nonpos.mp (hdnonpos t ht x hx)
