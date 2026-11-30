-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.core_rational_equation_of_ratio_chart_transport
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T08:23:55.160165+00:00
-- url     : https://prove2.me/submissions/2a5c6e55-59ed-4a32-91d9-1a0b4ea06b00

import Definitions.hex_04.hex_09.Def_HodgeComputerFourPlusTwoWormholeBridge
import Theorems.hex_58.hex_1c.Thm_HodgeComputer_FourPlusTwoResidual_ratioChart_transport
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
noncomputable section

open HodgeComputer.FourPlusTwoResidual
open MvPolynomial
open scoped BigOperators

theorem solution
    {K : Type} [Field K] [CharZero K]
    [Algebra (MvPolynomial (Fin 4) ℂ) K]
    [IsFractionRing (MvPolynomial (Fin 4) ℂ) K]
    (δ : Fin 4 → Derivation ℤ K K)
    (_hδ : ∀ (i : Fin 4) (p : MvPolynomial (Fin 4) ℂ),
      δ i (algebraMap (MvPolynomial (Fin 4) ℂ) K p) =
        algebraMap (MvPolynomial (Fin 4) ℂ) K (MvPolynomial.pderiv i p))
    (Dr Ds Dt : Derivation ℤ K K)
    (a s t P qr qs qt : K)
    (hW : RatioChartT4Witness Dr Ds Dt a s t P qr qs qt)
    (hP : a ^ 6 * P = algebraMap (MvPolynomial (Fin 4) ℂ) K core)
    (hSrc : a ^ 6 * t ^ 3 = algebraMap (MvPolynomial (Fin 4) ℂ) K coreSource)
    (hFrame1 : ∀ z : K, δ 1 z = Dr z / a)
    (hFrame2 : ∀ z : K, δ 2 z = (Dt z - s / t * Ds z) / a)
    (hFrame3 : ∀ z : K, δ 3 z = Ds z / (a * t)) :
    ∃ v : Fin 4 → K, CoreRationalEquation δ v := by
  obtain ⟨ha, ht, hDra, hDsa, hDta, hDrt, hDst, hDtt, hDss, hSrcT4⟩ := hW
  -- Transported homogenized identity from the proved chart-transport lemma.
  have htrans :=
    ratioChart_transport Dr Ds Dt a s t P qr qs qt ha ht hDra hDsa hDta hDrt hDst hDtt
      hDss hSrcT4
  -- Standard transported components: `pa = 0`, and `(pb,pc,pd)` as in `ratioChart_transport`.
  let pb : K := (2 : K) * a * qr / (3 * t)
  let pc : K := (2 : K) * a * qt / (3 * t)
  let pd : K := (2 : K) * a * (s * qt + t * qs) / (3 * t)
  let v : Fin 4 → K := fun i =>
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => pb
    | ⟨2, _⟩ => pc
    | ⟨3, _⟩ => pd
  refine ⟨v, ?_⟩
  -- Goal: `∑ vᵢ δᵢ(ι core) − (3/2)·ι(core)·∑ δᵢ(vᵢ) = ι(coreSource)`.
  dsimp only [CoreRationalEquation]
  -- Expand Fin-4 sums; the `v₀ = 0` slot contributes nothing (including `δ₀(0) = 0`).
  simp only [Fin.sum_univ_four]
  have hv0 : v 0 = 0 := rfl
  have hv1 : v 1 = pb := rfl
  have hv2 : v 2 = pc := rfl
  have hv3 : v 3 = pd := rfl
  rw [hv0, hv1, hv2, hv3]
  -- `δ 0 0 = 0` and `0 * _ = 0`.
  have hδ0 : (δ 0) (0 : K) = 0 := (δ 0).map_zero
  simp only [zero_mul, hδ0, zero_add]
  -- Rewrite potential / source via homogenization hypotheses.
  rw [← hP, ← hSrc]
  -- Identify chart directional operators with `δ₁,δ₂,δ₃` via the frame.
  set H : K := a ^ 6 * P
  have hdbH : δ 1 H = Dr H / a := hFrame1 H
  have hdcH : δ 2 H = (Dt H - s / t * Ds H) / a := hFrame2 H
  have hddH : δ 3 H = Ds H / (a * t) := hFrame3 H
  have hdbpb : δ 1 pb = Dr pb / a := hFrame1 pb
  have hdcpc : δ 2 pc = (Dt pc - s / t * Ds pc) / a := hFrame2 pc
  have hddpd : δ 3 pd = Ds pd / (a * t) := hFrame3 pd
  -- `htrans` is definitionally the same identity after unfolding its `let`s.
  -- Convert our goal into that identity.
  change
    pb * δ 1 H + pc * δ 2 H + pd * δ 3 H -
        (3 / 2 : K) * H * (δ 1 pb + δ 2 pc + δ 3 pd) =
      a ^ 6 * t ^ 3
  rw [hdbH, hdcH, hddH, hdbpb, hdcpc, hddpd]
  -- Match the `let`-bound names in `ratioChart_transport`'s conclusion.
  exact htrans
