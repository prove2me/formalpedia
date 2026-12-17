-- Prove2me | solution 1 for SubsysAQEC.Sufficient.transpose_channel_tp
-- status  : ACCEPTED   (prove)
-- author  : @malharmanek
-- created : 2026-12-17T09:49:54.815264+00:00
-- url     : https://prove2.me/submissions/b0edcda7-de1e-45a0-be1b-cbee45d3db6a

import Definitions.hex_75.hex_17.Def_SubsysAQEC_Sufficient_Setting

open Matrix QReversal.NearOpt PeresTerno SubsysAQEC.Sufficient
open scoped ComplexOrder MatrixOrder

theorem solution {a b o ι : Type} [Fintype a] [Fintype b] [Fintype o] [Fintype ι]
    [DecidableEq a] [DecidableEq b] [DecidableEq o] (E : ι → Matrix o (a × b) ℂ) :
    ∑ i, (transposeKraus E i)ᴴ * transposeKraus E i = outSupport E ∧
      IsRecovery E (transposeKraus E) := by
  set N := noiseOfP E with hN
  have hNsum : N = ∑ i, E i * (E i)ᴴ := by
    simp only [hN, noiseOfP, krausUpdate, Matrix.mul_one]
  have hNpsd : N.PosSemidef := by
    rw [hNsum]
    exact Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_self_mul_conjTranspose (E i)
  have hsa : IsSelfAdjoint N := hNpsd.1.isSelfAdjoint
  have hfin := N.finite_real_spectrum
  have hspec : ∀ x ∈ spectrum ℝ N, 0 ≤ x := fun x hx => spectrum_nonneg_of_nonneg hNpsd.nonneg hx
  set S := invSqrt N with hS
  have hSh : Sᴴ = S :=
    (cfc_predicate (fun x : ℝ => (Real.sqrt x)⁻¹) N : IsSelfAdjoint S).isHermitian.eq
  have hsum : ∑ i, (transposeKraus E i)ᴴ * transposeKraus E i = S * N * S := by
    simp only [transposeKraus, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← hN,
      ← hS, hSh]
    rw [hNsum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_assoc]
  have hP : S * N * S = outSupport E := by
    have e1 := cfc_mul (a := N) (fun x : ℝ => (Real.sqrt x)⁻¹) (fun x => x)
      (hfin.continuousOn _) (hfin.continuousOn _)
    have e2 := cfc_mul (a := N) (fun x : ℝ => (Real.sqrt x)⁻¹ * x) (fun x => (Real.sqrt x)⁻¹)
      (hfin.continuousOn _) (hfin.continuousOn _)
    rw [cfc_id' ℝ N] at e1
    rw [e1] at e2
    rw [hS, invSqrt, ← e2, outSupport, supportProj, ← hN]
    refine cfc_congr fun x hx => ?_
    rcases (hspec x hx).eq_or_lt with h0 | hpos
    · subst h0
      simp
    · rw [if_neg hpos.ne']
      have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hpos.le
      have hsp : 0 < Real.sqrt x := Real.sqrt_pos.mpr hpos
      field_simp
      linarith
  have hidem : outSupport E * outSupport E = outSupport E := by
    rw [outSupport, supportProj, ← hN,
      ← cfc_mul (a := N) (fun x : ℝ => if x = 0 then (0 : ℝ) else 1)
        (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) (hfin.continuousOn _) (hfin.continuousOn _)]
    exact cfc_congr fun x _ => by by_cases h : x = 0 <;> simp [h]
  refine ⟨hsum.trans hP, ?_⟩
  unfold IsRecovery
  rw [hsum, hP, hidem, hidem]
