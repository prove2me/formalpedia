-- Prove2me | Definitions.hex_41.hex_bd.Def_RNotes_PartII_Chapter01_RogersFineReciprocalEndpoint
-- name    : RNotes_PartII_Chapter01_RogersFineReciprocalEndpoint
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:43:50.728978+00:00
-- url     : https://prove2.me/theorems/41bdae25-ce78-5b58-afc4-dd9c28eae1e2
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.RogersFineReciprocalEndpoint
-- statement:
--   Support module `RNotes.PartII.Chapter01.RogersFineReciprocalEndpoint` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 20 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.RogersFineReciprocalEndpoint of the rnote repository at 70aab5fc.

import Definitions.hex_1c.hex_88.Def_RNotes_PartII_Chapter01_RogersFine
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Reciprocal-parameter endpoint of the Rogers--Fine identity

The source repeatedly substitutes `a = c / tau` in Rogers--Fine and lets
`tau` tend to zero.  The finite product

```text
  tau^n (c/tau;Q)_n = product j<n, (tau-c*Q^j)
```

has a polynomial endpoint.  This module packages that continuation and the
single Tannery argument needed to pass it through both Rogers--Fine series.
-/

namespace RNotes.PartII.Chapter01.RogersFineReciprocalEndpoint

open RNotes
open Filter
open scoped Topology

noncomputable def leftTerm (c b Q τ : ℂ) (n : ℕ) : ℂ :=
  Entry_1_6_1.affinePochhammer τ c Q n *
    (Upstream.finiteQPoch b Q n)⁻¹

noncomputable def leftSeries (c b Q τ : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm c b Q τ n

noncomputable def rightTerm (c b Q τ : ℂ) (n : ℕ) : ℂ :=
  Entry_1_6_1.affinePochhammer τ c Q n *
    Entry_1_6_1.affinePochhammer b (c * Q) Q n *
    Q ^ (n * (n - 1)) * (1 - c * Q ^ (2 * n)) *
    (Upstream.finiteQPoch b Q n)⁻¹ *
    (Upstream.finiteQPoch (τ * Q) Q n)⁻¹

noncomputable def rightSeries (c b Q τ : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm c b Q τ n

theorem affinePochhammer_eq_scaledFinitePoch
    (a b Q : ℂ) (n : ℕ) :
    Entry_1_6_1.affinePochhammer a b Q n =
      Entry_1_3_2.scaledFinitePoch a (-b) Q n := by
  unfold Entry_1_6_1.affinePochhammer Entry_1_3_2.scaledFinitePoch
  apply Finset.prod_congr rfl
  intro j hj
  ring

theorem leftTerm_eq_rogersFine
    (c b Q τ : ℂ) (hτ : τ ≠ 0) (n : ℕ) :
    leftTerm c b Q τ n =
      RogersFine.leftTerm (c / τ) b Q τ n := by
  rw [leftTerm, RogersFine.leftTerm,
    Entry_1_6_1.affinePochhammer_eq_scaled τ c Q n hτ]
  rw [div_eq_mul_inv]
  ring

theorem rightTerm_eq_rogersFine
    (c b Q τ : ℂ) (hτ : τ ≠ 0) (n : ℕ) :
    rightTerm c b Q τ n =
      RogersFine.rightTerm (c / τ) b Q τ n := by
  rw [rightTerm, RogersFine.rightTerm, RogersFine.coreTerm,
    RogersFine.coreNumerator, RogersFine.coreDenominator,
    RogersFine.homogeneousPochhammer,
    Entry_1_6_1.affinePochhammer_eq_scaled τ c Q n hτ]
  have hct : c / τ * τ = c := by field_simp [hτ]
  rw [hct]
  rw [div_eq_mul_inv]
  ring

theorem deformedIdentity
    (c b Q τ : ℂ) (hsource : RogersFine.sourceDomain Q τ)
    (hb : RogersFine.DenominatorAdmissible b Q) (hτ : τ ≠ 0) :
    (1 - τ) * leftSeries c b Q τ = rightSeries c b Q τ := by
  have h := RogersFine.identity (c / τ) b Q τ hsource hb
  rw [RogersFine.statement] at h
  rw [leftSeries, rightSeries]
  convert h using 1 <;> (try rfl)
  · congr 1
    exact tsum_congr (leftTerm_eq_rogersFine c b Q τ hτ)
  · exact tsum_congr (rightTerm_eq_rogersFine c b Q τ hτ)

def endpointPath (Q : ℂ) (N : ℕ) : ℂ :=
  Q ^ (N + 1)

theorem endpointPath_ne_zero (Q : ℂ) (hQ0 : Q ≠ 0) (N : ℕ) :
    endpointPath Q N ≠ 0 :=
  pow_ne_zero (N + 1) hQ0

theorem endpointPath_norm_lt_one (Q : ℂ) (hQ : ‖Q‖ < 1) (N : ℕ) :
    ‖endpointPath Q N‖ < 1 := by
  rw [endpointPath, norm_pow]
  exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)

theorem tendsto_endpointPath (Q : ℂ) (hQ : ‖Q‖ < 1) :
    Tendsto (endpointPath Q) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ
  first | exact ht.mul_const Q | (have hsimpa_aux := ht.mul_const Q; simp [endpointPath, pow_succ] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := ht.mul_const Q; simp [endpointPath, pow_succ] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta endpointPath; simpa [endpointPath, pow_succ] using ht.mul_const Q) | (delta pow_succ; simpa [endpointPath, pow_succ] using ht.mul_const Q) | simpa [endpointPath, pow_succ] using ht.mul_const Q

theorem tendsto_affinePochhammer_endpointPath
    (c Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        Entry_1_6_1.affinePochhammer (endpointPath Q N) c Q n)
      atTop (𝓝 (Entry_1_6_1.affinePochhammer 0 c Q n)) := by
  induction n with
  | zero => simp [Entry_1_6_1.affinePochhammer]
  | succ n ih =>
      simpa only [Entry_1_6_1.affinePochhammer_succ] using
        ih.mul ((tendsto_endpointPath Q hQ).sub_const (c * Q ^ n))

theorem tendsto_finiteQPoch_endpointPath
    (Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        Upstream.finiteQPoch (endpointPath Q N * Q) Q n)
      atTop (𝓝 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show (1 : ℂ) = 1 * 1 by ring]
      apply ih.mul
      have ht := (tendsto_endpointPath Q hQ).mul_const (Q * Q ^ n)
      simpa [Upstream.finiteQPoch_succ, mul_assoc] using
        tendsto_const_nhds.sub ht

theorem tendsto_leftTerm
    (c b Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    Tendsto (fun N : ℕ => leftTerm c b Q (endpointPath Q N) n)
      atTop (𝓝 (leftTerm c b Q 0 n)) := by
  unfold leftTerm
  exact (tendsto_affinePochhammer_endpointPath c Q hQ n).mul_const _

theorem tendsto_rightTerm
    (c b Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    Tendsto (fun N : ℕ => rightTerm c b Q (endpointPath Q N) n)
      atTop (𝓝 (rightTerm c b Q 0 n)) := by
  have hden := tendsto_finiteQPoch_endpointPath Q hQ n
  have haff := tendsto_affinePochhammer_endpointPath c Q hQ n
  have ht :=
    (((((haff.mul_const
      (Entry_1_6_1.affinePochhammer b (c * Q) Q n)).mul_const
        (Q ^ (n * (n - 1)))).mul_const
          (1 - c * Q ^ (2 * n))).mul_const
            (Upstream.finiteQPoch b Q n)⁻¹).mul
              (hden.inv₀ one_ne_zero))
  simpa [rightTerm, Upstream.finiteQPoch] using ht

theorem norm_affinePochhammer_le
    (a b Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    ‖Entry_1_6_1.affinePochhammer a b Q n‖ ≤
      (‖a‖ + ‖b‖) ^ n := by
  rw [affinePochhammer_eq_scaledFinitePoch]
  simpa using
    Entry_1_3_2.norm_scaledFinitePoch_le_general a (-b) Q hQ n

theorem tendsto_leftSeries
    (c b Q : ℂ) (hQ : ‖Q‖ < 1) (hc : ‖c‖ < 1)
    (hb : RogersFine.DenominatorAdmissible b Q) :
    Tendsto (fun N : ℕ => leftSeries c b Q (endpointPath Q N))
      atTop (𝓝 (leftSeries c b Q 0)) := by
  have hinf : qPochhammerInfinity b Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch b Q hQ hb
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound b Q hQ hinf
  have hC0 : 0 ≤ C :=
    (norm_nonneg ((Upstream.finiteQPoch b Q 0)⁻¹)).trans (hC 0)
  let δ : ℝ := (1 - ‖c‖) / 2
  let r : ℝ := δ + ‖c‖
  have hδpos : 0 < δ := by
    dsimp [δ]
    linarith
  have hr0 : 0 ≤ r := by
    dsimp [r]
    positivity
  have hr1 : r < 1 := by
    dsimp [r, δ]
    linarith
  have hsmall : ∀ᶠ N : ℕ in atTop, ‖endpointPath Q N‖ < δ :=
    (tendsto_norm.comp (tendsto_endpointPath Q hQ)).eventually
      (eventually_lt_nhds (by simpa using hδpos))
  have hbound : Summable (fun n : ℕ => C * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖leftTerm c b Q (endpointPath Q N) n‖ ≤ C * r ^ n := by
    filter_upwards [hsmall] with N hN n
    have haff := norm_affinePochhammer_le
      (endpointPath Q N) c Q hQ n
    have hpow :
        (‖endpointPath Q N‖ + ‖c‖) ^ n ≤ r ^ n := by
      apply pow_le_pow_left₀
      · positivity
      · dsimp [r]
        linarith
    rw [leftTerm, norm_mul]
    calc
      _ ≤ r ^ n * C :=
        mul_le_mul (haff.trans hpow) (hC n)
          (norm_nonneg _) (pow_nonneg hr0 n)
      _ = C * r ^ n := by ring
  have ht := tendsto_tsum_of_dominated_convergence
    hbound (tendsto_leftTerm c b Q hQ) hdominated
  simpa [leftSeries] using ht

theorem tendsto_rightSeries
    (c b Q : ℂ) (hQ : ‖Q‖ < 1)
    (hb : RogersFine.DenominatorAdmissible b Q) :
    Tendsto (fun N : ℕ => rightSeries c b Q (endpointPath Q N))
      atTop (𝓝 (rightSeries c b Q 0)) := by
  have hinf : qPochhammerInfinity b Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch b Q hQ hb
  obtain ⟨Cb, hCb⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound b Q hQ hinf
  have hCb0 : 0 ≤ Cb :=
    (norm_nonneg ((Upstream.finiteQPoch b Q 0)⁻¹)).trans (hCb 0)
  have hQQ : RogersFine.DenominatorAdmissible (Q * Q) Q :=
    RogersFine.tq_denominatorAdmissible Q Q ⟨hQ, hQ⟩
  obtain ⟨D, hD0, hD⟩ :=
    RogersFine.exists_shiftedDenominator_inv_norm_bound
      (Q * Q) Q hQ hQQ
  let δ : ℝ := 1
  let r : ℝ := δ + ‖c‖
  let s : ℝ := ‖b‖ + ‖c * Q‖
  let K : ℝ := r * s
  let C : ℝ := Cb * D * (1 + ‖c‖)
  have hr0 : 0 ≤ r := by
    dsimp [r, δ]
    positivity
  have hs0 : 0 ≤ s := by
    dsimp [s]
    positivity
  have hK0 : 0 ≤ K := by
    dsimp [K]
    positivity
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  have hsmall : ∀ᶠ N : ℕ in atTop, ‖endpointPath Q N‖ < δ :=
    (tendsto_norm.comp (tendsto_endpointPath Q hQ)).eventually
      (eventually_lt_nhds (by simp [δ]))
  have hbase :=
    RogersFine.summable_pow_mul_backwardQuadratic K Q hK0 hQ
  have hbound : Summable (fun n : ℕ =>
      C * (K ^ n * ‖Q ^ (n * (n - 1))‖)) :=
    hbase.mul_left C
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖rightTerm c b Q (endpointPath Q N) n‖ ≤
          C * (K ^ n * ‖Q ^ (n * (n - 1))‖) := by
    filter_upwards [hsmall] with N hN n
    have haff := norm_affinePochhammer_le
      (endpointPath Q N) c Q hQ n
    have haff' :
        ‖Entry_1_6_1.affinePochhammer (endpointPath Q N) c Q n‖ ≤
          r ^ n := by
      exact haff.trans (pow_le_pow_left₀ (by positivity) (by
        dsimp [r]
        linarith) n)
    have hfixed :
        ‖Entry_1_6_1.affinePochhammer b (c * Q) Q n‖ ≤ s ^ n := by
      simpa [s] using norm_affinePochhammer_le b (c * Q) Q hQ n
    have hQpow : ‖Q‖ ^ (2 * n) ≤ 1 :=
      pow_le_one₀ (norm_nonneg Q) hQ.le
    have hfactor : ‖1 - c * Q ^ (2 * n)‖ ≤ 1 + ‖c‖ := by
      calc
        _ ≤ ‖(1 : ℂ)‖ + ‖c * Q ^ (2 * n)‖ := norm_sub_le _ _
        _ ≤ 1 + ‖c‖ := by
          rw [norm_one, norm_mul, norm_pow]
          gcongr
          simpa using mul_le_mul_of_nonneg_left hQpow (norm_nonneg c)
    have hpath : endpointPath Q N * Q = (Q * Q) * Q ^ N := by
      rw [endpointPath, pow_succ]
      ring
    have hpathDen :
        ‖(Upstream.finiteQPoch (endpointPath Q N * Q) Q n)⁻¹‖ ≤ D := by
      rw [hpath]
      exact hD N n
    rw [rightTerm]
    simp only [norm_mul]
    calc
      _ ≤ r ^ n * s ^ n * ‖Q ^ (n * (n - 1))‖ *
            (1 + ‖c‖) * Cb * D := by
        gcongr
        exact hCb n
      _ = C * (K ^ n * ‖Q ^ (n * (n - 1))‖) := by
        dsimp [C, K]
        rw [mul_pow]
        ring
  have ht := tendsto_tsum_of_dominated_convergence
    hbound (tendsto_rightTerm c b Q hQ) hdominated
  simpa [rightSeries] using ht

/-- The polynomial endpoint of Rogers--Fine under `a=c/tau`. -/
theorem endpointIdentity
    (c b Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hc : ‖c‖ < 1) (hb : RogersFine.DenominatorAdmissible b Q) :
    leftSeries c b Q 0 = rightSeries c b Q 0 := by
  have heq (N : ℕ) :
      (1 - endpointPath Q N) * leftSeries c b Q (endpointPath Q N) =
        rightSeries c b Q (endpointPath Q N) :=
    deformedIdentity c b Q (endpointPath Q N)
      ⟨hQ, endpointPath_norm_lt_one Q hQ N⟩ hb
      (endpointPath_ne_zero Q hQ0 N)
  have hleft : Tendsto
      (fun N : ℕ =>
        (1 - endpointPath Q N) * leftSeries c b Q (endpointPath Q N))
      atTop (𝓝 (leftSeries c b Q 0)) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have hscalar : Tendsto (fun N : ℕ => (1 : ℂ) - endpointPath Q N)
        atTop (𝓝 1) := by
      simpa using hone.sub (tendsto_endpointPath Q hQ)
    simpa using hscalar.mul (tendsto_leftSeries c b Q hQ hc hb)
  have hright := tendsto_rightSeries c b Q hQ hb
  have hright' : Tendsto
      (fun N : ℕ =>
        (1 - endpointPath Q N) * leftSeries c b Q (endpointPath Q N))
      atTop (𝓝 (rightSeries c b Q 0)) :=
    hright.congr' (Eventually.of_forall fun N => (heq N).symm)
  exact tendsto_nhds_unique hleft hright'

end RNotes.PartII.Chapter01.RogersFineReciprocalEndpoint


