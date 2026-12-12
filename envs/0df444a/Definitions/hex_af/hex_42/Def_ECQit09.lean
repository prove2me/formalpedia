-- Prove2me | Definitions.hex_af.hex_42.Def_ECQit09
-- name    : ECQit09
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:21:01.821985+00:00
-- url     : https://prove2.me/theorems/af42f974-88cd-5f40-acb3-f2e4b6c25b62
-- title:
--   Data processing for orders above one
-- statement:
--   For $\alpha>1$, applying the same quantum channel to both arguments cannot increase the sandwiched Rényi divergence. Compression to the support treats singular reference matrices. The right-hand limit at one uses only this range of orders.
-- source:
--   QuAIR Team, Lean-QIT, Apache 2.0. Selected proofs adapted to Lean 4.33.1. https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Renyi/FrankLieb/DPI.lean

import Definitions.hex_28.hex_2d.Def_ECQit08

/-
Copyright (c) 2026 QuAIR.
Released under the Apache 2.0 license.
Authors: QuAIR Team
Adapted from QuAIR/Lean-QIT c1d59b133b56e3d79efb11ee46a728d290f761f5
with compatibility changes from 8a931d4bda61ba503cfc0728704cfef5dedf2cff.
Selected results grouped for Lean 4.33.1. The original theorem names are retained.
-/

/- QIT.Information.Renyi.FrankLieb.DPI -/
section
open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

namespace State


/-- Quadratic-form expansion for a Kraus map.

This is the reusable support-domain calculation: testing `Φ(N)` on an output
vector is the sum of the input quadratic forms of `N` on the Kraus-pulled
vectors. -/
theorem matrixMap_ofKraus_quadraticForm_sum
    {b : Type v} {κ : Type w} [Fintype b] [DecidableEq b] [Fintype κ]
    (K : κ → Matrix b a ℂ) (N : CMatrix a) (y : b → ℂ) :
    dotProduct (star y) (Matrix.mulVec ((MatrixMap.ofKraus K) N) y) =
      ∑ k : κ, dotProduct (star (Matrix.mulVec (Matrix.conjTranspose (K k)) y))
        (Matrix.mulVec N (Matrix.mulVec (Matrix.conjTranspose (K k)) y)) := by
  simp [MatrixMap.ofKraus, Matrix.sum_mulVec, dotProduct_sum, Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Kraus maps preserve finite-dimensional support domination.

If `M` is supported by a PSD reference `N`, then applying the same completely
positive Kraus map to both matrices preserves that support relation.  This is
the matrix-level domain bridge needed for the source `ρ ≪ σ` branch of the
high-`α` sandwiched Renyi theorem. -/
theorem matrixMap_ofKraus_supports
    {b : Type v} {κ : Type w} [Fintype b] [DecidableEq b] [Fintype κ]
    (K : κ → Matrix b a ℂ)
    {M N : CMatrix a} (hN : N.PosSemidef)
    (hSupport : Matrix.Supports M N) :
    Matrix.Supports ((MatrixMap.ofKraus K) M) ((MatrixMap.ofKraus K) N) := by
  intro y hy
  have hqsum_zero :
      (∑ k : κ, dotProduct (star (Matrix.mulVec (Matrix.conjTranspose (K k)) y))
        (Matrix.mulVec N (Matrix.mulVec (Matrix.conjTranspose (K k)) y))) = 0 := by
    have hqform :
        dotProduct (star y) (Matrix.mulVec ((MatrixMap.ofKraus K) N) y) = 0 := by
      rw [hy]
      simp
    simpa [matrixMap_ofKraus_quadraticForm_sum K N y] using hqform
  have hq_nonneg :
      ∀ k ∈ (Finset.univ : Finset κ),
        0 ≤ dotProduct (star (Matrix.mulVec (Matrix.conjTranspose (K k)) y))
          (Matrix.mulVec N (Matrix.mulVec (Matrix.conjTranspose (K k)) y)) := by
    intro k _hk
    exact hN.dotProduct_mulVec_nonneg _
  have hq_zero :
      ∀ k : κ, dotProduct (star (Matrix.mulVec (Matrix.conjTranspose (K k)) y))
          (Matrix.mulVec N (Matrix.mulVec (Matrix.conjTranspose (K k)) y)) = 0 := by
    intro k
    exact (Finset.sum_eq_zero_iff_of_nonneg hq_nonneg).mp hqsum_zero
      k (Finset.mem_univ k)
  have hpull :
      ∀ k : κ, Matrix.mulVec M (Matrix.mulVec (Matrix.conjTranspose (K k)) y) = 0 := by
    intro k
    exact hSupport (Matrix.mulVec (Matrix.conjTranspose (K k)) y)
      ((hN.dotProduct_mulVec_zero_iff _).mp (hq_zero k))

  have hterm :
      ∀ k : κ, Matrix.mulVec (K k * M * Matrix.conjTranspose (K k)) y = 0 := by
    intro k
    calc
      Matrix.mulVec (K k * M * Matrix.conjTranspose (K k)) y =
          Matrix.mulVec (K k) (Matrix.mulVec M
            (Matrix.mulVec (Matrix.conjTranspose (K k)) y)) := by
            simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by simp [hpull k]
  calc
    Matrix.mulVec ((MatrixMap.ofKraus K) M) y =
        ∑ k : κ, Matrix.mulVec (K k * M * Matrix.conjTranspose (K k)) y := by
          simp [MatrixMap.ofKraus, Matrix.sum_mulVec]
    _ = 0 := by simp [hterm]

/-- Channels preserve finite-dimensional support domination of PSD references.

This is the Schrödinger-picture support-domain counterpart of source
monotonicity: if the input state/operator is supported on the input reference,
then the channel output is supported on the output reference. -/
theorem channel_map_supports
    {b : Type v} [Fintype b] [DecidableEq b]
    (Φ : Channel a b) {M N : CMatrix a} (hN : N.PosSemidef)
    (hSupport : Matrix.Supports M N) :
    Matrix.Supports (Φ.map M) (Φ.map N) := by
  obtain ⟨K, hK⟩ :=
    MatrixMap.exists_kraus_of_choi_psd Φ.map Φ.completelyPositive
  simpa [← hK] using matrixMap_ofKraus_supports K hN hSupport

/-- State/reference support domination is preserved by applying a channel.

This is the source-domain statement `ρ ≪ σ ⇒ Φ(ρ) ≪ Φ(σ)` for PSD matrix
references. -/
theorem channel_applyState_supports_of_supports
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (Φ : Channel a b)
    (hSupport : Matrix.Supports ρ.matrix σ) :
    Matrix.Supports (Φ.applyState ρ).matrix (Φ.map σ) := by
  exact channel_map_supports Φ hσ hSupport

/-- Real-valued finite branch of the sandwiched Renyi divergence against a
PSD reference in the strict low-`α` range.

For `1 / 2 < α < 1`, the source expression uses only the positive-power
functional `Q_α(ρ, σ)`.  The caller must supply positivity of this `Q` value
when using logarithmic order lemmas; this keeps the finite real-valued branch
separate from the extended-real singular case where `Q_α = 0`. -/
def sandwichedRenyiPSDReferenceLowAlpha
    (ρ : State a) (σ : CMatrix a) (hσ : σ.PosSemidef) (α : ℝ) : ℝ :=
  (1 / (α - 1)) * log2 (sandwichedRenyiQ ρ.matrix σ ρ.pos hσ α)

private theorem frankLieb_log2_mono_of_pos {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) :
    log2 x ≤ log2 y := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy)
    (le_of_lt (Real.log_pos one_lt_two))

/-- Extended-real strict low-`α` PSD-reference sandwiched Renyi branch.

For `1 / 2 < α < 1`, the source defines singular references through the
positive-power `Q_α` functional.  If `Q_α(ρ, σ) = 0`, the logarithmic branch is
`+∞` because the prefactor `1 / (α - 1)` is negative; otherwise this agrees
with the finite real branch `sandwichedRenyiPSDReferenceLowAlpha`. -/
def sandwichedRenyiPSDReferenceLowAlphaE
    (ρ : State a) (σ : CMatrix a) (hσ : σ.PosSemidef) (α : ℝ) : EReal :=
  if sandwichedRenyiQ ρ.matrix σ ρ.pos hσ α = 0 then
    ⊤
  else
    (sandwichedRenyiPSDReferenceLowAlpha ρ σ hσ α : EReal)

/-- Finite support-branch formula for the high-`α` PSD-reference sandwiched
Renyi divergence.

For `α > 1`, the source statement uses the usual support convention:
`D̃_α(ρ || σ) = +∞` unless the support of `ρ` is contained in the support of
`σ`.  This real-valued helper is the finite branch, written with the existing
matrix-reference inner operator and PSD trace-power API.  The extended-real
wrapper below supplies the support-domain split. -/
def sandwichedRenyiPSDReferenceHighAlphaFinite
    (ρ : State a) (σ : CMatrix a) (hσ : σ.PosSemidef) (α : ℝ) : ℝ :=
  (1 / (α - 1)) *
    log2 (psdTracePower (sandwichedRenyiReferenceInner ρ σ α)
      (sandwichedRenyiReferenceInner_posSemidef ρ hσ α) α)

/-- Scaling a positive-definite matrix reference shifts the high-`α`
finite PSD-reference branch by the logarithm of the scaling factor.

Unlike `sandwichedRenyiReference_real_smul_reference`, this finite-branch
version does not need the input state to be positive definite.  It is the
scaling step needed to pass the Beigi finite-branch theorem from normalized
state references to arbitrary positive-definite matrix references. -/
theorem sandwichedRenyiPSDReferenceHighAlphaFinite_real_smul_reference
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosDef)
    {lambda : ℝ} (hlambda : 0 < lambda)
    (α : ℝ) (hα : 1 < α) :
    sandwichedRenyiPSDReferenceHighAlphaFinite ρ
        (lambda • σ : CMatrix a)
        (Matrix.PosDef.smul hσ hlambda).posSemidef α =
      sandwichedRenyiPSDReferenceHighAlphaFinite ρ σ hσ.posSemidef α -
        log2 lambda := by
  let s : ℝ := (1 - α) / (2 * α)
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have hα_ne_one : α ≠ 1 := ne_of_gt hα
  have hlambda_nonneg : 0 ≤ lambda := le_of_lt hlambda
  have htrace_scale :
      psdTracePower
          (sandwichedRenyiReferenceInner ρ (lambda • σ : CMatrix a) α)
          (sandwichedRenyiReferenceInner_posSemidef ρ
            (Matrix.PosDef.smul hσ hlambda).posSemidef α)
          α =
        ((lambda ^ s * lambda ^ s) ^ α) *
          psdTracePower
            (sandwichedRenyiReferenceInner ρ σ α)
            (sandwichedRenyiReferenceInner_posSemidef ρ hσ.posSemidef α)
            α := by
    simpa [s] using
      sandwichedRenyiReferenceInner_psdTracePower_real_smul_reference
        ρ hσ.posSemidef hlambda_nonneg α
  have hfactor :
      (lambda ^ s * lambda ^ s) ^ α = lambda ^ (1 - α) := by
    have hmul : lambda ^ s * lambda ^ s = lambda ^ (s + s) := by
      rw [Real.rpow_add hlambda]
    calc
      (lambda ^ s * lambda ^ s) ^ α = (lambda ^ (s + s)) ^ α := by
        rw [hmul]
      _ = lambda ^ ((s + s) * α) := by
        rw [← Real.rpow_mul hlambda_nonneg]
      _ = lambda ^ (1 - α) := by
        congr 1
        dsimp [s]
        field_simp [ne_of_gt hα_pos]
        ring_nf
  have hfactor_pos : 0 < lambda ^ (1 - α) :=
    Real.rpow_pos_of_pos hlambda _
  have hTpos :
      0 <
        psdTracePower
          (sandwichedRenyiReferenceInner ρ σ α)
          (sandwichedRenyiReferenceInner_posSemidef ρ hσ.posSemidef α)
          α :=
    sandwichedRenyiReferenceInner_psdTracePower_pos_of_reference_posDef
      ρ hσ α
  have hlog_factor : log2 (lambda ^ (1 - α)) = (1 - α) * log2 lambda := by
    unfold log2
    rw [Real.log_rpow hlambda]
    ring
  have hcoef :
      (1 / (α - 1)) * ((1 - α) * log2 lambda) = -log2 lambda := by
    field_simp [hα_ne_one]
    ring
  simp only [sandwichedRenyiPSDReferenceHighAlphaFinite]
  rw [htrace_scale, hfactor]
  rw [log2_mul (ne_of_gt hfactor_pos) (ne_of_gt hTpos), hlog_factor]
  rw [mul_add, hcoef]
  ring

/-- High-`α` finite PSD-reference branch DPI for a positive-definite normalized
reference.

This is the Beigi weighted-Schatten contraction in finite-branch form.  It
does not require the input state, or its channel output, to be full-rank; only
the reference and the channel output reference are required to be
positive-definite. -/
theorem sandwichedRenyiPSDReferenceHighAlphaFinite_dataProcessing_channel_stateReference_posDef
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ σ : State a) (Φ : Channel a b)
    (hσ : σ.matrix.PosDef)
    (hσΦ : (Φ.applyState σ).matrix.PosDef)
    (α : ℝ) (hα : 1 < α) :
    sandwichedRenyiPSDReferenceHighAlphaFinite
        (Φ.applyState ρ) (Φ.applyState σ).matrix (Φ.applyState σ).pos α ≤
      sandwichedRenyiPSDReferenceHighAlphaFinite ρ σ.matrix σ.pos α := by
  have hpower :=
    sandwichedRenyiInner_tracePower_le_of_one_lt_channel
      ρ σ Φ hσ hσΦ α hα
  have hout_pos :
      0 <
        psdTracePower
          (sandwichedRenyiReferenceInner
            (Φ.applyState ρ) (Φ.applyState σ).matrix α)
          (sandwichedRenyiReferenceInner_posSemidef
            (Φ.applyState ρ) (Φ.applyState σ).pos α)
          α := by
    simpa [sandwichedRenyiInner, sandwichedRenyiReferenceInner] using
      sandwichedRenyiReferenceInner_psdTracePower_pos_of_reference_posDef
        (Φ.applyState ρ) (σ := (Φ.applyState σ).matrix) hσΦ α
  have hlog :
      log2
          (psdTracePower
            (sandwichedRenyiReferenceInner
              (Φ.applyState ρ) (Φ.applyState σ).matrix α)
            (sandwichedRenyiReferenceInner_posSemidef
              (Φ.applyState ρ) (Φ.applyState σ).pos α)
            α) ≤
        log2
          (psdTracePower (sandwichedRenyiReferenceInner ρ σ.matrix α)
            (sandwichedRenyiReferenceInner_posSemidef ρ σ.pos α) α) := by
    exact frankLieb_log2_mono_of_pos hout_pos (by
      simpa [sandwichedRenyiInner, sandwichedRenyiReferenceInner] using hpower)
  have hcoef_nonneg : 0 ≤ 1 / (α - 1) := by
    exact le_of_lt (one_div_pos.2 (sub_pos.mpr hα))
  simpa [sandwichedRenyiPSDReferenceHighAlphaFinite] using
    mul_le_mul_of_nonneg_left hlog hcoef_nonneg

/-- High-`α` finite PSD-reference branch DPI for a positive-definite,
possibly non-normalized reference operator.

This extends the normalized-state-reference Beigi finite branch by normalizing
the reference, applying the state-reference theorem, and cancelling the same
`-log₂ λ` scaling shift on input and output.  The singular supported PSD
finite branch remains a separate support-compression/continuity step. -/
theorem sandwichedRenyiPSDReferenceHighAlphaFinite_dataProcessing_channel_posDef_reference
    {b : Type v} [Fintype b] [DecidableEq b] [Nonempty a]
    (ρ : State a) {σ : CMatrix a} (Φ : Channel a b)
    (hσ : σ.PosDef)
    (hσΦ : (Φ.map σ).PosDef)
    (α : ℝ) (hα : 1 < α) :
    sandwichedRenyiPSDReferenceHighAlphaFinite
        (Φ.applyState ρ) (Φ.map σ) hσΦ.posSemidef α ≤
      sandwichedRenyiPSDReferenceHighAlphaFinite ρ σ hσ.posSemidef α := by
  classical
  let lambda : ℝ := (σ.trace.re)⁻¹
  have htr_pos : 0 < σ.trace.re :=
    (Complex.pos_iff.mp (Matrix.PosDef.trace_pos hσ)).1
  have hlambda_pos : 0 < lambda := by
    exact inv_pos.mpr htr_pos
  let σ₀ : State a := stateOfPosDefReference σ hσ
  have hσ₀ : σ₀.matrix.PosDef := by
    simpa [σ₀] using stateOfPosDefReference_posDef σ hσ
  have hmap :
      (Φ.applyState σ₀).matrix = lambda • Φ.map σ := by
    change Φ.map (lambda • σ : CMatrix a) = lambda • Φ.map σ
    change Φ.map (((lambda : ℝ) : ℂ) • σ) =
      (((lambda : ℝ) : ℂ) • Φ.map σ)
    simp [lambda]
  have hσ₀Φ : (Φ.applyState σ₀).matrix.PosDef := by
    rw [hmap]
    exact Matrix.PosDef.smul hσΦ hlambda_pos
  have hDPI :=
    sandwichedRenyiPSDReferenceHighAlphaFinite_dataProcessing_channel_stateReference_posDef
      ρ σ₀ Φ hσ₀ hσ₀Φ α hα
  have hin :
      sandwichedRenyiPSDReferenceHighAlphaFinite ρ σ₀.matrix σ₀.pos α =
        sandwichedRenyiPSDReferenceHighAlphaFinite ρ σ hσ.posSemidef α -
          log2 lambda := by
    simpa [σ₀, lambda, stateOfPosDefReference] using
      sandwichedRenyiPSDReferenceHighAlphaFinite_real_smul_reference
        ρ hσ hlambda_pos α hα
  have hout :
      sandwichedRenyiPSDReferenceHighAlphaFinite
          (Φ.applyState ρ) (Φ.applyState σ₀).matrix
          (Φ.applyState σ₀).pos α =
        sandwichedRenyiPSDReferenceHighAlphaFinite
            (Φ.applyState ρ) (Φ.map σ) hσΦ.posSemidef α -
          log2 lambda := by
    simpa [hmap, lambda] using
      sandwichedRenyiPSDReferenceHighAlphaFinite_real_smul_reference
        (Φ.applyState ρ) hσΦ hlambda_pos α hα
  have hshift :
      sandwichedRenyiPSDReferenceHighAlphaFinite
          (Φ.applyState ρ) (Φ.map σ) hσΦ.posSemidef α - log2 lambda ≤
        sandwichedRenyiPSDReferenceHighAlphaFinite ρ σ hσ.posSemidef α -
          log2 lambda := by
    simpa [hin, hout] using hDPI
  linarith

/-- Extended-real high-`α` PSD-reference sandwiched Renyi branch.

This matches the source-domain convention for singular references: if
`ρ` is not supported by `σ`, the value is `+∞`; otherwise the finite branch is
the same power-trace expression used by the positive-definite API. -/
noncomputable def sandwichedRenyiPSDReferenceHighAlphaE
    (ρ : State a) (σ : CMatrix a) (hσ : σ.PosSemidef) (α : ℝ) : EReal :=
  by
    classical
    exact
      if Matrix.Supports ρ.matrix σ then
        (sandwichedRenyiPSDReferenceHighAlphaFinite ρ σ hσ α : EReal)
      else
        ⊤

@[simp]
theorem sandwichedRenyiPSDReferenceHighAlphaE_eq_coe_of_supports
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (α : ℝ)
    (hSupport : Matrix.Supports ρ.matrix σ) :
    sandwichedRenyiPSDReferenceHighAlphaE ρ σ hσ α =
      (sandwichedRenyiPSDReferenceHighAlphaFinite ρ σ hσ α : EReal) := by
  simp [sandwichedRenyiPSDReferenceHighAlphaE, hSupport]

/-- If the input high-`α` support condition fails, the extended-real
PSD-reference DPI is immediate because the input value is `+∞`.

The supported finite branch is the remaining high-`α` PSD task; this theorem
separates the source-domain split from that finite-branch inequality. -/
theorem sandwichedRenyiPSDReferenceHighAlphaE_dataProcessing_channel_of_not_supports
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (Φ : Channel a b)
    (α : ℝ) (hSupport : ¬ Matrix.Supports ρ.matrix σ) :
    sandwichedRenyiPSDReferenceHighAlphaE
        (Φ.applyState ρ) (Φ.map σ) (Φ.mapsPositive σ hσ) α ≤
      sandwichedRenyiPSDReferenceHighAlphaE ρ σ hσ α := by
  simp [sandwichedRenyiPSDReferenceHighAlphaE, hSupport]

/-- Channel preservation of the finite high-`α` support domain, expressed in
the source-facing PSD-reference branch.

Once the input finite branch is available (`ρ ≪ σ`), the output finite branch
is also in-domain (`Φρ ≪ Φσ`).  The numerical finite-branch inequality remains
the nontrivial high-`α` PSD step. -/
theorem sandwichedRenyiPSDReferenceHighAlphaE_output_supports_of_input_supports
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (Φ : Channel a b)
    (hSupport : Matrix.Supports ρ.matrix σ) :
    Matrix.Supports (Φ.applyState ρ).matrix (Φ.map σ) :=
  channel_applyState_supports_of_supports ρ hσ Φ hSupport

/-- Handoff from the supported high-`α` finite branch to the source-facing
EReal PSD-reference branch.

After support preservation, proving the numeric finite-branch inequality is
enough to obtain the EReal DPI.  This isolates the remaining high-`α` singular
PSD work from the already solved support-domain bookkeeping. -/
theorem sandwichedRenyiPSDReferenceHighAlphaE_dataProcessing_channel_of_supported_finite_le
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (Φ : Channel a b)
    (α : ℝ) (hSupport : Matrix.Supports ρ.matrix σ)
    (hfinite :
      sandwichedRenyiPSDReferenceHighAlphaFinite
          (Φ.applyState ρ) (Φ.map σ) (Φ.mapsPositive σ hσ) α ≤
        sandwichedRenyiPSDReferenceHighAlphaFinite ρ σ hσ α) :
    sandwichedRenyiPSDReferenceHighAlphaE
        (Φ.applyState ρ) (Φ.map σ) (Φ.mapsPositive σ hσ) α ≤
      sandwichedRenyiPSDReferenceHighAlphaE ρ σ hσ α := by
  have hSupportOut :
      Matrix.Supports (Φ.applyState ρ).matrix (Φ.map σ) :=
    sandwichedRenyiPSDReferenceHighAlphaE_output_supports_of_input_supports
      ρ hσ Φ hSupport
  rw [sandwichedRenyiPSDReferenceHighAlphaE_eq_coe_of_supports
      (Φ.applyState ρ) (Φ.mapsPositive σ hσ) α hSupportOut,
    sandwichedRenyiPSDReferenceHighAlphaE_eq_coe_of_supports
      ρ hσ α hSupport]
  exact_mod_cast hfinite

/-- Reduction of high-`α` PSD-reference DPI to the supported finite branch.

The source convention splits high-`α` singular references by support.  The
unsupported input branch is automatic (`+∞` on the right), and the supported
branch is reduced to the numeric finite-branch inequality after channel
support preservation. -/
theorem sandwichedRenyiPSDReferenceHighAlphaE_dataProcessing_channel_of_finite_branch
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (Φ : Channel a b)
    (α : ℝ)
    (hfinite :
      Matrix.Supports ρ.matrix σ →
        sandwichedRenyiPSDReferenceHighAlphaFinite
            (Φ.applyState ρ) (Φ.map σ) (Φ.mapsPositive σ hσ) α ≤
          sandwichedRenyiPSDReferenceHighAlphaFinite ρ σ hσ α) :
    sandwichedRenyiPSDReferenceHighAlphaE
        (Φ.applyState ρ) (Φ.map σ) (Φ.mapsPositive σ hσ) α ≤
      sandwichedRenyiPSDReferenceHighAlphaE ρ σ hσ α := by
  by_cases hSupport : Matrix.Supports ρ.matrix σ
  · exact
      sandwichedRenyiPSDReferenceHighAlphaE_dataProcessing_channel_of_supported_finite_le
        ρ hσ Φ α hSupport (hfinite hSupport)
  · exact
      sandwichedRenyiPSDReferenceHighAlphaE_dataProcessing_channel_of_not_supports
        ρ hσ Φ α hSupport

/-- A state supported by a PSD reference compresses to a state on the
reference's positive spectral support.  This is the state-side object needed
for the Gour support-compression route when the output reference is singular:
the compressed reference is positive definite by
`Matrix.psdSupportCompress_self_posDef`, and the compressed output state keeps
trace one by support. -/
noncomputable def psdSupportCompressedState
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    (hSupport : Matrix.Supports ρ.matrix σ) :
    State (psdSupportIndex σ hσ) :=
  _root_.QIT.psdSupportCompressedState ρ hσ hSupport

@[simp]
theorem psdSupportCompressedState_matrix
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    (hSupport : Matrix.Supports ρ.matrix σ) :
    (psdSupportCompressedState ρ hσ hSupport).matrix =
      psdSupportCompress σ hσ ρ.matrix := rfl

theorem psdSupportCompressedState_reference_posDef
    {σ : CMatrix a} (hσ : σ.PosSemidef) :
    (psdSupportCompress σ hσ σ).PosDef :=
  _root_.QIT.psdSupportCompressedState_reference_posDef hσ

theorem psdSupportCompressedState_support_nonempty
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    (hSupport : Matrix.Supports ρ.matrix σ) :
    Nonempty (psdSupportIndex σ hσ) :=
  _root_.QIT.psdSupportCompressedState_support_nonempty ρ hσ hSupport

/-- Embedding map from the positive spectral support of a PSD reference back
to the ambient system. -/
noncomputable def psdSupportEmbeddingMap
    (σ : CMatrix a) (hσ : σ.PosSemidef) :
    MatrixMap (psdSupportIndex σ hσ) a :=
  MatrixMap.ofKraus (fun (_ : Unit) => psdSupportIsometry σ hσ)

@[simp]
theorem psdSupportEmbeddingMap_apply
    (σ : CMatrix a) (hσ : σ.PosSemidef)
    (X : CMatrix (psdSupportIndex σ hσ)) :
    psdSupportEmbeddingMap σ hσ X =
      psdSupportIsometry σ hσ * X *
        Matrix.conjTranspose (psdSupportIsometry σ hσ) := by
  simp [psdSupportEmbeddingMap, MatrixMap.ofKraus]

/-- Compression map from the ambient system to the positive spectral support of
a PSD reference. -/
noncomputable def psdSupportCompressionMap
    (σ : CMatrix a) (hσ : σ.PosSemidef) :
    MatrixMap a (psdSupportIndex σ hσ) :=
  MatrixMap.ofKraus
    (fun (_ : Unit) => Matrix.conjTranspose (psdSupportIsometry σ hσ))

@[simp]
theorem psdSupportCompressionMap_apply
    (σ : CMatrix a) (hσ : σ.PosSemidef) (X : CMatrix a) :
    psdSupportCompressionMap σ hσ X =
      psdSupportCompress σ hσ X := by
  simp [psdSupportCompressionMap, psdSupportCompress, MatrixMap.ofKraus]

/-- Restrict a channel to the positive support of an input PSD reference and
the positive support of its output reference.  This is the Gour support-domain
channel used to reduce the singular high-`α` finite branch to the existing
positive-definite theorem. -/
noncomputable def psdSupportRestrictedChannel
    {b : Type v} [Fintype b] [DecidableEq b]
    (Φ : Channel a b) (σ : CMatrix a) (hσ : σ.PosSemidef) :
    Channel (psdSupportIndex σ hσ)
      (psdSupportIndex (Φ.map σ) (Φ.mapsPositive σ hσ)) where
  map :=
    (psdSupportCompressionMap (Φ.map σ) (Φ.mapsPositive σ hσ)).comp
      (Φ.map.comp (psdSupportEmbeddingMap σ hσ))
  completelyPositive := by
    refine MatrixMap.isCompletelyPositive_comp
      (psdSupportCompressionMap (Φ.map σ) (Φ.mapsPositive σ hσ))
      (Φ.map.comp (psdSupportEmbeddingMap σ hσ)) ?_ ?_
    · exact MatrixMap.ofKraus_completelyPositive _
    · exact MatrixMap.isCompletelyPositive_comp Φ.map
        (psdSupportEmbeddingMap σ hσ)
        Φ.completelyPositive (MatrixMap.ofKraus_completelyPositive _)
  tracePreserving := by
    intro X
    let τ : CMatrix b := Φ.map σ
    let hτ : τ.PosSemidef := Φ.mapsPositive σ hσ
    have hEmbedSupport :
        Matrix.Supports ((psdSupportEmbeddingMap σ hσ) X) σ := by
      simpa [psdSupportEmbeddingMap_apply] using
        _root_.QIT.psdSupportIsometry_conj_supports σ hσ X
    have hOutSupport :
        Matrix.Supports (Φ.map ((psdSupportEmbeddingMap σ hσ) X)) τ := by
      simpa [τ] using channel_map_supports Φ hσ hEmbedSupport
    calc
      ((psdSupportCompressionMap τ hτ).comp
          (Φ.map.comp (psdSupportEmbeddingMap σ hσ)) X).trace =
          (psdSupportCompress τ hτ
            (Φ.map ((psdSupportEmbeddingMap σ hσ) X))).trace := by
            simp [τ, psdSupportCompressionMap_apply]
      _ = (Φ.map ((psdSupportEmbeddingMap σ hσ) X)).trace := by
            exact psdSupportCompress_trace_of_supports_right hτ hOutSupport
      _ = ((psdSupportEmbeddingMap σ hσ) X).trace := Φ.tracePreserving _
      _ = X.trace := by
            simp [psdSupportEmbeddingMap_apply, psdSupportIsometry_conj_trace]
  mapsPositive := by
    intro X hX
    exact
      MatrixMap.isCompletelyPositive_mapsPositive
        ((psdSupportCompressionMap (Φ.map σ) (Φ.mapsPositive σ hσ)).comp
          (Φ.map.comp (psdSupportEmbeddingMap σ hσ)))
        (MatrixMap.isCompletelyPositive_comp
          (psdSupportCompressionMap (Φ.map σ) (Φ.mapsPositive σ hσ))
          (Φ.map.comp (psdSupportEmbeddingMap σ hσ))
          (MatrixMap.ofKraus_completelyPositive _)
          (MatrixMap.isCompletelyPositive_comp Φ.map
            (psdSupportEmbeddingMap σ hσ)
            Φ.completelyPositive (MatrixMap.ofKraus_completelyPositive _)))
        X hX

@[simp]
theorem psdSupportRestrictedChannel_map_reference
    {b : Type v} [Fintype b] [DecidableEq b]
    (Φ : Channel a b) (σ : CMatrix a) (hσ : σ.PosSemidef) :
    (psdSupportRestrictedChannel Φ σ hσ).map
        (psdSupportCompress σ hσ σ) =
      psdSupportCompress (Φ.map σ) (Φ.mapsPositive σ hσ) (Φ.map σ) := by
  have hrec :
      psdSupportIsometry σ hσ * psdSupportCompress σ hσ σ *
          Matrix.conjTranspose (psdSupportIsometry σ hσ) = σ := by
    simpa using psdSupportCompress_reconstruct_self σ hσ
  simp [psdSupportRestrictedChannel, psdSupportEmbeddingMap_apply,
    psdSupportCompressionMap_apply, hrec]

@[simp]
theorem psdSupportRestrictedChannel_applyState_compressed
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    (Φ : Channel a b) (hSupport : Matrix.Supports ρ.matrix σ) :
    (psdSupportRestrictedChannel Φ σ hσ).applyState
        (psdSupportCompressedState ρ hσ hSupport) =
      psdSupportCompressedState (Φ.applyState ρ) (Φ.mapsPositive σ hσ)
        (channel_applyState_supports_of_supports ρ hσ Φ hSupport) := by
  apply State.ext
  have hrec :
      psdSupportIsometry σ hσ *
          psdSupportCompress σ hσ ρ.matrix *
          Matrix.conjTranspose (psdSupportIsometry σ hσ) =
        ρ.matrix := by
    simpa using
      psdSupportCompress_reconstruct_of_supports
        (M := ρ.matrix) (N := σ) ρ.pos hσ hSupport
  simp [Channel.applyState, psdSupportRestrictedChannel,
    psdSupportEmbeddingMap_apply, psdSupportCompressionMap_apply, hrec]

/-- High-`α` finite-branch DPI after compressing both the input and output
references to their positive spectral supports.

This is the closed Beigi/Gour support-domain core: the restricted channel is
CPTP between support systems, both compressed references are positive
definite, and the existing positive-definite finite-branch theorem applies
without any regularization or support-domain placeholder. -/
theorem sandwichedRenyiPSDReferenceHighAlphaFinite_dataProcessing_channel_supportCompressed
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (Φ : Channel a b)
    (hSupport : Matrix.Supports ρ.matrix σ)
    (α : ℝ) (hα : 1 < α) :
    sandwichedRenyiPSDReferenceHighAlphaFinite
        (psdSupportCompressedState (Φ.applyState ρ) (Φ.mapsPositive σ hσ)
          (channel_applyState_supports_of_supports ρ hσ Φ hSupport))
        (psdSupportCompress (Φ.map σ) (Φ.mapsPositive σ hσ) (Φ.map σ))
        (psdSupportCompressedState_reference_posDef
          (Φ.mapsPositive σ hσ)).posSemidef α ≤
      sandwichedRenyiPSDReferenceHighAlphaFinite
        (psdSupportCompressedState ρ hσ hSupport)
        (psdSupportCompress σ hσ σ)
        (psdSupportCompressedState_reference_posDef hσ).posSemidef α := by
  classical
  let : Nonempty (psdSupportIndex σ hσ) :=
    psdSupportCompressedState_support_nonempty ρ hσ hSupport
  let ρc : State (psdSupportIndex σ hσ) :=
    psdSupportCompressedState ρ hσ hSupport
  let σc : CMatrix (psdSupportIndex σ hσ) :=
    psdSupportCompress σ hσ σ
  let Ψ := psdSupportRestrictedChannel Φ σ hσ
  have hσc : σc.PosDef := by
    simpa [σc] using psdSupportCompressedState_reference_posDef hσ
  have hσcΨ : (Ψ.map σc).PosDef := by
    simpa [Ψ, σc] using
      psdSupportCompressedState_reference_posDef (Φ.mapsPositive σ hσ)
  have hDPI :=
    sandwichedRenyiPSDReferenceHighAlphaFinite_dataProcessing_channel_posDef_reference
      ρc Ψ hσc hσcΨ α hα
  simpa [ρc, σc, Ψ] using hDPI

/-- Compressing a supported state/reference pair to the positive spectral
support of the reference does not change the high-`α` finite branch.

This is the Gour support-domain reconstruction step: negative reference
powers are computed on the strictly positive support of `σ`, while the final
positive trace power is invariant under embedding by the support isometry. -/
theorem sandwichedRenyiPSDReferenceHighAlphaFinite_supportCompress_eq
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    (hSupport : Matrix.Supports ρ.matrix σ)
    (α : ℝ) (hα : 1 < α) :
    sandwichedRenyiPSDReferenceHighAlphaFinite ρ σ hσ α =
      sandwichedRenyiPSDReferenceHighAlphaFinite
        (psdSupportCompressedState ρ hσ hSupport)
        (psdSupportCompress σ hσ σ)
        (psdSupportCompressedState_reference_posDef hσ).posSemidef α := by
  classical
  let : Nonempty (psdSupportIndex σ hσ) :=
    psdSupportCompressedState_support_nonempty ρ hσ hSupport
  let V : Matrix a (psdSupportIndex σ hσ) ℂ := psdSupportIsometry σ hσ
  let ρc : State (psdSupportIndex σ hσ) :=
    psdSupportCompressedState ρ hσ hSupport
  let σc : CMatrix (psdSupportIndex σ hσ) :=
    psdSupportCompress σ hσ σ
  let s : ℝ := (1 - α) / (2 * α)
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have hs_ne : s ≠ 0 := by
    dsimp [s]
    field_simp [ne_of_gt hα_pos]
    linarith
  have hV : Matrix.conjTranspose V * V =
      (1 : CMatrix (psdSupportIndex σ hσ)) := by
    simpa [V] using psdSupportIsometry_isometry σ hσ
  have hρ_embed :
      V * ρc.matrix * Matrix.conjTranspose V = ρ.matrix := by
    simpa [V, ρc, psdSupportCompressedState_matrix] using
      psdSupportCompress_reconstruct_of_supports
        (M := ρ.matrix) (N := σ) ρ.pos hσ hSupport
  have hpow_embed :
      V * CFC.rpow σc s * Matrix.conjTranspose V = CFC.rpow σ s := by
    simpa [V, σc, s] using
      _root_.QIT.cMatrix_rpow_psdSupportCompress_reconstruct_self
        σ hσ hs_ne
  have hinner_embed :
      V * sandwichedRenyiReferenceInner ρc σc α *
          Matrix.conjTranspose V =
        sandwichedRenyiReferenceInner ρ σ α := by
    unfold sandwichedRenyiReferenceInner
    dsimp [ρc, σc, s]
    let P : CMatrix (psdSupportIndex σ hσ) := CFC.rpow σc s
    let R : CMatrix (psdSupportIndex σ hσ) := ρc.matrix
    have halg :
        V * (P * R * P) * Matrix.conjTranspose V =
          (V * P * Matrix.conjTranspose V) *
            (V * R * Matrix.conjTranspose V) *
            (V * P * Matrix.conjTranspose V) := by
      symm
      calc
        (V * P * Matrix.conjTranspose V) *
            (V * R * Matrix.conjTranspose V) *
            (V * P * Matrix.conjTranspose V) =
          V * P * (Matrix.conjTranspose V * V) * R *
            (Matrix.conjTranspose V * V) * P *
            Matrix.conjTranspose V := by
              simp [Matrix.mul_assoc]
        _ = V * P * R * P * Matrix.conjTranspose V := by
              rw [hV]
              simp [Matrix.mul_assoc]
        _ = V * (P * R * P) * Matrix.conjTranspose V := by
              simp [Matrix.mul_assoc]
    calc
      V * (CFC.rpow σc s * ρc.matrix * CFC.rpow σc s) *
          Matrix.conjTranspose V =
        (V * CFC.rpow σc s * Matrix.conjTranspose V) *
          (V * ρc.matrix * Matrix.conjTranspose V) *
          (V * CFC.rpow σc s * Matrix.conjTranspose V) := by
            simpa [P, R] using halg
      _ = CFC.rpow σ s * ρ.matrix * CFC.rpow σ s := by
            rw [hpow_embed, hρ_embed]
  let A : CMatrix (psdSupportIndex σ hσ) :=
    sandwichedRenyiReferenceInner ρc σc α
  have hA : A.PosSemidef := by
    simpa [A, ρc, σc] using
      sandwichedRenyiReferenceInner_posSemidef
        ρc (psdSupportCompressedState_reference_posDef hσ).posSemidef α
  have hpower :
      psdTracePower (sandwichedRenyiReferenceInner ρ σ α)
          (sandwichedRenyiReferenceInner_posSemidef ρ hσ α) α =
        psdTracePower A hA α := by
    have hiso :=
      _root_.QIT.psdTracePower_isometry_conj
        (V := V) hA hV (p := α) hα_pos
    have hVA :
        V * A * Matrix.conjTranspose V =
          sandwichedRenyiReferenceInner ρ σ α := by
      simpa [A] using hinner_embed
    simpa [A, hVA] using hiso
  simpa [sandwichedRenyiPSDReferenceHighAlphaFinite, A, ρc, σc] using
    congrArg (fun t : ℝ => (1 / (α - 1)) * log2 t) hpower

/-- Supported high-`α` finite-branch DPI for PSD references.

This is the singular-output completion of the Beigi/Gour high-`α` branch:
both sides are compressed to their positive support, the restricted channel
gives the positive-definite finite-branch DPI, and support-compression
invariance transports the result back to the source-facing finite branch. -/
theorem sandwichedRenyiPSDReferenceHighAlphaFinite_dataProcessing_channel_supported
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (Φ : Channel a b)
    (α : ℝ) (hα : 1 < α)
    (hSupport : Matrix.Supports ρ.matrix σ) :
    sandwichedRenyiPSDReferenceHighAlphaFinite
        (Φ.applyState ρ) (Φ.map σ) (Φ.mapsPositive σ hσ) α ≤
      sandwichedRenyiPSDReferenceHighAlphaFinite ρ σ hσ α := by
  classical
  have hSupportOut :
      Matrix.Supports (Φ.applyState ρ).matrix (Φ.map σ) :=
    channel_applyState_supports_of_supports ρ hσ Φ hSupport
  have hout :=
    sandwichedRenyiPSDReferenceHighAlphaFinite_supportCompress_eq
      (Φ.applyState ρ) (Φ.mapsPositive σ hσ) hSupportOut α hα
  have hin :=
    sandwichedRenyiPSDReferenceHighAlphaFinite_supportCompress_eq
      ρ hσ hSupport α hα
  have hcomp :=
    sandwichedRenyiPSDReferenceHighAlphaFinite_dataProcessing_channel_supportCompressed
      ρ hσ Φ hSupport α hα
  rw [hout, hin]
  exact hcomp

/-- High-`α` EReal PSD-reference DPI for arbitrary PSD references.

The unsupported branch is handled by the source convention `+∞`; the
supported finite branch is the support-compression theorem above. -/
theorem sandwichedRenyiPSDReferenceHighAlphaE_dataProcessing_channel
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (Φ : Channel a b)
    (α : ℝ) (hα : 1 < α) :
    sandwichedRenyiPSDReferenceHighAlphaE
        (Φ.applyState ρ) (Φ.map σ) (Φ.mapsPositive σ hσ) α ≤
      sandwichedRenyiPSDReferenceHighAlphaE ρ σ hσ α := by
  refine
    sandwichedRenyiPSDReferenceHighAlphaE_dataProcessing_channel_of_finite_branch
      ρ hσ Φ α ?_
  intro hSupport
  exact
    sandwichedRenyiPSDReferenceHighAlphaFinite_dataProcessing_channel_supported
      ρ hσ Φ α hα hSupport

/-- Source-facing extended-real PSD-reference sandwiched Rényi divergence.

For `α < 1` this uses the positive-power `Q_α` branch.  At `α = 1` it uses
the ordinary trace-log/Umegaki relative entropy with the PSD-reference support
convention.  For `1 < α` it uses the support-aware high-`α` branch. -/
noncomputable def sandwichedRenyiPSDReferenceE
    (ρ : State a) (σ : CMatrix a) (hσ : σ.PosSemidef) (α : ℝ) : EReal :=
  if α < 1 then
    sandwichedRenyiPSDReferenceLowAlphaE ρ σ hσ α
  else if α = 1 then
    relativeEntropyPSDReferenceTraceLogE ρ σ hσ
  else
    sandwichedRenyiPSDReferenceHighAlphaE ρ σ hσ α

@[simp]
theorem sandwichedRenyiPSDReferenceE_eq_highAlphaE_of_one_lt
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) {α : ℝ}
    (hα : 1 < α) :
    sandwichedRenyiPSDReferenceE ρ σ hσ α =
      sandwichedRenyiPSDReferenceHighAlphaE ρ σ hσ α := by
  have hnot_lt : ¬ α < 1 := not_lt.mpr hα.le
  have hne : α ≠ 1 := ne_of_gt hα
  simp [sandwichedRenyiPSDReferenceE, hnot_lt, hne]

/-- For the right-hand limit at order one, only the high-order inequality is needed. -/
theorem sandwichedRenyiPSDReferenceE_dataProcessing_channel_of_one_lt
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (Φ : Channel a b)
    (α : ℝ) (hα : 1 < α) :
    sandwichedRenyiPSDReferenceE
        (Φ.applyState ρ) (Φ.map σ) (Φ.mapsPositive σ hσ) α ≤
      sandwichedRenyiPSDReferenceE ρ σ hσ α := by
  rw [sandwichedRenyiPSDReferenceE_eq_highAlphaE_of_one_lt _ _ hα,
    sandwichedRenyiPSDReferenceE_eq_highAlphaE_of_one_lt _ _ hα]
  exact sandwichedRenyiPSDReferenceHighAlphaE_dataProcessing_channel ρ hσ Φ α hα

end State

end

end QIT
end


