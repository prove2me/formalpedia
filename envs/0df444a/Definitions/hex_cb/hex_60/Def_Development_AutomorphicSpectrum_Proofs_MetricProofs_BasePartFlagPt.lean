-- Prove2me | Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:51:26.440206+00:00
-- url     : https://prove2.me/theorems/cb60c60c-563b-5bd5-acb7-ae8ef77eaa20
-- title:
--   Base Part Flag Pt
-- statement:
--   Definitions and structural lemmas for Base Part Flag Pt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BasePartFlagPt.lean

import Mathlib
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
def bvec {M : FlagModel y Ψ N j} {n : ℕ} (BM : BaseMetric M n) (l : Fin BM.q) (b : BM.Rb.X) :
    (Σ k, baseIdx ι M.blk k) → ℂ :=
  fun q => BM.Rb.lift b b q / BM.Rb.lift b b ⟨q.1, (BM.F l).c q.1⟩
def flagPt (M : FlagModel y Ψ N j) (F : FrameData ι Ψ N M.Ω M.blk) (b : (Σ k, baseIdx ι M.blk k) → ℂ)
    (h : Ψ → Matrix (Fin N) (Fin N) ℂ) : (Σ k, ι k) → ℂ := fun q =>
  if hk : ∀ p, M.blk p ≠ some q.1 then b ⟨⟨q.1, hk⟩, q.2⟩ else
    ∑ I, valAt M.x (F.u q I) b * minorIJ (h (not_forall.1 hk).choose.1) I (stepCols N j (not_forall.1 hk).choose.2)
def wVec (M : FlagModel y Ψ N j) (F : FrameData ι Ψ N M.Ω M.blk) (b : (Σ k, baseIdx ι M.blk k) → ℂ)
    (h : Ψ → Matrix (Fin N) (Fin N) ℂ) (τ : Ψ) (a : Fin N) (k₀ : K) (ca cb : Fin N) (t : ℂ) :
    (Σ o : Option K, ι (o.getD k₀)) → ℂ
  | ⟨some k, m⟩ => flagPt M F b h ⟨k, m⟩
  | ⟨none, m⟩ => ∑ I, valAt M.x (F.u ⟨k₀, m⟩ I) b *
      minorIJ (h τ * (1 + Matrix.single cb ca t)) I (stepCols N j a)
def plk (M : FlagModel y Ψ N j) (F : FrameData ι Ψ N M.Ω M.blk) (b : (Σ k, baseIdx ι M.blk k) → ℂ)
    (z : (Σ k, ι k) → ℂ) (p : Ψ × Fin N) : ℂ :=
  (M.blk p).elim 1 fun k => ∑ m : ι k, valAt M.x (F.u' (stepCols N j p.2) ⟨k, m⟩) b * z ⟨k, m⟩
abbrev CIdx (Ψ : Type) (N j : ℕ) (τ : Ψ) (ca cb : Fin N) : Type := {q : LowIdx Ψ N j // q.1 ≠ (τ, cb, ca)}
def Lc (τ : Ψ) (ca cb : Fin N) (c : CIdx Ψ N j τ ca cb → ℂ) (τ' : Ψ) : Matrix (Fin N) (Fin N) ℂ := fun r s =>
  if h : (s < r ∧ ((r : ℕ) < N - j ↔ (s : ℕ) < N - j)) ∧ (τ', r, s) ≠ (τ, cb, ca) then
    c ⟨⟨(τ', r, s), h.1⟩, h.2⟩ else if r = s then 1 else 0
def Lca (τ : Ψ) (ca cb : Fin N) (c : CIdx Ψ N j τ ca cb → ℂ) (a : ℂ) : Ψ → Matrix (Fin N) (Fin N) ℂ :=
  Function.update (Lc τ ca cb c) τ (Lc τ ca cb c τ * (1 + Matrix.single cb ca a))
end GlobalTheory.CompanionTheory.Ar.PB.WSq.FC


