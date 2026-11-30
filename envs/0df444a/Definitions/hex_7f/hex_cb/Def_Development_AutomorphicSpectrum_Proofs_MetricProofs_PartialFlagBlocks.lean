-- Prove2me | Definitions.hex_7f.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PartialFlagBlocks
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_PartialFlagBlocks
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:39:24.452412+00:00
-- url     : https://prove2.me/theorems/7fcb243d-107e-535c-9fea-0724f9096c57
-- title:
--   Partial Flag Blocks
-- statement:
--   Definitions and structural lemmas for Partial Flag Blocks, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PartialFlagBlocks.lean

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback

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
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.FA
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} {N j : ℕ}
abbrev PartialFlagBlocks (M : FlagModel y Ψ N j) (p : Ψ × Fin N) : Type :=
  {k : K // (∀ p', M.blk p' ≠ some k) ∨ M.blk p = some k}
instance (M : FlagModel y Ψ N j) (p : Ψ × Fin N) : Fintype (PartialFlagBlocks M p) := Fintype.ofFinite _
abbrev stepIdx (M : FlagModel y Ψ N j) (p : Ψ × Fin N) : PartialFlagBlocks M p → Type := fun k => ι k.1
def stepV (M : FlagModel y Ψ N j) (p : Ψ × Fin N) : (Σ k, stepIdx M p k) → Σ k, ι k :=
  fun q => ⟨q.1.1, q.2⟩
def IsStepMember {M : FlagModel y Ψ N j} {n e : ℕ} (BM : BaseMetric M n) (R : AnLogRes (mCoordIdeal y) ⊤ e)
    (pr : R.X → BM.Rb.X) (hp : HoloMap R.A BM.Rb.A pr) (p : Ψ × Fin N) (ph : R.X → ℝ)
    (phT : ℝ → R.X → ℝ) (line : ℝ → HermLine ι) (C₅ C t₀ : ℝ) : Prop :=
  IsSingWeight R.A (BM.L.pullback pr hp.1) (fun x y => BM.s (pr x) (pr y))
      (potOf R (fsHerm ι (M.dy p))) ph C₅ ∧
    IsRegFamily R.A (potOf R (fsHerm ι fun _ => 1)) (BM.L.pullback pr hp.1)
      (fun x y => BM.s (pr x) (pr y)) (potOf R (fsHerm ι (M.dy p))) ph phT C t₀ ∧
    IsRegFamilyC2 R.A (fun x y => BM.s (pr x) (pr y)) ph phT ∧
    (∀ t, (line t).a = M.dy p) ∧
    (∀ t, M.OnStep p (line t)) ∧
    (∀ t, 0 < t → t ≤ t₀ → IsSmoothHerm (line t) ∧ ∀ x, Real.log ((line t).h (R.lift x x)) =
      Real.log ((fsHerm ι (M.dy p)).h (R.lift x x)) + phT t x) ∧
    (∀ x, pr x ∉ bdry BM.s → Real.log ((BM.hom p).h (R.lift x x)) =
      Real.log ((fsHerm ι (M.dy p)).h (R.lift x x)) + ph x) ∧
    (∀ x x', pr x = pr x' →
      (∀ k, M.blk p = some k → ∃ a : ℂ, ∀ m : ι k, R.lift x x ⟨k, m⟩ = a * R.lift x' x' ⟨k, m⟩) →
        ph x = ph x' ∧ ∀ t, phT t x = phT t x') ∧
    ((p.2 : ℕ) + 1 = N → ∀ t, IsPsh R.A ((potOf R (fsHerm ι (M.dy p)) + LocPot.ofFun (phT t)).rsmul (-1)) ∧
      IsPsh R.A (potOf R (fsHerm ι (M.dy p)) + LocPot.ofFun (phT t)) ∧ phT t = ph)
end GlobalTheory.CompanionTheory.Ar.PB.FA


