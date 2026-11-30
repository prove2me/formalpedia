-- Prove2me | Definitions.hex_cf.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_CycSec
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_CycSec
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T03:01:56.911285+00:00
-- url     : https://prove2.me/theorems/cf3dac79-52aa-5830-9c98-2f22df57439f
-- title:
--   Cyc Sec
-- statement:
--   Definitions and structural lemmas for Cyc Sec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/CycSec.lean

import Mathlib
import Definitions.hex_ba.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacOut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology MvPolynomial
open scoped NNReal
namespace PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
variable {m n : ℕ}
def DN (ε : Fin m → Bool) (t : ℝ) (h : Matrix (Fin n) (Fin n) ℂ) (R : PX m n) : PX m n :=
  C (Complex.I * t) * (∑ i, ∑ j, C (h i j) * Qp ε j i) * R
def eulH (H : Matrix (Fin n) (Fin n) ℂ) (R : PX m n) : PX m n :=
  ∑ a : Fin m, ∑ j : Fin n, ((∑ i, X (a, i, false) * C (H i j)) * pderiv (a, j, false) R +
    (∑ i, X (a, i, true) * C (star (H i j))) * pderiv (a, j, true) R)
def DM (ε : Fin m → Bool) (c : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (R : PX m n) : PX m n :=
  C ((m : ℂ) * H.trace) * R + eulH H R -
    C (2 * (c : ℂ)) * (∑ i, ∑ j, C (H i j) * (Qb ε true j i + Qb ε false j i)) * R
def SecDer : Prop := ∀ (m n : ℕ) (ε : Fin m → Bool) (c t : ℝ) (p q : ℕ) (e : ℤ) (sL : PX m n →ₗ[ℂ] (GR n → ℂ))
  (ρ : GR n → PX m n →ₗ[ℂ] PX m n), LocData ε c t p q e sL ρ → ∀ (R : PX m n),
    R ∈ Algebra.adjoin ℂ (Set.range fun k : Bool × Fin n × Fin n => (Qb ε k.1 k.2.1 k.2.2 : PX m n)) → ∀ (y : GR n)
    (H : Matrix (Fin n) (Fin n) ℂ), H.IsHermitian →
    (∃ f : ℝ → GR n, ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ, s ≠ 0 → |s| < η → ∀ k : KR n,
      ‖(sL R ((k : GR n) * y * f s) - sL R ((k : GR n) * y)) / s - sL (DN ε t H R) ((k : GR n) * y)‖ ≤ δ) ∧
    (∃ f : ℝ → GR n, ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ, s ≠ 0 → |s| < η → ∀ k : KR n,
      ‖(sL R ((k : GR n) * y * f s) - sL R ((k : GR n) * y)) / s - sL (DM ε c H R) ((k : GR n) * y)‖ ≤ δ)
end PositivityTheory.Rg.Sw.AbsSt


