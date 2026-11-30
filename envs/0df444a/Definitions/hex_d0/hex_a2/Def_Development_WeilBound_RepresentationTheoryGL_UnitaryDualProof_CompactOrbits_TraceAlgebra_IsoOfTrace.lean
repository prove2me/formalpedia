-- Prove2me | Definitions.hex_d0.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_IsoOfTrace
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_IsoOfTrace
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T07:28:29.27978+00:00
-- url     : https://prove2.me/theorems/d0a2cbb7-2353-5ce1-9120-9317ed695381
-- title:
--   Iso Of Trace
-- statement:
--   Definitions and structural lemmas for Iso Of Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/TraceAlgebra/IsoOfTrace.lean

import Definitions.hex_4d.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_LocStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace PositivityTheory.RgUd.T.Alg
open PositivityTheory.RgUd.T
variable (k : Type) [Field k] [CharZero k]
def JC : Prop :=
  ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) k), ∃ s ∈ Algebra.adjoin k {x},
    Module.End.IsSemisimple (Matrix.toLin' s) ∧ IsNilpotent (x - s)
def TrNil : Prop :=
  ∀ (n : ℕ) (x s z : Matrix (Fin n) (Fin n) k), s ∈ Algebra.adjoin k {x} → IsNilpotent (x - s) → Commute z x →
    ∀ j : ℕ, trace (z * x ^ j) = trace (z * s ^ j)
def TrAll : Prop :=
  ∀ (n : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (x x' : Matrix (Fin n) (Fin n) k), pZ Z x = pZ Z x' →
    ∀ z ∈ Z, ∀ j : ℕ, trace (z * x ^ j) = trace (z * x' ^ j)
def IsoOfTrace : Prop :=
  ∀ (n : ℕ) (R : Type) [CommRing R] [Algebra k R] [FiniteDimensional k R] [IsReduced R]
    (ρ ρ' : R →ₐ[k] Module.End k (Fin n → k)), (∀ r, LinearMap.trace k _ (ρ r) = LinearMap.trace k _ (ρ' r)) →
    ∃ φ : (Fin n → k) ≃ₗ[k] (Fin n → k), ∀ r v, φ (ρ r v) = ρ' r (φ v)
def Conj : Prop :=
  ∀ (n : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)), CR Z → ∀ s s' : Matrix (Fin n) (Fin n) k, s ∈ Bz Z → s' ∈ Bz Z →
    Module.End.IsSemisimple (Matrix.toLin' s) → Module.End.IsSemisimple (Matrix.toLin' s') →
    (∀ z ∈ Z, ∀ j : ℕ, trace (z * s ^ j) = trace (z * s' ^ j)) →
    ∃ g ∈ Gz Z, g.val * s * g⁻¹.val = s'
end PositivityTheory.RgUd.T.Alg


