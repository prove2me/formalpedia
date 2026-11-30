-- Prove2me | Definitions.hex_4c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IteratedFDerivAlgebraicDirectionsJetTransport
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IteratedFDerivAlgebraicDirectionsJetTransport
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T08:15:51.586078+00:00
-- url     : https://prove2.me/theorems/4ca2adff-0a8d-5617-94ff-fd4ec4245aff
-- title:
--   Iterated FDeriv Algebraic Directions Jet Transport
-- statement:
--   Definitions and structural lemmas for Iterated FDeriv Algebraic Directions Jet Transport, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IteratedFDerivAlgebraicDirectionsJetTransport.lean

import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
noncomputable section
namespace GlobalTheory.JetTransport
section Formal
variable {σ : Type} [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime]
def factP (n : σ →₀ ℕ) : ℂ_[p] := ∏ i, ((n i).factorial : ℂ_[p])
def cntL (l : List σ) : σ →₀ ℕ := (l.map fun k => Finsupp.single k 1).sum
end Formal
section Cplx
variable {σ : Type} [Fintype σ]
def cnt {k : ℕ} (f : Fin k → σ) (i : σ) : ℕ := (Finset.univ.filter fun j => f j = i).card
def cntF {m : ℕ} (f : Fin m → σ) : σ →₀ ℕ := ∑ j, Finsupp.single (f j) 1
end Cplx
section Main
variable {D : D7} {N N' : ℕ}
end Main
end GlobalTheory.JetTransport
namespace GlobalTheory.JetTransport
end GlobalTheory.JetTransport


