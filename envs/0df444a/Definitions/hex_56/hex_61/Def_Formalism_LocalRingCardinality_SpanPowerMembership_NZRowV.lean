-- Prove2me | Definitions.hex_56.hex_61.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowV
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_NZRowV
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T03:49:55.883054+00:00
-- url     : https://prove2.me/theorems/56611d49-6521-51d8-8ab7-72fd8143aeca
-- title:
--   NZRow V
-- statement:
--   Definitions and structural lemmas for NZRow V, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowV.lean

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions MvPolynomial
section Det
end Det
section Eval
variable {Lt : Type} (N0 N1 : ℕ) (l : ℕ) [Fact l.Prime]
def xS : Lt × ℕ × Fin N0 → ℂ_[l] := fun k => if k.2.1 = (k.2.2 : ℕ) then 1 else 0
def zS : Lt × Fin N0 × Fin N1 → ℂ_[l] := fun k => if (k.2.1 : ℕ) = (k.2.2 : ℕ) then 1 else 0
open Classical in

def ThE : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l] := fun μ =>
  if ∀ k ∈ μ.support, zS N0 N1 l k = 1 then (μ.prod fun _ n => (n.factorial : ℂ_[l]))⁻¹ else 0
variable [Fintype Lt] [DecidableEq Lt]
end Eval
end Formalism.BasicNotions.Examples₂.NZ


