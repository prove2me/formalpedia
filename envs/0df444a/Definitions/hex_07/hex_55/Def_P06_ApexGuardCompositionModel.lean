-- Prove2me | Definitions.hex_07.hex_55.Def_P06_ApexGuardCompositionModel
-- name    : P06_ApexGuardCompositionModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T12:02:34.106986+00:00
-- url     : https://prove2.me/theorems/07551197-e1fe-5962-a96b-29dbc70ee3c6
-- title:
--   Ordered apex guards and linear certificate composition
-- statement:
--   Define P as the ordinary countably-indexed polynomial ring MvPolynomial Nat F₂, with ordered first-true apex guards, apex coverage, and linear composition of guarded source lifts over finite old-slot indices.
-- source:
--   P06 Mycielski local guarded composition; generic finite-index recursive bridge.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace P06ApexGuardComposition

abbrev P := MvPolynomial Nat (ZMod 2)

def guardPrefix (w : Nat → P) (a : Nat) : P :=
  ∏ d ∈ Finset.range a, (1 + w d)

def apexGuard (w : Nat → P) (a : Nat) : P :=
  w a * guardPrefix w a

def apexCoverage (q : Nat) (w : Nat → P) : P :=
  ∏ a ∈ Finset.range q, (1 + w a)

def guardSum (q : Nat) (w : Nat → P) : P :=
  ∑ a ∈ Finset.range q, apexGuard w a

def composedCertificate {q : Nat} {ι : Type} [Fintype ι]
    (apexSource : P) (Q newSlot : Nat → ι → P) : P :=
  apexSource + ∑ a ∈ Finset.range q, ∑ i : ι, Q a i * newSlot a i

end P06ApexGuardComposition
end


