-- Prove2me | Definitions.hex_f9.hex_ea.Def_GroupedStarNonemptyShortcut
-- name    : GroupedStarNonemptyShortcut
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-02T13:31:53.38658+00:00
-- url     : https://prove2.me/theorems/f9ea677e-2f01-4c9f-a029-f3bd923f4e16
-- title:
--   Partial block-implication augmentation of the grouped-star IPS encoding
-- statement:
--   Fix $m$ positions divided into nonempty consecutive blocks. The unaugmented grouped-star encoding has one independent placeholder for each original generator. For a subset $S$ of block ends, keep every such placeholder and add exactly one fresh placeholder for each $j\in S$. Write $q_j$ for the terminal prefix variable of that block. At zero substitution all placeholders vanish; at generator substitution the fresh one is replaced by
--
--   $$W_j=x(1+q_j).$$
--
--   Here $x$ and $q_j$ stay distinct source variables in the ordinary polynomial ring over $\mathbb F_2$. A certificate vanishes under the first substitution and equals one under the second. The joint total degree is measured **before** either substitution. The reaching predicate records a finite topologically ordered arithmetic circuit, its size (including input gates), and linearity in the placeholders.
-- source:
--   P06, One shortcut suffices, §§2–4 (fixed manuscript 450fed67876fe5e2a19b4e963db731892ec03dc6); unaugmented reference: https://prove2.me/theorems/2582c176-d133-5108-9053-40c27336a697

import Definitions.hex_c9.hex_95.Def_T69P06GroupedStar

/-! Partial augmentation of the grouped-star CNF.  Each selected block end
adds one fresh placeholder.  No shortcut for an unselected end is available. -/
namespace P06GroupedStar.Shortcut
noncomputable section
open MvPolynomial

abbrev V (m : ℕ) (b : Fin m → Bool) (S : Finset (Fin m)) :=
  Sum (jointVariables m b) {i : Fin m // i ∈ S}
abbrev JP (m : ℕ) (b : Fin m → Bool) (S : Finset (Fin m)) := MvPolynomial (V m b S) F2

def zeroAt (m : ℕ) (b : Fin m → Bool) (S : Finset (Fin m)) : V m b S → Poly (2*m+1)
  | .inl v => zeroPlaceholders m b v
  | .inr _ => 0

def actualAt (m : ℕ) (b : Fin m → Bool) (S : Finset (Fin m)) : V m b S → Poly (2*m+1)
  | .inl v => substituteGenerators m b v
  | .inr i => P06GroupedStar.X (xVar m) * (1 + P06GroupedStar.X (pVar m i.val))

def Certificate {m : ℕ} {b : Fin m → Bool} {S : Finset (Fin m)} (p : JP m b S) : Prop :=
  aeval (zeroAt m b S) p = 0 ∧ aeval (actualAt m b S) p = 1

/-- A sum of individual placeholders with polynomial coefficients in the
original variables. In particular no two placeholder factors are multiplied. -/
inductive SourceLinear {m : ℕ} {b : Fin m → Bool} {S : Finset (Fin m)} : JP m b S → Prop
  | zero : SourceLinear 0
  | old (g : Fin (originalGenerators m b).length) : SourceLinear (MvPolynomial.X (.inl (.inr g)))
  | extra (i : {i : Fin m // i ∈ S}) : SourceLinear (MvPolynomial.X (.inr i))
  | add {p q : JP m b S} : SourceLinear p → SourceLinear q → SourceLinear (p+q)
  | mulSource (v : Fin (2*m+1)) {p : JP m b S} : SourceLinear p → SourceLinear (MvPolynomial.X (.inl (.inl v)) * p)

def Reaches (m : ℕ) (b : Fin m → Bool) (S : Finset (Fin m)) (d limit : ℕ) : Prop :=
  ∃ c : ArithmeticCircuit (V m b S),
    let p : JP m b S := evalCircuit c MvPolynomial.X
    Certificate p ∧ SourceLinear p ∧ p.totalDegree = d ∧ circuitSize c ≤ limit

/-- One or more arbitrary block shortcuts: exact degree for unrestricted IPS
and a uniform linear-size reaching circuit linear in its placeholders. -/
def ExactTarget : Prop :=
  ∃ A : ℕ, ∀ (m : ℕ) (b : Fin m → Bool) (S : Finset (Fin m)),
    BlockShape m b → S ⊆ blockEnds m b → S.Nonempty →
    (∀ p : JP m b S, Certificate p → blockCount m b ≤ p.totalDegree) ∧
      Reaches m b S (blockCount m b) (A*(m+1))

end
end P06GroupedStar.Shortcut


