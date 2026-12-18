-- Prove2me | Definitions.hex_ab.hex_6d.Def_SignatureBalancedUnitBridge
-- name    : SignatureBalancedUnitBridge
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T10:39:44.691484+00:00
-- url     : https://prove2.me/theorems/ab6d4bc8-d5e6-56ea-8f7d-8c6c59443f9b
-- title:
--   Simple path plus actual unit-clause certificate interface
-- statement:
--   Defines the balanced-path provider with a uniform gate constant and the unary path-plus-unit certificate statement. It assumes the simple input path; it does not assert implication-path completeness for arbitrary unsatisfiable 2-CNFs.
-- source:
--   P06 research archive, balanced implication-path and unit-clause certificate component.

import Definitions.hex_f9.hex_6f.Def_Def_BalancedImplicationsLinearMass

namespace SignatureBalancedUnitBridge
open BalancedImplicationsLinearMass

def oppositeLiteral {n : ℕ} (l : Literal n) : Literal n := (l.1, !l.2)

/-- The public balanced-path theorem with its uniform gate constant fixed. -/
def BalancedPathProvider (C : ℕ) : Prop :=
  ∀ (n m ℓ₁ ℓ₂ : ℕ) (f : CNF n m)
    (left : ImplicationPath n m ℓ₁) (right : ImplicationPath n m ℓ₂),
    left.formula = f → right.formula = f →
    0 < ℓ₁ → 0 < ℓ₂ →
    (∃ p q : Literal n, p.1 = q.1 ∧ p.2 ≠ q.2 ∧
      left.vertex 0 = p ∧ left.vertex (Fin.last ℓ₁) = q ∧
      right.vertex 0 = q ∧ right.vertex (Fin.last ℓ₂) = p) →
    Function.Injective left.vertex → Function.Injective right.vertex →
    (∀ j, (f j).card ≤ 2) →
    ∃ c : ArithmeticCircuit n m,
      IsPlaceholderLinearIPSCertificate f
        (sourceDegreeBound (max ℓ₁ ℓ₂)) c.output ∧
      (((∀ i, (left.edge i).unit = false) ∧
        (∀ i, (right.edge i).unit = false)) →
        c.output.totalDegree ≤ sourceDegreeBoundWithoutUnits (max ℓ₁ ℓ₂)) ∧
      c.gateCount ≤ C * (ℓ₁ + ℓ₂)

/-- Given a simple implication path from a literal to its complement and an
actual unit clause in the formula, produce the usual placeholder-linear IPS
certificate by adding the reverse unit edge. The statement explicitly retains
the uniform constant from the balanced-path result. It does not assert that an
arbitrary unsatisfiable 2-CNF supplies the input path. -/
def PathAndUnitCertificateStatement : Prop :=
  ∃ C : ℕ, ∀ {n m L : ℕ} (f : CNF n m) (l : Literal n)
    (p : ImplicationPath n m L) (j : Fin m),
    p.formula = f →
    p.vertex 0 = l →
    p.vertex (Fin.last L) = oppositeLiteral l →
    0 < L →
    Function.Injective p.vertex →
    f j = {l} →
    (∀ k, (f k).card ≤ 2) →
    ∃ c : ArithmeticCircuit n m,
      IsPlaceholderLinearIPSCertificate f (sourceDegreeBound (max L 1)) c.output ∧
      c.gateCount ≤ C * (L + 1)

def P06_UnitConflictBalancedCertificate : Prop :=
  PathAndUnitCertificateStatement

end SignatureBalancedUnitBridge


