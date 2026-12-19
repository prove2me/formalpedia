-- Prove2me | Definitions.hex_59.hex_7a.Def_P06_GeneralWalkUnitModel
-- name    : P06_GeneralWalkUnitModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T18:35:26.57875+00:00
-- url     : https://prove2.me/theorems/597a1c9c-0d7e-55f8-b163-4b763ee7c2e7
-- title:
--   Arbitrary clause walk and unit-conflict certificate
-- statement:
--   The certificate statement takes any finite clause-induced walk, including repeated vertices, plus an actual matching unit clause.
-- source:
--   Endpoint-preserving directed loop erasure followed by the published simple-walk unit-conflict IPS theorem; the log-degree bound is monotone.

import Definitions.hex_f2.hex_4d.Def_P06_IndependentWalkUnitCertificateModel

noncomputable section
open BalancedImplicationsLinearMass P06IndependentWalkUnitCertificate

namespace P06GeneralWalkUnitCertificate

def CertificateStatement : Prop :=
  ∃ C : ℕ, ∀ {n m L : ℕ} (f : CNF n m) (l : Literal n)
      (vertex : Fin (L + 1) → Literal n) (j : Fin m),
    PathUsesClauseImplications f vertex →
    vertex 0 = l → vertex (Fin.last L) = oppositeLiteral l →
    f j = {l} → (∀ k, (f k).card ≤ 2) →
    ∃ c : ArithmeticCircuit n m,
      IsPlaceholderLinearIPSCertificate f (sourceDegreeBound (max L 1)) c.output ∧
      c.gateCount ≤ C * (L + 1)

end P06GeneralWalkUnitCertificate


