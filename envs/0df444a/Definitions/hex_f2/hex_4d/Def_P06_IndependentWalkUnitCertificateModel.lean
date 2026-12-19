-- Prove2me | Definitions.hex_f2.hex_4d.Def_P06_IndependentWalkUnitCertificateModel
-- name    : P06_IndependentWalkUnitCertificateModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T18:17:52.860733+00:00
-- url     : https://prove2.me/theorems/f24dd1a4-62e7-58ff-acaf-7acd045bf946
-- title:
--   Clause-implication walk and unit-conflict certificate
-- statement:
--   Defines a finite vertex-indexed clause-implication walk and the uniform circuit-certificate statement over the public balanced 2-CNF model.
-- source:
--   Independent composition of the public local clause-edge bridge and balanced path/unit IPS certificate.

import Definitions.hex_51.hex_e5.Def_P06_ClauseImplicationBridgeModel
import Definitions.hex_ab.hex_6d.Def_SignatureBalancedUnitBridge

noncomputable section
open BalancedImplicationsLinearMass

namespace P06IndependentWalkUnitCertificate

def PathUsesClauseImplications {n m ℓ : ℕ} (f : CNF n m)
    (vertex : Fin (ℓ + 1) → Literal n) : Prop :=
  ∀ i : Fin ℓ, ClauseImplication f (vertex (Fin.castSucc i)) (vertex i.succ)

def CertificateStatement : Prop :=
  ∃ C : ℕ, ∀ {n m L : ℕ} (f : CNF n m) (l : Literal n)
      (vertex : Fin (L + 1) → Literal n) (j : Fin m),
    PathUsesClauseImplications f vertex →
    vertex 0 = l → vertex (Fin.last L) = oppositeLiteral l →
    0 < L → Function.Injective vertex → f j = {l} →
    (∀ k, (f k).card ≤ 2) →
    ∃ c : ArithmeticCircuit n m,
      IsPlaceholderLinearIPSCertificate f (sourceDegreeBound (max L 1)) c.output ∧
      c.gateCount ≤ C * (L + 1)

end P06IndependentWalkUnitCertificate


