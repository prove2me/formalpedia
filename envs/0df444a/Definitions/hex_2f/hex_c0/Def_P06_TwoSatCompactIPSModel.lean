-- Prove2me | Definitions.hex_2f.hex_c0.Def_P06_TwoSatCompactIPSModel
-- name    : P06_TwoSatCompactIPSModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T18:57:24.652313+00:00
-- url     : https://prove2.me/theorems/2fc0b61d-55ec-571c-9276-40d2c9838e68
-- title:
--   Compact IPS certificates for unsatisfiable 2-CNF
-- statement:
--   Combines the original clause-occurrence indexed 2-CNF model, balanced arithmetic DAG semantics and an explicit global degree/gate bound.
-- source:
--   Use the public simple contradictory paths, the balanced shared-node IPS path construction, and a separate empty-clause input certificate.

import Definitions.hex_8f.hex_d9.Def_P06_TwoSatSimplePathsModel
import Definitions.hex_ab.hex_6d.Def_SignatureBalancedUnitBridge

noncomputable section
open BalancedImplicationsLinearMass

namespace P06TwoSatCompactIPS

def Statement : Prop :=
  ∃ C : ℕ, ∀ {n : ℕ} (F : TwoSatImplicationPaths.Formula n),
    (∀ c ∈ F, c.card ≤ 2) →
    (¬ ∃ a : Fin n → Bool, TwoSatImplicationPaths.IsSatisfying F a) →
    ∃ c : ArithmeticCircuit n F.length,
      IsPlaceholderLinearIPSCertificate (TwoSatIndexedBridge.indexedFormula F)
        (sourceDegreeBound (2 * n)) c.output ∧ c.gateCount ≤ C * (n + 1)

end P06TwoSatCompactIPS


