-- Prove2me | Definitions.hex_51.hex_dd.Def_P06_ClausePathRealizationModel
-- name    : P06_ClausePathRealizationModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T17:49:24.434897+00:00
-- url     : https://prove2.me/theorems/51dd3005-402e-5f87-bae1-caf6cd516150
-- title:
--   Finite clause-implication path model
-- statement:
--   A finite vertex sequence uses only actual clause-induced implication edges in the public balanced-implication CNF model.
-- source:
--   Constructive interface between the published local clause-edge bridge and balanced-path IPS model.

import Definitions.hex_51.hex_e5.Def_P06_ClauseImplicationBridgeModel

noncomputable section
open BalancedImplicationsLinearMass

namespace P06ClausePathRealization

def PathUsesClauseImplications {n m ℓ : ℕ} (f : CNF n m)
    (vertex : Fin (ℓ + 1) → Literal n) : Prop :=
  ∀ i : Fin ℓ, ClauseImplication f (vertex (Fin.castSucc i)) (vertex i.succ)

end P06ClausePathRealization


