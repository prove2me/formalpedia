-- Prove2me | Definitions.hex_84.hex_0c.Def_V7_Proofs_Stage3BelowTwoS3F_Contract
-- name    : V7_Proofs_Stage3BelowTwoS3F_Contract
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:52:21.114097+00:00
-- url     : https://prove2.me/theorems/840cc160-8859-5c85-a574-28f080cf9882
-- title:
--   Contract
-- statement:
--   Definitions and structural lemmas for Contract, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Contract.lean

import Definitions.hex_a4.hex_25.Def_V7_Proofs_Stage3BelowTwoS3F_Certificate
set_option autoImplicit true
namespace V7.Stage3BelowTwoS3F
noncomputable def shapeWitness (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (m₁ m₂ : ℕ) : BelowTrialWitness p d where
  n := horizon p eps M D
  completedOne := m₁
  completedTwo := m₂
  phaseOne := primalData p (horizon p eps M D) (phaseOneOracle x0 M D oracle) 0 0
  phaseTwo := dualData p (horizon p eps M D)
    (phaseTwoOracle p eps M D x0 oracle)
  phaseTwoCenter := phaseTwoCenter p eps M D x0 oracle
end V7.Stage3BelowTwoS3F


