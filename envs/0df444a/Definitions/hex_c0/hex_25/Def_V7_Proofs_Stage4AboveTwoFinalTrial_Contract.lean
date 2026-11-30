-- Prove2me | Definitions.hex_c0.hex_25.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Contract
-- name    : V7_Proofs_Stage4AboveTwoFinalTrial_Contract
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:51:42.419617+00:00
-- url     : https://prove2.me/theorems/c025fd75-fe70-4a73-8869-639433c95be7
-- title:
--   Contract
-- statement:
--   Definitions and structural lemmas for Contract, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Contract.lean

import Definitions.hex_45.hex_1f.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Ledger
set_option autoImplicit true
namespace V7.Stage4AboveTwoFinalTrial
noncomputable def shapeWitness (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (m₁ m₂ : ℕ) : AboveTrialWitness p d where
  nF := nF p eps M D
  nD := nD p eps M D
  completedF := m₁
  completedD := m₂
  etaF := etaF p
  etaD := etaD p eps M D
  gammaF := aboveGamma p (etaF p) (nF p eps M D)
  gammaD := aboveGamma p (etaD p eps M D) (nD p eps M D)
  phaseOne := primalData p (etaF p) (nF p eps M D)
    (phaseOneOracle x0 M D oracle) 0
  phaseTwo := dualData p (etaD p eps M D) (nD p eps M D)
    (phaseTwoOracle p eps M D x0 oracle)
  phaseTwoCenter := phaseTwoCenter p eps M D x0 oracle
end V7.Stage4AboveTwoFinalTrial


