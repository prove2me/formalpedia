-- Prove2me | Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsOrthogonalFrameNormsCoprimeOfUnimodular
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsOrthogonalFrameNormsCoprimeOfUnimodular
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:48:50.085384+00:00
-- url     : https://prove2.me/theorems/93c725e8-50cf-4b3e-9422-e28a96bb66bd
-- title:
--   Exists Orthogonal Frame Norms Coprime Of Unimodular
-- statement:
--   Definitions and structural lemmas for Exists Orthogonal Frame Norms Coprime Of Unimodular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsOrthogonalFrameNormsCoprimeOfUnimodular.lean

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators ComplexOrder
namespace GlobalTheory.MomOne.OrthFrame
variable {g : ℕ}
open scoped ComplexConjugate BigOperators ComplexOrder in
variable {g : ℕ} in
lemma _root_.GlobalTheory.MomOne.OrthFrame.beta_add_left (d : ℕ) (H : Matrix (Fin g) (Fin g) ℂ) (x y z : Fin g → ℂ) :
    _root_.Formalism.L2.Ker.JMB.beta d H (x + y) z = _root_.Formalism.L2.Ker.JMB.beta d H x z + _root_.Formalism.L2.Ker.JMB.beta d H y z := by
  simp only [_root_.Formalism.L2.Ker.JMB.beta, _root_.Formalism.L2.Ker.JMB.hf, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
open scoped ComplexConjugate BigOperators ComplexOrder in
variable {g : ℕ} in
lemma _root_.GlobalTheory.MomOne.OrthFrame.beta_smul_left (d : ℕ) (H : Matrix (Fin g) (Fin g) ℂ) (c : ℂ) (x z : Fin g → ℂ) :
    _root_.Formalism.L2.Ker.JMB.beta d H (c • x) z = c * _root_.Formalism.L2.Ker.JMB.beta d H x z := by
  simp only [_root_.Formalism.L2.Ker.JMB.beta, _root_.Formalism.L2.Ker.JMB.hf, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
noncomputable def betaL (d : ℕ) (H : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : (Fin g → ℂ) →ₗ[ℂ] ℂ where
  toFun x := beta d H x z
  map_add' x y := beta_add_left d H x y z
  map_smul' c x := beta_smul_left d H c x z
end GlobalTheory.MomOne.OrthFrame


