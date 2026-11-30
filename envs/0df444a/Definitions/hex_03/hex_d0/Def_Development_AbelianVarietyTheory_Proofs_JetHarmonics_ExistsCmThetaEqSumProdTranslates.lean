-- Prove2me | Definitions.hex_03.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmThetaEqSumProdTranslates
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmThetaEqSumProdTranslates
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:46:36.840891+00:00
-- url     : https://prove2.me/theorems/03d0d4da-61a0-5c74-8089-4317acb3e64d
-- title:
--   Exists Cm Theta Eq Sum Prod Translates
-- statement:
--   Definitions and structural lemmas for Exists Cm Theta Eq Sum Prod Translates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsCmThetaEqSumProdTranslates.lean

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpUConstMul
import Definitions.hex_30.hex_21.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HeisenbergOperatorsOrthogonalFrameCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators
namespace GlobalTheory.MomOne.ThetaDecomp
def okGroup (d : ℕ) : AddSubgroup ℂ where
  carrier := {z | InOK d z}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨u, v, rfl⟩ ⟨u', v', rfl⟩
    exact ⟨u + u', v + v', by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨u, v, rfl⟩
    exact ⟨-u, -v, by push_cast; ring⟩
noncomputable def betaL {g : ℕ} (d : ℕ) (Hm : Matrix (Fin g) (Fin g) ℂ) (y : Fin g → ℂ) : (Fin g → ℂ) →ₗ[ℂ] ℂ where
  toFun v := beta d Hm v y
  map_add' v w := by simp only [beta, hf, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c v := by
    simp only [beta, hf, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
end GlobalTheory.MomOne.ThetaDecomp
namespace GlobalTheory.MomOne
open ThetaDecomp
end GlobalTheory.MomOne


