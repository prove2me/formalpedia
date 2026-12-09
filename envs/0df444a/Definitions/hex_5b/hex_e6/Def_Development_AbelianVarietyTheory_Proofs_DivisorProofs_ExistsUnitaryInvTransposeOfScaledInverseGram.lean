-- Prove2me | Definitions.hex_5b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryInvTransposeOfScaledInverseGram
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryInvTransposeOfScaledInverseGram
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-09T19:00:39.495646+00:00
-- url     : https://prove2.me/theorems/5be6a578-0eb6-5ce5-96d3-eb66b36d4fe1
-- title:
--   Exists Unitary Inv Transpose Of Scaled Inverse Gram
-- statement:
--   Definitions and structural lemmas for Exists Unitary Inv Transpose Of Scaled Inverse Gram, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryInvTransposeOfScaledInverseGram.lean

import Mathlib
import Mathlib
import Definitions.hex_32.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLEpsPairMem
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.SiegelThetaInvT
def invT {A n : Type} [CommRing A] [Fintype n] [DecidableEq n] (m : GL n A) : GL n A :=
  ⟨(m⁻¹).1ᵀ, m.1ᵀ, by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
end GlobalTheory.SiegelThetaInvT


