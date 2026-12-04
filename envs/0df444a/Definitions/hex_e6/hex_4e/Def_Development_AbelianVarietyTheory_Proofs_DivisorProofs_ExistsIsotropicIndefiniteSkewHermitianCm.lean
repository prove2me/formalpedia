-- Prove2me | Definitions.hex_e6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicIndefiniteSkewHermitianCm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicIndefiniteSkewHermitianCm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:02:54.912157+00:00
-- url     : https://prove2.me/theorems/e64e34e7-cbc0-5794-acb2-750b60333a1c
-- title:
--   Exists Isotropic Indefinite Skew Hermitian Cm
-- statement:
--   Definitions and structural lemmas for Exists Isotropic Indefinite Skew Hermitian Cm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicIndefiniteSkewHermitianCm.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
import Definitions.hex_05.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsotropicOfIndefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.PlaneSkew
noncomputable section
namespace GlobalTheory.PlaneSkew
end GlobalTheory.PlaneSkew


