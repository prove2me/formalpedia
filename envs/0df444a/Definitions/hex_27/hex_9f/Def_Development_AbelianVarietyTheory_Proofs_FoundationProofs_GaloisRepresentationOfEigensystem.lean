-- Prove2me | Definitions.hex_27.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisRepresentationOfEigensystem
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisRepresentationOfEigensystem
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T16:51:22.493527+00:00
-- url     : https://prove2.me/theorems/279f0866-e47f-57e3-8f01-574a475fed56
-- title:
--   Galois Representation Of Eigensystem
-- statement:
--   Definitions and structural lemmas for Galois Representation Of Eigensystem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisRepresentationOfEigensystem.lean

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CayleyHamiltonHeckeEigenvectorEveryGaloisElementStatement
import Definitions.hex_38.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoDimRepQuadraticRelationStatement
import Definitions.hex_9c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommGaloisActionModularTowerStatement
import Definitions.hex_eb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerBettiModuleFreeFiniteStatement
import Definitions.hex_ec.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalBMemKummerInvariantSetStatement
import Definitions.hex_fb.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSetStatement
import Definitions.hex_9c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerBAdmissibleHeckeCommuteStatement
import Definitions.hex_e3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdjoinStableAndCommutes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
namespace GlobalTheory.KZ.HeckeProj
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
section BC
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M] (E : Type) [Field E] [Algebra R E]
  (B : Submodule R M)
end BC
section Gen
variable {E V G : Type} [Field E] [AddCommGroup V] [Module E V]
end Gen
end GlobalTheory.KZ.HeckeProj
namespace GlobalTheory.KZ.HeckeProj
end GlobalTheory.KZ.HeckeProj


