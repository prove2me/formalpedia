-- Prove2me | Definitions.hex_fa.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianModelOfOrthonormalBasis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianModelOfOrthonormalBasis
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:52:52.119687+00:00
-- url     : https://prove2.me/theorems/fa401272-5e70-5ead-9798-d990b60d5cf3
-- title:
--   Exists Hermitian Model Of Orthonormal Basis
-- statement:
--   Definitions and structural lemmas for Exists Hermitian Model Of Orthonormal Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHermitianModelOfOrthonormalBasis.lean

import Mathlib
import Definitions.hex_31.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjRelEquiv
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat
open scoped Classical
noncomputable section
namespace GlobalTheory.KapLat.ModelOfBasis
variable {K : GlobalTheory.UnitLemma.UQ} (B : GlobalTheory.UnitLemma.InvAlg K)
end GlobalTheory.KapLat.ModelOfBasis


