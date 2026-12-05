-- Prove2me | Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T23:23:37.22068+00:00
-- url     : https://prove2.me/theorems/4cbef4a7-3b23-5219-a051-8f8e700fb062
-- title:
--   Schubert Cell Open Immersion
-- statement:
--   Definitions and structural lemmas for Schubert Cell Open Immersion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchubertCellOpenImmersion.lean

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_70.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockLuDecompositionExists
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellPointImmersionStatement
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
namespace GlobalTheory
def rowPermGL (A : Type) [CommRing A] {N : ℕ} (σ : Equiv.Perm (Fin N)) : GL (Fin N) A :=
  GeneralLinearGroup.mk'' ((1 : Matrix (Fin N) (Fin N) A).submatrix σ id) (by
    rw [det_permute, det_one, mul_one]
    exact (Equiv.Perm.sign σ).isUnit.map (Int.castRingHom _))
end GlobalTheory


