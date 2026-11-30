-- Prove2me | Definitions.hex_4b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QConjTorsion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_QConjTorsion
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T15:46:17.574098+00:00
-- url     : https://prove2.me/theorems/4b2ef1cd-2158-431a-8b65-a8080a26483d
-- title:
--   QConj Torsion
-- statement:
--   Definitions and structural lemmas for QConj Torsion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QConjTorsion.lean

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_7d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModularGroupRowVecAndConjRightActionsStatement
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexAutomorphismWeierstrassTorsionQCoeffs
import Definitions.hex_5c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassDivisionValueQExpansionStatement
import Definitions.hex_29.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionNormalizedDerivWeierstrassPTorsionStatement
import Definitions.hex_81.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionNormalizedWeierstrassPTorsionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Matrix ModularForm ComplexConjugate
open GlobalTheory.QFam GlobalTheory.WpFam
namespace GlobalTheory.WpFam.ConjExp
end GlobalTheory.WpFam.ConjExp


