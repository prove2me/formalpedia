-- Prove2me | Definitions.hex_2e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportModularFamilyGL2ZModWeierstrass
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportModularFamilyGL2ZModWeierstrass
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:33:05.053276+00:00
-- url     : https://prove2.me/theorems/2eeae0ef-d029-4469-94d5-b7389bb5bd23
-- title:
--   Transport Modular Family GL2 ZMod Weierstrass
-- statement:
--   Definitions and structural lemmas for Transport Modular Family GL2 ZMod Weierstrass, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportModularFamilyGL2ZModWeierstrass.lean

import Mathlib
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_12.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportOfSeparating
import Definitions.hex_63.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QAllQConjOfDvd
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModularGroupRowVecAndConjRightActions
import Definitions.hex_26.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VactVmul
import Definitions.hex_4b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QConjTorsion
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VmulNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF IsTauOf)
open ModularForm (E₄ E₆)
open GlobalTheory.WpFam
namespace GlobalTheory.WpFamGL
end GlobalTheory.WpFamGL


