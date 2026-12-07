-- Prove2me | Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinitePlacesInertiaNotLeOpenSubgroup
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinitePlacesInertiaNotLeOpenSubgroup
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:52:02.535416+00:00
-- url     : https://prove2.me/theorems/081a9994-922a-5a96-a4f3-71b8ecc601d9
-- title:
--   Finite Places Inertia Not Le Open Subgroup
-- statement:
--   Definitions and structural lemmas for Finite Places Inertia Not Le Open Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinitePlacesInertiaNotLeOpenSubgroup.lean

import Mathlib
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_52.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinitePlacesInertiaNotFixingFiniteExtension
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps GlobalTheory.DelGlob
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.DelGlob
end GlobalTheory.DelGlob


