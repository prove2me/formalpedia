-- Prove2me | Definitions.hex_31.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceStableTwistedOrbitalUnitEqLatticeSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceStableTwistedOrbitalUnitEqLatticeSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:36:50.257359+00:00
-- url     : https://prove2.me/theorems/316b3590-15c0-5681-9a27-46b081903ee2
-- title:
--   Inert Place Stable Twisted Orbital Unit Eq Lattice Sum
-- statement:
--   Definitions and structural lemmas for Inert Place Stable Twisted Orbital Unit Eq Lattice Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceStableTwistedOrbitalUnitEqLatticeSum.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_0b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnramifiedQuadraticDatumAtInertPlaceStatement
import Definitions.hex_1b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLemmaUnramifiedProductUnitaryGroupsStatement
import Definitions.hex_cb.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfReciprocalInvAlgWithPolyStatement
import Definitions.hex_30.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasePointTwistedHermUnimodularEqSelfDualStatement
import Definitions.hex_4f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralUnitGLEqHermitianLatticeCoStatement
import Definitions.hex_2a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjugacyClassesEquivUnitsModNormsNonspliStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.InertTwUnit
end GlobalTheory.InertTwUnit


