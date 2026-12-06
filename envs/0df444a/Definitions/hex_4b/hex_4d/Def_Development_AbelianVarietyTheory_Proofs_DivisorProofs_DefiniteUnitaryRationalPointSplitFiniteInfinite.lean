-- Prove2me | Definitions.hex_4b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryRationalPointSplitFiniteInfinite
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryRationalPointSplitFiniteInfinite
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:09:57.557347+00:00
-- url     : https://prove2.me/theorems/4b4dc1ad-e2f3-53cb-ab4d-51f34ed97b33
-- title:
--   Definite Unitary Rational Point Split Finite Infinite
-- statement:
--   Definitions and structural lemmas for Definite Unitary Rational Point Split Finite Infinite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteUnitaryRationalPointSplitFiniteInfinite.lean

import Mathlib
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSplitFinMulSplitInf
import Definitions.hex_3a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalComponentDefiniteUnitaryFinitePartEqLocalPo
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TrKer
open scoped Classical TensorProduct Topology
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.BCT.RatSplit
end GlobalTheory.BCT.RatSplit


