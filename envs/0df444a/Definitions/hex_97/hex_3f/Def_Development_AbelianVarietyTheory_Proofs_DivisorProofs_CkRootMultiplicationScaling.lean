-- Prove2me | Definitions.hex_97.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkRootMultiplicationScaling
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkRootMultiplicationScaling
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T01:45:57.170239+00:00
-- url     : https://prove2.me/theorems/973f6d19-410f-511d-a74e-20b353ec027c
-- title:
--   Ck Root Multiplication Scaling
-- statement:
--   Definitions and structural lemmas for Ck Root Multiplication Scaling, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkRootMultiplicationScaling.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkUniqueCharacterizationStatement
import Definitions.hex_41.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedDifference
import Definitions.hex_13.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoDivisorClassRootStatement
import Definitions.hex_0a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoFlagLiftExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CkSMulRoot
end GlobalTheory.CkSMulRoot
end


