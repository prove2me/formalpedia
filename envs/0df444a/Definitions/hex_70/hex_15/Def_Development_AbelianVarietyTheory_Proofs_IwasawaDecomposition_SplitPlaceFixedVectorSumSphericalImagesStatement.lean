-- Prove2me | Definitions.hex_70.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceFixedVectorSumSphericalImagesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceFixedVectorSumSphericalImagesStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:11:28.197576+00:00
-- url     : https://prove2.me/theorems/701581d6-d869-594e-94c6-15a8fadb4c65
-- title:
--   Split Place Fixed Vector Sum Spherical Images Statement
-- statement:
--   Definitions and structural lemmas for Split Place Fixed Vector Sum Spherical Images Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceFixedVectorSumSphericalImagesStatement.lean

import Mathlib
import Definitions.hex_d4.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceFixedVectorSumSphericalImages
import Mathlib
import Definitions.hex_82.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSplit
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


