-- Prove2me | Definitions.hex_2c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoherentSubmoduleSectionsAffineStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoherentSubmoduleSectionsAffineStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-17T22:56:15.782253+00:00
-- url     : https://prove2.me/theorems/2c66389d-4011-5dc2-ad5e-999f685dfbbe
-- title:
--   Coherent Submodule Sections Affine Statement
-- statement:
--   Definitions and structural lemmas for Coherent Submodule Sections Affine Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoherentSubmoduleSectionsAffineStatement.lean

import Mathlib
import Definitions.hex_64.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoherentSubmoduleSectionsAffine
import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRingOver
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiMapMemLocalSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published GlobalTheory.GroupBplus GlobalTheory.BplusDescent GlobalTheory.LatGlue
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (resG)


