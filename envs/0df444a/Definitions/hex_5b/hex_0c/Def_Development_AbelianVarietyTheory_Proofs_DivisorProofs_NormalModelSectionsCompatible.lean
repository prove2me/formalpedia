-- Prove2me | Definitions.hex_5b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelSectionsCompatible
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelSectionsCompatible
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-17T23:50:52.308149+00:00
-- url     : https://prove2.me/theorems/5b0c7566-a492-59b4-95be-dbf15f20014e
-- title:
--   Normal Model Sections Compatible
-- statement:
--   Definitions and structural lemmas for Normal Model Sections Compatible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalModelSectionsCompatible.lean

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRingOver
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiMapMemLocalSpan
import Definitions.hex_21.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubmoduleMembershipLocalStatement
import Definitions.hex_2c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoherentSubmoduleSectionsAffineStatement
import Definitions.hex_81.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLatticeLocalBasisStatement
import Definitions.hex_8b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoherentSubmodulesGlueFiniteStatement
import Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendedLatticesFamilyStatement
import Definitions.hex_f2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendedLatticeFiniteProjectiveStatement
import Definitions.hex_9f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeNonzeroInFunctionFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published GlobalTheory.GroupBplus GlobalTheory.BplusDescent GlobalTheory.LatGlue
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (resG)
namespace GlobalTheory.LatGlue
end GlobalTheory.LatGlue


