-- Prove2me | Definitions.hex_62.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideRationalHeckeDataStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideRationalHeckeDataStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T11:06:59.993187+00:00
-- url     : https://prove2.me/theorems/621c6cd1-a8ae-5887-8315-7c9539e99109
-- title:
--   Side Rational Hecke Data Statement
-- statement:
--   Definitions and structural lemmas for Side Rational Hecke Data Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideRationalHeckeDataStatement.lean

import Mathlib
import Definitions.hex_67.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideRationalHeckeData
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial


