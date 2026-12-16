-- Prove2me | Definitions.hex_77.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleWitnessPlacesEqImageStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleWitnessPlacesEqImageStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:31:10.53442+00:00
-- url     : https://prove2.me/theorems/7720f25a-cfb5-51f2-8392-ae6114b74a32
-- title:
--   Bundle Witness Places Eq Image Statement
-- statement:
--   Definitions and structural lemmas for Bundle Witness Places Eq Image Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BundleWitnessPlacesEqImageStatement.lean

import Mathlib
import Definitions.hex_0d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleWitnessPlacesEqImage
import Mathlib
import Definitions.hex_ff.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapBaseTiedSel
import Definitions.hex_79.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IsLinked
import Definitions.hex_4c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealPins3RealTOf
import Definitions.hex_9c.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealPinsRealTOf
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
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.Lev
open GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar


