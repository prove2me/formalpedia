-- Prove2me | Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriedStateLiftListingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriedStateLiftListingStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T02:07:20.531528+00:00
-- url     : https://prove2.me/theorems/d63a10a1-78a9-5989-a6fe-ecefd9c3f84e
-- title:
--   Carried State Lift Listing Statement
-- statement:
--   Definitions and structural lemmas for Carried State Lift Listing Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CarriedStateLiftListingStatement.lean

import Mathlib
import Definitions.hex_9b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriedStateLiftListing
import Mathlib
import Definitions.hex_6b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnlocalizedSaturatedState
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice
attribute [local instance] Formalism.BasicNotions.Host.cmStar


