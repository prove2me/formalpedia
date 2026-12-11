-- Prove2me | Definitions.hex_5a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepPointPulledDualVectorMemLocalBaseLatticeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepPointPulledDualVectorMemLocalBaseLatticeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:53:14.668844+00:00
-- url     : https://prove2.me/theorems/5a84d179-cdf4-5861-bf84-e6649d676e5f
-- title:
--   Step Point Pulled Dual Vector Mem Local Base Lattice Statement
-- statement:
--   Definitions and structural lemmas for Step Point Pulled Dual Vector Mem Local Base Lattice Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StepPointPulledDualVectorMemLocalBaseLatticeStatement.lean

import Mathlib
import Definitions.hex_3b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepPointPulledDualVectorMemLocalBaseLattice
import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Formalism.UG (bc prV)
open Matrix Formalism.UG Formalism.L2.PairingIndexBounds.F Formalism.L2.Forms Formalism.MainNotions.G.KAat
open scoped TensorProduct


