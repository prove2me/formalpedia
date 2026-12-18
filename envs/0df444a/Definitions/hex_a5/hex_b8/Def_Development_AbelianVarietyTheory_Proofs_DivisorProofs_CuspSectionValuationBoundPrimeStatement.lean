-- Prove2me | Definitions.hex_a5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspSectionValuationBoundPrimeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspSectionValuationBoundPrimeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T01:02:44.744486+00:00
-- url     : https://prove2.me/theorems/a5b8d7f6-8318-5e87-8276-28a4c5a091e4
-- title:
--   Cusp Section Valuation Bound Prime Statement
-- statement:
--   Definitions and structural lemmas for Cusp Section Valuation Bound Prime Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspSectionValuationBoundPrimeStatement.lean

import Mathlib
import Definitions.hex_29.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspSectionValuationBoundPrime
import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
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
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal


