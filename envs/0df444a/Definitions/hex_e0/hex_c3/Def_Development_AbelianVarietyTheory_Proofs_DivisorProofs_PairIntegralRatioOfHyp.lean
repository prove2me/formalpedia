-- Prove2me | Definitions.hex_e0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairIntegralRatioOfHyp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairIntegralRatioOfHyp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:22:07.928927+00:00
-- url     : https://prove2.me/theorems/e0c35bbc-0edd-55bb-98f6-9ead09a3bab0
-- title:
--   Pair Integral Ratio Of Hyp
-- statement:
--   Definitions and structural lemmas for Pair Integral Ratio Of Hyp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairIntegralRatioOfHyp.lean

import Mathlib
import Definitions.hex_d9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDlNonneg
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizes
import Definitions.hex_17.hex_2e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_ImportsAlt
import Definitions.hex_7d.hex_be.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_LossOne
import Definitions.hex_b0.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_ExpLoss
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open GlobalTheory.SumSize.TopInt
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


