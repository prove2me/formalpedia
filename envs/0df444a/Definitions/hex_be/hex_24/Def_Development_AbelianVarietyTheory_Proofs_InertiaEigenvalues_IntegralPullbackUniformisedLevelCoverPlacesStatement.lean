-- Prove2me | Definitions.hex_be.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralPullbackUniformisedLevelCoverPlacesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralPullbackUniformisedLevelCoverPlacesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T15:19:49.660482+00:00
-- url     : https://prove2.me/theorems/be248a27-93ed-5ae8-a76e-2e37a275c0f1
-- title:
--   Integral Pullback Uniformised Level Cover Places Statement
-- statement:
--   Definitions and structural lemmas for Integral Pullback Uniformised Level Cover Places Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralPullbackUniformisedLevelCoverPlacesStatement.lean

import Mathlib
import Definitions.hex_2c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralPullbackUniformisedLevelCoverPlaces
import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.Member GlobalTheory.CompRat GlobalTheory.FinalJoin
open scoped TensorProduct Matrix


