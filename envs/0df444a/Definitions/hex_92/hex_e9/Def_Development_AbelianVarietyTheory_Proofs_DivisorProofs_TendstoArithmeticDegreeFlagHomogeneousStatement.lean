-- Prove2me | Definitions.hex_92.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoArithmeticDegreeFlagHomogeneousStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoArithmeticDegreeFlagHomogeneousStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T08:53:58.127122+00:00
-- url     : https://prove2.me/theorems/92e981ad-4c01-5ae8-a026-bef9026a0d5a
-- title:
--   Tendsto Arithmetic Degree Flag Homogeneous Statement
-- statement:
--   Definitions and structural lemmas for Tendsto Arithmetic Degree Flag Homogeneous Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoArithmeticDegreeFlagHomogeneousStatement.lean

import Mathlib
import Definitions.hex_dd.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoArithmeticDegreeFlagHomogeneous
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical


