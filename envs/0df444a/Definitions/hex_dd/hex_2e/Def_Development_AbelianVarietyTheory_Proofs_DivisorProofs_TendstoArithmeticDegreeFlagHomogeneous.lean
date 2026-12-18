-- Prove2me | Definitions.hex_dd.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoArithmeticDegreeFlagHomogeneous
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoArithmeticDegreeFlagHomogeneous
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T08:50:54.289202+00:00
-- url     : https://prove2.me/theorems/dd2e2781-e260-5674-968b-bb26c0c390dc
-- title:
--   Tendsto Arithmetic Degree Flag Homogeneous
-- statement:
--   Definitions and structural lemmas for Tendsto Arithmetic Degree Flag Homogeneous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoArithmeticDegreeFlagHomogeneous.lean

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_fe.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeAndArithmeticCompatibilityStatement
import Definitions.hex_00.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMixedLinearRootStatement
import Definitions.hex_3d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousMemSpanLinearRootsStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGreenPotentialWeightStatement
import Definitions.hex_b5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothBoundaryPotentialStatement
import Definitions.hex_42.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralConstantFlagDegreeStatement
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoMixedIntegralBoundaryStatement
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
set_option autoImplicit false
namespace GlobalTheory.FlatLimit
open Filter Topology MvPolynomial
end GlobalTheory.FlatLimit


