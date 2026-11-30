-- Prove2me | Definitions.hex_a1.hex_3b.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NormDecompositionCondOfJetConsequence
-- name    : Formalism_SharpRestriction_Divisibility_AdmissibleRank_NormDecompositionCondOfJetConsequence
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T21:14:32.7164+00:00
-- url     : https://prove2.me/theorems/a13bbe33-f52b-5832-8fa3-8318600cf750
-- title:
--   Norm Decomposition Cond Of Jet Consequence
-- statement:
--   Definitions and structural lemmas for Norm Decomposition Cond Of Jet Consequence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/NormDecompositionCondOfJetConsequence.lean

import Mathlib
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_d1.hex_c2.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Theorems.hex_2a.hex_13.Thm_Formalism_MainNotions_DIV_CutKapD_kappa_degree_bound_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions
namespace Conj
open Formalism.BasicNotions.DV NumberField IsDedekindDomain
end Conj
section C2
open Formalism.BasicNotions.DV
variable {D : D7}
end C2
section C2deg
open Formalism.BasicNotions.DV
variable {D : D7}
end C2deg
section secondOrderBound
variable {eps : ℝ} (Fm : FamP eps)
  (XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LiftErrorLocal.Loc (Fm.D x i) (Fm.ex x hx i).nch)
noncomputable abbrev weightDegreeConstant : ℝ := CutKapD.kappa_degree_bound_holds.choose
end secondOrderBound
end Formalism.MainNotions.DIV
end


