-- Prove2me | Definitions.hex_44.hex_14.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_HeckeCoefficientDegrees_DegreeHcOfGoodPresentFamily
-- name    : Development_WeilBound_HeckeVectors_HeckeDoubleCosets_HeckeCoefficientDegrees_DegreeHcOfGoodPresentFamily
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T15:58:59.28333+00:00
-- url     : https://prove2.me/theorems/44144f05-8959-5549-b0ed-1f9a3cbc8e67
-- title:
--   Degree Hc Of Good Present Family
-- statement:
--   Definitions and structural lemmas for Degree Hc Of Good Present Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/HeckeCoefficientDegrees/DegreeHcOfGoodPresentFamily.lean

import Mathlib
import Definitions.hex_5b.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianFormalDegree_VUnitInvVal
import Definitions.hex_a3.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuDegG
import Definitions.hex_de.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdCons
import Definitions.hex_12.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportInt
import Definitions.hex_d9.hex_47.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_HeckeCoefficientDegrees_NormDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped InnerProductSpace ENNReal
namespace CompanionTheory.D.Upq.Coef
section UJ
open ReciprocityTheory.ChartRestriction.DS
end UJ
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] [CompleteSpace Wp] [CompleteSpace Wq]
end CompanionTheory.D.Upq.Coef
end


