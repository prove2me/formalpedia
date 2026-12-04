-- Prove2me | Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T18:50:58.214742+00:00
-- url     : https://prove2.me/theorems/5644a715-75fc-510c-b059-ac885dcb01d5
-- title:
--   Integrable Csmul
-- statement:
--   Definitions and structural lemmas for Integrable Csmul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegrableCsmul.lean

import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_af.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothWordsAll
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_c9.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellZetaMinors
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_da.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDomainMeasurable
import Definitions.hex_f7.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLevelMinors
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JacquetRaisingOperator
import Theorems.hex_14.hex_3b.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_ck
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_a9.hex_84.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_clm
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4
import Theorems.hex_04.hex_a8.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_clm
import Theorems.hex_9e.hex_35.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_clm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBG
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF Formalism.FourierDecayAlt.P.B4 Formalism.FourierDecayAlt.P.ChartIntegralLocal Formalism.FourierDecayAlt.P.SmoothnessOnGoodSet
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section right
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
def pR (ξ : Mt k r × Mt k r) : SS k r := ((Matrix.of.symm 1, Matrix.of.symm 1), ξ)
def InR (Bs : RealPlaceData k r Wp Wq) (ξ : Mt k r × Mt k r) : Prop :=
  (Matrix.of ξ.1 : Mat k r) ∈ UWset k r Bs.z' ∧ (Matrix.of ξ.2 : Mat k r) ∈ Nset k r
section zeroNear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end zeroNear
section ck
variable [FiniteDimensional ℂ Wp]
end ck
section words
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end words
section clm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end clm
section rhoAA
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end rhoAA
end right
end Formalism.FourierDecayAlt.P.PBG


