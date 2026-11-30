-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.minor_norm_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:33:29.357136+00:00
-- url     : https://prove2.me/submissions/b81f6ace-c0e1-430f-bcd1-9f315edab48a

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_69.hex_85.Thm_Formalism_MainNotions_KappaEndpoints_discriminant_eq_minor_norm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (large₂ : SizeData₂ D) (X : TermTie D)
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (h3 : LatticeIndexAndWeightTheory.LatticeIndicesFiniteBound D X) {u : D.what₂.Word} (hT : LatticeIndexAndWeightTheory.TieOK X u) (t : D.s.Term u u) (hG : LatticeIndexAndWeightTheory.IsInertiaCyclotomicGeneratorElement t) :
    0 < k2Del D (LatticeIndexAndWeightTheory.jOf X t) (k2lab X t) := by
  obtain ⟨hb, hg, hi, h⟩ := h3 u hT t hG
  rw [discriminant_eq_minor_norm] at h
  have hb' : (0 : ℝ) < (LatticeIndexAndWeightTheory.b1T X t : ℝ) ^ 2 := by positivity
  have h1 : (0 : ℝ) < (LatticeIndexAndWeightTheory.gT X t : ℝ) * (LatticeIndexAndWeightTheory.iT X t : ℝ) ^ 2 := by positivity
  have h2 := lt_of_lt_of_le h1 h
  by_contra hn
  have : k2Del D (LatticeIndexAndWeightTheory.jOf X t) (k2lab X t) / (LatticeIndexAndWeightTheory.b1T X t : ℝ) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hb'.le
  linarith
end Formalism.MainNotions.KappaEndpoints
