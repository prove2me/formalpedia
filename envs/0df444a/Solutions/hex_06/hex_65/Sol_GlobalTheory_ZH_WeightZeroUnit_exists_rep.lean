-- Prove2me | solution 1 for GlobalTheory.ZH.WeightZeroUnit.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:24:44.615825+00:00
-- url     : https://prove2.me/submissions/c306c2a7-9ded-4ec8-be7d-731be1b0d0ec

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_06.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitValue
import Definitions.hex_1d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSpaceValuesIntegralTorsionBoundShortestVecStatement
import Definitions.hex_2d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRatLog
import Definitions.hex_0c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusPoint
import Definitions.hex_1e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsCombTranslatesOfNuGe
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_2d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsThirdToSixthOfLaws
import Definitions.hex_b4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TwistingStatementsOfLaws
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_76.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfCoord
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_a2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtOrigin
import Definitions.hex_12.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPrimGenerator
import Definitions.hex_65.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsWeightZeroSectionUnitIntegralTorsionPoint
import Theorems.hex_64.hex_4d.Thm_GlobalTheory_ZH_WeightZeroUnit_level_pos
import Theorems.hex_a8.hex_d2.Thm_GlobalTheory_ZH_WeightZeroUnit_charZero
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_63.hex_ee.Thm_GlobalTheory_TorusExt_equiv_qkShift
import Theorems.hex_62.hex_1b.Thm_GlobalTheory_UU_SecMod_eq_zero_iff
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ZH GlobalTheory.UT
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.WeightZeroUnit
open GlobalTheory.ZH.SecValue
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {ρ : S.Real} {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} {u : ρ.UTest p y₀}
namespace GlobalTheory.ZH.WeightZeroUnit
theorem _root_.solution (hU : UTorsSt) (l : u.Lab) (g : u.Geom) {a : S.Gam} (ha : a ∈ l.yy.ker) :
    ∃ q : QkPt u.D.toPre (PadicAlgCl p) (S.r * S.N), q.y = 0 ∧
      QkToAkU u.U.toUnifPre (PadicAlgCl p) (S.r * S.N) q (g.pt a) := by
  have := charZero u
  obtain ⟨f, h1, h2, h3, -⟩ := hU u.V u.complete u.A u.G u.D u.U (PadicAlgCl p) (S.r * S.N) (level_pos S)
  obtain ⟨q, hq⟩ := h2 (g.pt a) (g.fr_tors a).1
  have e := l.yy_eq a q (g.pt a) ((h1 _ _).2 hq.symm) (g.pt_over a)
  rw [AddMonoidHom.mem_ker.1 ha] at e
  obtain ⟨z, hz⟩ := (QuotientAddGroup.eq_zero_iff _).1 e.symm
  refine ⟨TorusExt.qkShift u.D.tau_bimult q (-z), ?_,
    (h1 _ _).2 (hq.symm.trans ((h3 _ _).2 (TorusExt.equiv_qkShift u.D.tau_bimult q (-z))))⟩
  show q.y + (S.r * S.N) • (-z) = 0
  rw [← hz, smul_neg]
  exact add_neg_cancel _
end GlobalTheory.ZH.WeightZeroUnit
