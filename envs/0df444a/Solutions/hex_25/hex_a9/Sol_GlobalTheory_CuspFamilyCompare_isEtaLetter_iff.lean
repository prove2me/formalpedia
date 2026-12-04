-- Prove2me | solution 1 for GlobalTheory.CuspFamilyCompare.isEtaLetter_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:09:06.898428+00:00
-- url     : https://prove2.me/submissions/49297739-53e0-4125-91da-59b8392b2152

import Mathlib
import Definitions.hex_ff.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_PairingSsNu
import Definitions.hex_70.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MonomialNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_34.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitTorusToAbelianVarietyConst
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumArcLieBasis
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ab.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InputExistsOfMemberExists
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.L2.Pj.abelian₂ Formalism.L2.LamCM Formalism.MainNotions Formalism.BasicNotions
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CuspFamilyCompare
variable {K : Type} [Field K]
variable [NumberField K] {D₀ : Out.DegPre K}
namespace GlobalTheory.CuspFamilyCompare
theorem _root_.solution (n : ℕ) (s : ∀ Z : Over (Sp K), (Z ⟶ D₀.P.A) → Out.GtPt D₀ Z) {A₀ B : Out.PolAV (Sp (𝓞 K))}
    (x : KeyIn K) {φx : x.P.A.left ⟶ A₀.A.left} {φ₀ : D₀.P.A.left ⟶ B.A.left}
    (hx : φx ≫ A₀.A.hom = x.P.A.hom ≫ gmap K) (h₀ : IsPullback φ₀ D₀.P.A.hom B.A.hom (gmap K)) (ph : A₀.A ⟶ B.A)
    (v : epsR K ⟶ x.P.A) (w : Out.GtPt D₀ (epsR K)) :
    MonomialNorms.IsEtaLetter n s x φx φ₀ ph v w ↔
      ∃ v' : epsR K ⟶ D₀.P.A, v'.left ≫ φ₀ = v.left ≫ φx ≫ ph.left ∧ SemisimplePairingSeparation.IsDsDiv D₀ n s v' w := by
  constructor
  · rintro ⟨f, hf, hw⟩
    exact ⟨v ≫ f, by rw [Over.comp_left, Category.assoc, hf], hw⟩
  · rintro ⟨v', hv, hw⟩
    have sq : (φx ≫ ph.left) ≫ B.A.hom = x.P.A.hom ≫ gmap K := by rw [Category.assoc, Over.w, hx]
    let f : x.P.A ⟶ D₀.P.A := Over.homMk (h₀.lift _ _ sq) (h₀.lift_snd _ _ _)
    have hf : f.left ≫ φ₀ = φx ≫ ph.left := h₀.lift_fst _ _ _
    have e : v ≫ f = v' := Over.OverMorphism.ext (h₀.hom_ext (by rw [Over.comp_left, Category.assoc, hf, hv])
      (by rw [Over.w, Over.w]))
    exact ⟨f, hf, e ▸ hw⟩
end GlobalTheory.CuspFamilyCompare
