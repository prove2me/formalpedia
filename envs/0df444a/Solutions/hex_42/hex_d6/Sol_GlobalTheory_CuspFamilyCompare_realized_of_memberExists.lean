-- Prove2me | solution 1 for GlobalTheory.CuspFamilyCompare.realized_of_memberExists
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:15:37.677208+00:00
-- url     : https://prove2.me/submissions/8b465fc5-2644-4e82-a473-c9ac00a175a7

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
import Theorems.hex_ca.hex_41.Thm_GlobalTheory_CuspFamilyCompare_cuspDataOn_iff
import Theorems.hex_09.hex_6d.Thm_GlobalTheory_CuspFamilyCompare_tied_of_hasMember
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
variable {D : D7} {T : Core D} {j : ℕ}
variable {n' : ℕ} {La c₁ : ℝ} {Wp : ValuationSubring ℂ} {Y : Model (T.Q.Xo j) T.Q.c (T.Q.c.V Wp).subtype}
  {σ : T.Q.c.F →+* ℂ} {k : (T.U j σ).Comp} {x : ((T.U j σ).X k).dom} {ξ : Fin D.R.r → D.host.E}
  {ν : ((T.U j σ).X k).Ψ → ℝ} {lam : Fin (D.R.r - 2) → Fin D.R.r → D.host.E}
theorem solution (h1 : Out.Laws) (h2 : Out.Laws2)
    (h : ∀ (D : D7) (T : Core D) (j : ℕ), SemisimplePairingSeparation.MemberExists T j) : MonomialNorms.ExistsMemberOfCuspData := by
  intro D T j hT hj Wp Y hY σ hσ k Xx hX n' La c₁ ξ x ν lam la P hP hχ hg hne hc
  exact tied_of_hasMember h1 h2 (hT.unf j hj σ hσ)
    (h D T j hT hj Wp Y hY σ k n' La c₁ ξ x ν lam (cuspDataOn_iff.2 ⟨hσ, Xx, hX, hg, hc, la, P, hP, hχ, hne⟩))
