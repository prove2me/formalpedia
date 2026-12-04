-- Prove2me | solution 1 for GlobalTheory.TraceLattice.twistTrivial_of_runPin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:43:52.857429+00:00
-- url     : https://prove2.me/submissions/e9264eb8-917c-46fe-bddd-b82304185fdb

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_29.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistTrivialOnRational
import Definitions.hex_25.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDetOfMemSt
import Definitions.hex_3a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightOnDatum
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_fc.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_OrientationExclusive
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_d2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeafDataOfOnTieOfIntegral
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_4a.hex_7c.Thm_GlobalTheory_Member_isDetRoot_laws
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TraceLattice
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling
open Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FormTies GlobalTheory.OnTies
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {T : Full D} [Algebra T.J.Q.c.F D.what₂.LL]
variable {R : RealDat D A T.J.Q.c.F} {ι : Fin D.R.m}
namespace GlobalTheory.TraceLattice
theorem _root_.solution (hT : LawsFull T) {n : ℕ} {v : HeightOneSpectrum (𝓞 D.what₂.LL)} {p : ℕ}
    (hR : RunPin R ι n v p) : TwistTrivialOnRational T ((ι : ℕ) + 1) := by
  obtain ⟨-, -, -, χ, hχ, hx⟩ := hR
  unfold TwistTrivialOnRational
  rw [hT.p.spaceW _ (inR_succ ι) _ T.toCore.good_σ₀]
  intro γ hγ
  obtain ⟨a, ha⟩ := (GlobalTheory.Member.isDetRoot_laws D (Wc D ι)).2.2.1 γ hγ
  exact Units.ext ((hx γ _ ha).trans (by rw [hχ.1.2]; rfl))
end GlobalTheory.TraceLattice
