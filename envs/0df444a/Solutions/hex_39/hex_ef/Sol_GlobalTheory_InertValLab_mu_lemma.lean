-- Prove2me | solution 1 for GlobalTheory.InertValLab.mu_lemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:21:21.908904+00:00
-- url     : https://prove2.me/submissions/3d64731e-8c90-4e2b-9852-700f355607f0

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_56.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatchedSphericalPairsCommuteCompositeLiftStatement
import Definitions.hex_15.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLabelThetaLiftSpaceIffDualStatement
import Definitions.hex_7e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertHeckeOperatorsRowsRationalSelfAdjointLabelsStatement
import Definitions.hex_36.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalDoubleCosetLabelIffDecreasingStatement
import Definitions.hex_62.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualAntitoneListIffInertPrimeHeckeExponents
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreClausesOfWeakCharacterisation
import Definitions.hex_58.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperatorsStatement
import Definitions.hex_76.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertValuesIffInertLabelsCarriedEigensystems
import Theorems.hex_26.hex_d0.Thm_GlobalTheory_InertValLab_labs
import Theorems.hex_10.hex_ee.Thm_GlobalTheory_InertValLab_tie2
import Theorems.hex_00.hex_71.Thm_GlobalTheory_InertValLab_zer_lemma
import Theorems.hex_06.hex_19.Thm_GlobalTheory_InertValLab_opv_lemma
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
noncomputable section
open GlobalTheory GlobalTheory.InertValLab
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 4000000
namespace GlobalTheory.InertValLab
theorem _root_.solution (R : RealDat3 D A3 Ks) (F : Face3 D A3) (hCore : Core R.toRealDat F.lv2) (hIn : R.IsInert)
    (hAll : R.AllPlaces) (hX : Pl D.host.E → (List ℤ →₀ ℂ) → Module.End ℂ (R.HX A3.A.μ0).H)
    (hXops : GlobalTheory.Hk3.IsOpsX R.toRealDat A3.A.μ0 hX) (heInj : Function.Injective (R.HX A3.A.μ0).e)
    (Q : A3.okI A3.A.μ0) (hTS : TwoSided R.toRealDat A3.A.μ0 (R.plI Q.1))
    (q : A3.fam3.base3.Ix) (e : Pl D.host.E → List ℤ → ℂ) (v : (R.HX A3.A.μ0).H) (hv0 : v ≠ 0)
    (hvs : v ∈ Submodule.span ℂ (R.jX A3.A.μ0 '' ((A3.rowI A3.A.μ0).inertTypeEigenspaceSum q.1 : Set (A3.A.fam.R A3.A.μ0).S.Forms)))
    (hvE : ∀ cX c0, GlobalTheory.Hk3.MatchE R.toRealDat A3.A.μ0 (R.plI Q.1) cX c0 →
        hX (R.plI Q.1) cX v = GlobalTheory.Hk3.evC (Yc D 0) (R.plI Q.1) (fun d => e (R.plI Q.1) (dualLab d)) c0 • v)
    (d' : List ℤ) : hX (R.plI Q.1) (Finsupp.single d' 1) v = muQ Q q d' • v := by
  unfold muQ
  split_ifs with h
  · obtain ⟨c0', hM'⟩ := hTS.1.1 (Finsupp.single d' 1)
    have h3 := hvE _ _ hM'
    rw [h3]
    congr 1
    refine opv_lemma R F hCore hIn hAll hX hXops q Q h.choose h.choose_spec.1 v hvs _ ?_ hv0
    rw [← h.choose_spec.2]; exact h3
  · rw [zero_smul]
    exact zer_lemma R hX hXops heInj _ (tie2 R hIn hAll Q).1 d'
      (fun hl => h (labs _ _ _ hl (tie2 R hIn hAll Q).2)) v
end GlobalTheory.InertValLab
