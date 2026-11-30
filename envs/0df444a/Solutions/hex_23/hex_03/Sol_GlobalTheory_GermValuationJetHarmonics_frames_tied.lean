-- Prove2me | solution 1 for GlobalTheory.GermValuationJetHarmonics.frames_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:51:30.56127+00:00
-- url     : https://prove2.me/submissions/0e5d2e5e-a54e-45bb-a402-63cea98e06b5

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_76.hex_53.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RawChartFormalBiextensionBaseChange
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Definitions.hex_ab.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicValueCopiesGaugeIndependent
import Definitions.hex_84.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumSupportRename
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicValueGermsIndependentOfChart
import Definitions.hex_2f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicValueConnectionIntegralChart
import Theorems.hex_f4.hex_32.Thm_GlobalTheory_GermValuationJetHarmonics_val_prim_mul
import Theorems.hex_dd.hex_87.Thm_GlobalTheory_GermValuationJetHarmonics_cube_subst
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_0e.hex_7e.Thm_Formalism_L2_Pj_isChart_iff
import Theorems.hex_ee.hex_b8.Thm_GlobalTheory_RawChartGermBC_map_psIn
import Theorems.hex_4a.hex_31.Thm_GlobalTheory_RawChartGermBC_spMap_comp_eq
import Theorems.hex_a6.hex_6e.Thm_GlobalTheory_RawFrameBC_spMap_comp_eq
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_8b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_jetSubstP_comp_jetBC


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.GermValuationJetHarmonics
open GlobalTheory.ChartPush
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
namespace GlobalTheory.GermValuationJetHarmonics
theorem _root_.solution {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io} (C : IntegralChartA3 Xo c T io y) (m : ℕ)
    {Z : Scheme.{0}} (r : Z ⟶ Sp (Jet T.Fr (Fin 1 × Fin (chD C.ch)) m)) :
    letI := io.toAlgebra
    ∃ p : Z ⟶ C.I.t'.G.left, p ≫ C.I.t'.G.hom = r ≫ spMap (algebraMap T.Fr _) ∧ p ≫ C.I.m1.φ = r ≫ (C.ch.x m).left ∧
      p ≫ C.I.m2.φ = (r ≫ spMap (jetCoef (algebraMap T.V T.Fr) _ m)) ≫ (C.xT m).left ∧
      ∀ (z : Z) J₁ J₂ J', Good Xo.univ.t.PP.L z J₁ → Good C.I.G.PP.L z J₂ → Good C.I.t'.PP.L z J' →
        ∃ A, val (eL y.1 C.ch.d C.ch.x C.ch.B.A.act C.ch.e C.ch.wP m) r z J₁ = om C.I.w1 z J₁ J' p * A ∧
          val (eLG C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.actT C.eT C.wPT m)
            (r ≫ spMap (jetCoef (algebraMap T.V T.Fr) _ m)) z J₂ = om C.I.w2 z J₂ J' p * A := by
  letI := io.toAlgebra
  obtain ⟨⟨-, hact, -⟩, x', hx₂, hx₁, ⟨e', he'⟩, wP', -, ⟨u₂, cu₂, mu₂⟩, u₁, cu₁, mu₁⟩ := C.gen
  obtain ⟨-, ⟨c₂, cc₂, mc₂⟩, c₁, cc₁, mc₁⟩ := he' m
  have hc := (isChart_iff y.1 _ _ _ _ _).1 C.ch.chart
  have p₁ : (r ≫ (x' m).left) ≫ C.I.m1.φ = r ≫ (C.ch.x m).left :=
    (Category.assoc _ _ _).trans (congrArg (r ≫ ·) (hx₁ m))
  have p₂ : (r ≫ (x' m).left) ≫ C.I.m2.φ = (r ≫ spMap (jetCoef (algebraMap T.V T.Fr) _ m)) ≫ (C.xT m).left :=
    (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) (hx₂ m)).trans (Category.assoc _ _ _).symm)
  refine ⟨r ≫ (x' m).left, ?_, p₁, p₂, fun z J₁ J₂ J' h₁ h₂ h' => ?_⟩
  · exact (Category.assoc _ _ _).trans (congrArg (r ≫ ·) ((Over.w (x' m)).trans (Category.comp_id _)))
  have hs := fun I => (Category.assoc r _ _).trans ((congrArg (r ≫ ·) (cube_subst C.I.m1 hc hx₁ m I)).trans
    (Category.assoc _ _ _).symm)
  have k₁ := val_prim_mul mc₁ mu₁ _ _ hs z h₁ h'
  have k₂ := val_prim_mul mc₂ mu₂ _ _ hs z h₂ h'
  refine ⟨_, Eq.trans ?_ k₁, Eq.trans ?_ k₂⟩
  · refine (val_mul h₁ _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
    · refine (val_pull h₁ _ _ _).trans (Eq.trans ?_ ((val_corr h₁ cu₁ _).trans (val_pull h₁ _ _ _)).symm)
      exact congrArg (fun q => val C.ch.wP q z J₁) p₁.symm
    · exact (val_pull h₁ _ _ _).trans (val_corr h₁ cc₁ _).symm
  · refine (val_mul h₂ _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
    · refine (val_pull h₂ _ _ _).trans (Eq.trans ?_ ((val_corr h₂ cu₂ _).trans (val_pull h₂ _ _ _)).symm)
      exact congrArg (fun q => val C.wPT q z J₂) p₂.symm
    · refine (val_pull h₂ _ _ _).trans (Eq.trans ?_ ((val_corr h₂ cc₂ _).trans (val_pull h₂ _ _ _)).symm)
      refine congrArg (fun q => val (L := C.I.G.PP.L) (φ := cφG C.I.G ![jptG C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT m (0 : Fin 2),
        jptG C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT m (1 : Fin 2)]) (ε := cε 2) (C.eT m) q z J₂) ?_
      refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (r ≫ ·) ?_) (Category.assoc _ _ _).symm)
      have e : (fun p : Fin 2 × Fin (chD C.ch) => (![fun j => MvPolynomial.X ((0 : Fin 1), j),
          fun j => psIn (chD C.ch) m ![0] (C.ch.B.A.act H.w0 j)] :
            Fin 2 → Fin (chD C.ch) → MvPolynomial (Fin 1 × Fin (chD C.ch)) T.Fr) p.1 p.2) =
          fun p => MvPolynomial.map (algebraMap T.V T.Fr) ((![fun j => MvPolynomial.X ((0 : Fin 1), j),
          fun j => psIn (chD C.ch) m ![0] (C.actT H.w0 j)] :
            Fin 2 → Fin (chD C.ch) → MvPolynomial (Fin 1 × Fin (chD C.ch)) T.V) p.1 p.2) := by
        funext ⟨i, j⟩
        fin_cases i
        · exact (MvPolynomial.map_X _ _).symm
        · exact (congrArg (psIn (chD C.ch) m ![0]) (hact H.w0 j)).trans (RawChartGermBC.map_psIn _ _ m _ _).symm
      refine (RawChartGermBC.spMap_comp_eq _ _ _ _ ?_).symm
      refine Eq.trans ?_ (PullbackSections.jetSubstP_comp_jetBC (algebraMap T.V T.Fr) m _)
      rw [← e]
      rfl
end GlobalTheory.GermValuationJetHarmonics
