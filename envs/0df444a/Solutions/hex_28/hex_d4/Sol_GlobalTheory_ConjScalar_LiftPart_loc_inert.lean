-- Prove2me | solution 1 for GlobalTheory.ConjScalar.LiftPart.loc_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:34.702315+00:00
-- url     : https://prove2.me/submissions/91c6f8be-bd2a-4ad4-9c90-56379b8f6e0f

import Mathlib
import Definitions.hex_9d.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ConjScalarThm
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_91.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFormEigenMemSinglePartStatement
import Definitions.hex_a7.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateThetaLiftMatchedHeckeCombinationStatement
import Definitions.hex_61.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateSplittingUnramifiedHyperspecialFixStatement
import Definitions.hex_f2.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalThetaCorrespondenceInertPlaceOfHoweStatement
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Definitions.hex_51.hex_8f.Def_Formalism_LocalToGlobal_JointCharacters_LocEMulLocE
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolution
import Definitions.hex_20.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateDatumLiftJointEigenspaceIntoOnePart
import Theorems.hex_a6.hex_cb.Thm_GlobalTheory_ConjScalar_LiftPart_hkF_evC
import Theorems.hex_8c.hex_cf.Thm_P2M_GlobalTheory_ConjScalar_LiftPart_dualC_dualC__ff11d33c2ac8
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_17.hex_50.Thm_GlobalTheory_SphLabelOps_SameDC_symm
import Theorems.hex_25.hex_90.Thm_GlobalTheory_T_sphericalThetaCorrespondence_inertPlace_of_howe
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjScalar GlobalTheory.ConjScalar.LiftPart
open GlobalTheory.Hk3
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m} {Ks : Type} [Field Ks]
  [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) {c : CoefA (Vc D i)}
  {H : HMod (Bridge.Gf (Vc D i) → c.W)} (th : H.H →ₗ[ℂ] (R.HW i σ).H) (μ' η' : (AE D)ˣ →* Circle)
  (ω : GA D (Vc D i) × GA D (Wc D i) →* Module.End ℂ (WO (Vc D i) (Wc D i) → ℂ)) (P : Pl D.host.E)
  (a : Pl D.host.E → List ℤ → ℂ)
set_option maxHeartbeats 2000000
namespace GlobalTheory.ConjScalar.LiftPart
theorem _root_.solution (hHowe : HoweUnram) (hW : IsWeilDatumO R.ψ (Vc D i) (Wc D i) μ' (μ' * η'⁻¹) ω) (hP : Good R A.μ0 P)
    (hvac : VacFix R.ψ ω P) (hc : Formalism.DivisionValues.conjPl P = P)
    (step : ∀ cV cW, Match R.ψ ω P (dualC cV) cW → ∀ y y' : H.H, H.e y' = hkF (Vc D i) P cV (H.e y) →
      (R.HW i σ).e (th y') = postOn (R.MW i σ) (hk (Wc D i) P cW) ((R.HW i σ).e (th y))) (d : List ℤ) :
    ∃ z : ℂ, ∀ u : H.H, EigF R i a (H.e u) →
      postOn (R.MW i σ) (hk (Wc D i) P (Finsupp.single d 1)) ((R.HW i σ).e (th u)) = z • (R.HW i σ).e (th u) := by
  have hsc := GlobalTheory.T.sphericalThetaCorrespondence_inertPlace_of_howe hHowe R.ψ (Vc D i) (Wc D i) μ' (μ' * η'⁻¹) ω P hW hc hvac
  have hcorr := hsc.2.1
  obtain ⟨cS, hM⟩ := hcorr (Finsupp.single d 1)
  refine ⟨evC (Vc D i) P (a P) (dualC cS), fun u hu => ?_⟩
  have hM' : Match R.ψ ω P (dualC (dualC cS)) (Finsupp.single d 1) := by rwa [dualC_dualC']
  have hy : H.e (evC (Vc D i) P (a P) (dualC cS) • u) = hkF (Vc D i) P (dualC cS) (H.e u) := by
    rw [map_smul, hkF_evC (Vc D i) P (a P) (H.e u) (fun d' hd' => hu P d' hP (Or.inr ⟨hc, hd'⟩))]
  have := step (dualC cS) (Finsupp.single d 1) hM' u _ hy
  rw [map_smul, map_smul] at this
  exact this.symm
end GlobalTheory.ConjScalar.LiftPart
