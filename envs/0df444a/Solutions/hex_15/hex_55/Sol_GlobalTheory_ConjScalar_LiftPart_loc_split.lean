-- Prove2me | solution 1 for GlobalTheory.ConjScalar.LiftPart.loc_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T05:40:53.005024+00:00
-- url     : https://prove2.me/submissions/4ad10b41-986b-4640-8186-3cefd87a989d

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
import Theorems.hex_52.hex_85.Thm_GlobalTheory_ConjScalar_LiftPart_hk_splitC
import Theorems.hex_61.hex_da.Thm_GlobalTheory_ConjScalar_LiftPart_postOn_sum
import Theorems.hex_bd.hex_76.Thm_P2M_GlobalTheory_ConjScalar_LiftPart_tri_solve__9c719c9cd2a2
import Theorems.hex_b0.hex_35.Thm_GlobalTheory_ConjScalar_LiftPart_exists_split_data
import Theorems.hex_27.hex_0e.Thm_GlobalTheory_ConjScalar_LiftPart_diag_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_77.hex_fc.Thm_GlobalTheory_FockBasisMatrix_diag_ne_zero
import Theorems.hex_a9.hex_34.Thm_GlobalTheory_Hk3_SplitMatch_match_split
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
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
theorem _root_.solution (hW : IsWeilDatumO R.ψ (Vc D i) (Wc D i) μ' (μ' * η'⁻¹) ω) (hP : Good R A.μ0 P)
    (hu1 : UnrPl P μ') (hu2 : UnrPl P (μ' * η'⁻¹)) (hc : Formalism.DivisionValues.conjPl P ≠ P)
    (step : ∀ cV cW, Match R.ψ ω P (dualC cV) cW → ∀ y y' : H.H, H.e y' = hkF (Vc D i) P cV (H.e y) →
      (R.HW i σ).e (th y') = postOn (R.MW i σ) (hk (Wc D i) P cW) ((R.HW i σ).e (th y))) (d : List ℤ)
    (hd : RelLab (Wc D i) P d) :
    ∃ z : ℂ, ∀ u : H.H, EigF R i a (H.e u) →
      postOn (R.MW i σ) (hk (Wc D i) P (Finsupp.single d 1)) ((R.HW i σ).e (th u)) = z • (R.HW i σ).e (th u) := by
  have hd' : ∃ k, k ≤ (Wc D i).rank ∧ d = splitLab (Wc D i).rank k := by
    rcases hd with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h hc
  obtain ⟨k, hkr, rfl⟩ := hd'
  have hdat := exists_split_data hc
  obtain ⟨e, ϖ, x, he, h1, h2, hx⟩ := hdat
  have hrk : (Vc D i).rank = (Wc D i).rank + D.R.t := by
    rw [D.sp.V_rank _ (Nat.le_add_left _ _) i.2, rank_Wc]; rfl
  have hms0 := GlobalTheory.Hk3.SplitMatch.match_split R.ψ (Vc D i) (Wc D i) μ' (μ' * η'⁻¹) ω P hW hc hu1 hu2
  have hms := (hms0.2 e ϖ x D.R.t he h1 h2 hx).2 hrk
  have htri := tri_solve' (X := MMap (R.MW i σ)) (Wc D i).rank
    (fun k j => (Ideal.absNorm P.asIdeal : ℂ) ^ (((Wc D i).rank - j) * (k - j)) *
      (Formalism.L2.Col.gaussBin (Ideal.absNorm P.asIdeal) D.R.t (k - j) : ℂ) *
      ((((μ' * η'⁻¹) x : Circle) : ℂ) * (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ) ^ (Wc D i).rank)⁻¹ ^ k *
      (((μ' x : Circle) : ℂ) * (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ) ^ (Vc D i).rank) ^ j)
    (fun k => a P (splitLab (Vc D i).rank k))
    (fun k => diag_ne_zero P μ' (μ' * η'⁻¹) x (Vc D i).rank (Wc D i).rank D.R.t k)
  obtain ⟨β, hβ⟩ := htri
  refine ⟨β k, fun u hu => hβ ((R.HW i σ).e (th u))
    (fun j => postOn (R.MW i σ) (hk (Wc D i) P (Finsupp.single (splitLab (Wc D i).rank j) 1)) ((R.HW i σ).e (th u)))
    (fun k' hk' => ?_) k hkr⟩
  have hy : H.e (a P (splitLab (Vc D i).rank k') • u) =
      hkF (Vc D i) P (Finsupp.single (splitLab (Vc D i).rank k') 1) (H.e u) := by
    rw [map_smul, hu P _ hP (Or.inl ⟨hc, k', by omega, rfl⟩)]
  have := step _ _ (hms k' (by omega)) u _ hy
  rw [map_smul, map_smul, hk_splitC, postOn_sum] at this
  exact this
end GlobalTheory.ConjScalar.LiftPart
