-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.tj_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:08:01.446978+00:00
-- url     : https://prove2.me/submissions/cd5ed6dc-56dc-439f-a89c-530e37bcf2cb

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
import Theorems.hex_1c.hex_07.Thm_Formalism_MainNotions_KappaEndpoints_nf_X
import Theorems.hex_1e.hex_ed.Thm_Formalism_MainNotions_KappaEndpoints_normal_form_V0_eq
import Theorems.hex_cd.hex_4c.Thm_Formalism_MainNotions_KappaEndpoints_nf_core
import Theorems.hex_66.hex_f0.Thm_Formalism_MainNotions_KappaEndpoints_tj_cov
import Theorems.hex_23.hex_84.Thm_Formalism_MainNotions_KappaEndpoints_tj_Q
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_KappaEndpoints_tj_zm
import Theorems.hex_11.hex_64.Thm_Formalism_MainNotions_KappaEndpoints_tj_W_zm
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7b.hex_41.Thm_Formalism_MainNotions_BridgeLemma_geo_fvec_cast
import Theorems.hex_e2.hex_e3.Thm_Formalism_MainNotions_BridgeLemma_geo_fvec_last
import Theorems.hex_7d.hex_55.Thm_Formalism_MainNotions_BridgeLemma_tie_Tu_pos
import Theorems.hex_5f.hex_14.Thm_Formalism_MainNotions_BridgeLemma_tie_aniso
import Theorems.hex_4b.hex_12.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_symm_zero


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : TermTie D)
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution {u u' : D.what₂.Word} (t : D.s.Term u u') (hr : D.s.relevant t) (hG : D.s.Gterm t = 0)
    (he : (X.fl t).fl.e = D.sp.hypE) (hz : (X.fl t).fl.z = D.zmOf u)
    (δ : (hS D).V ≃ₗ[D.host.E] (hS D).V) (hδ : δ ∈ Formalism.HermitianLatticesTheory.isom (hS D).hT)
    (hδe : ∀ a, δ (D.sp.hypE a) = (X.fl' t).fl.e a) (hδz : δ (D.zmOf u') = (X.fl' t).fl.z) :
    ∃ θ ∈ Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT,
      ((∀ x ∈ perpS (hS D) (Xplus (X.fl t) ⊔ Xplus (X.fl' t)), δ x - x ∈ Xsp (X.fl' t)) → θ = 1) ∧
      ∀ h ∈ Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT, ∃ σ ∈ Formalism.HermitianLatticesTheory.isom (hS D).hT,
        (∀ x ∈ Xplus (X.fl t) ⊔ Xplus (X.fl' t), σ x = x) ∧
        (∀ w, σ (D.sp.iXY 0 w) - D.sp.iXY 0 (h w) ∈ Submodule.span D.host.E (Set.range D.sp.hypE)) ∧
        (∀ w, (δ⁻¹ * σ * δ) (D.sp.iXY 0 w) - D.sp.iXY 0 ((θ⁻¹ * h * θ) w) ∈
          Submodule.span D.host.E (Set.range D.sp.hypE)) := by
  obtain ⟨j, hj, c, hN⟩ := nf_core X t hr hG
  have hm : 0 < D.R.m := by have := D.R.two_le_m; omega
  have hι : ∀ x y, (hS D).hT (D.sp.iXY 0 x) (D.sp.iXY 0 y) = (D.sp.X 0).hT x y := D.sp.iXY_isom 0 hm
  have hδi : ∀ x y, (hS D).hT (δ x) (δ y) = (hS D).hT x y := hδ
  have hind : LinearIndependent D.host.E D.sp.hypE := he ▸ (X.fl t).fl.e_indep
  have hX : (X.fl t).fl.X = Submodule.span D.host.E (Set.range D.sp.hypE) := by unfold FlagG.X; rw [he]
  have hδX : ∀ x ∈ Submodule.span D.host.E (Set.range D.sp.hypE), δ x ∈ (X.fl' t).fl.X := by
    have hle : Submodule.span D.host.E (Set.range D.sp.hypE) ≤ ((X.fl' t).fl.X).comap (δ : (hS D).V →ₗ[D.host.E] (hS D).V) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, rfl⟩
      show δ (D.sp.hypE a) ∈ (X.fl' t).fl.X
      rw [hδe]
      exact Submodule.subset_span ⟨a, rfl⟩
    exact fun x hx => hle hx
  have hδX' : ∀ x ∈ (X.fl' t).fl.X, δ.symm x ∈ Submodule.span D.host.E (Set.range D.sp.hypE) := by
    have hle : (X.fl' t).fl.X ≤
        (Submodule.span D.host.E (Set.range D.sp.hypE)).comap (δ.symm : (hS D).V →ₗ[D.host.E] (hS D).V) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, rfl⟩
      show δ.symm ((X.fl' t).fl.e a) ∈ Submodule.span D.host.E (Set.range D.sp.hypE)
      rw [← hδe, LinearEquiv.symm_apply_apply]
      exact Submodule.subset_span ⟨a, rfl⟩
    exact fun x hx => hle hx
  have hA : (nfF (X.fl t).fl (nf_T_ne D u)).Aniso := by
    intro w h1 h2
    rw [nf_X]
    exact tie_aniso D _ (tie_Tu_pos D u) (X.fl t) w (fun a => p_symm_zero _ (h1 a)) h2
  have hA' : (nfF (X.fl' t).fl (nf_T_ne D u')).Aniso := by
    intro w h1 h2
    rw [nf_X]
    exact tie_aniso D _ (tie_Tu_pos D u') (X.fl' t) w (fun a => p_symm_zero _ (h1 a)) h2
  obtain ⟨θ, hθ, hθ1, hall⟩ := tj_cov _ _ j hj c hN hA hA' (fun w w' : (D.sp.X 0).V => (D.sp.X 0).hT w' w)
    (fun w h => (D.sp.X 0).nondeg.2 w h) (D.sp.iXY 0) ((δ : (hS D).V →ₗ[D.host.E] (hS D).V).comp (D.sp.iXY 0))
    (fun w w' => hι w' w) (fun w w' => (hδi _ _).trans (hι w' w))
    (by
      intro w a
      show (hS D).hT (D.sp.iXY 0 w) ((X.fl t).fl.fvec a) = 0
      induction a using Fin.lastCases with
      | last => rw [geo_fvec_last, hz]; exact tj_W_zm D u w
      | cast b => rw [geo_fvec_cast, he]; exact (D.sp.hyp_orthX b w).1)
    (by
      intro w a
      show (hS D).hT (δ (D.sp.iXY 0 w)) ((X.fl' t).fl.fvec a) = 0
      induction a using Fin.lastCases with
      | last => rw [geo_fvec_last, ← hδz, hδi]; exact tj_W_zm D u' w
      | cast b => rw [geo_fvec_cast, ← hδe, hδi]; exact (D.sp.hyp_orthX b w).1)
    (by
      intro y hy
      rw [nf_X, hX]
      refine tj_Q D hind y (fun a => ?_) ?_
      · have h := hy a.castSucc
        have h' : (hS D).hT y ((X.fl t).fl.fvec a.castSucc) = 0 := h
        rw [geo_fvec_cast, he] at h'
        exact p_symm_zero _ h'
      · have h' : (hS D).hT y ((X.fl t).fl.fvec (Fin.last _)) = 0 := hy (Fin.last _)
        rw [geo_fvec_last, hz] at h'
        exact tj_zm D u y h')
    (by
      intro y hy
      rw [nf_X]
      have k1 : ∀ a, (hS D).hT (D.sp.hypE a) (δ.symm y) = 0 := by
        intro a
        have h' : (hS D).hT y ((X.fl' t).fl.fvec a.castSucc) = 0 := hy a.castSucc
        rw [geo_fvec_cast, ← hδe] at h'
        have h2 : (hS D).hT (δ (δ.symm y)) (δ (D.sp.hypE a)) = 0 := by rw [LinearEquiv.apply_symm_apply]; exact h'
        rw [hδi] at h2
        exact p_symm_zero _ h2
      have k2 : (hS D).hT D.sp.zm (δ.symm y) = 0 := by
        have h' : (hS D).hT y ((X.fl' t).fl.fvec (Fin.last _)) = 0 := hy (Fin.last _)
        rw [geo_fvec_last, ← hδz] at h'
        have h2 : (hS D).hT (δ (δ.symm y)) (δ (D.zmOf u')) = 0 := by rw [LinearEquiv.apply_symm_apply]; exact h'
        rw [hδi] at h2
        exact tj_zm D u' _ h2
      obtain ⟨w, hw⟩ := tj_Q D hind (δ.symm y) k1 k2
      refine ⟨w, ?_⟩
      have h := hδX _ hw
      rw [map_sub, LinearEquiv.apply_symm_apply] at h
      exact h)
  refine ⟨θ, fun x y => hθ y x, ?_, ?_⟩
  · intro hn
    refine LinearEquiv.ext (hθ1 ?_)
    intro w p hp hwp
    rw [nf_X] at hwp ⊢
    rw [hX] at hwp
    rw [normal_form_V0_eq] at hp
    have e : ((δ : (hS D).V →ₗ[D.host.E] (hS D).V).comp (D.sp.iXY 0)) w - p = δ (D.sp.iXY 0 w - p) + (δ p - p) := by
      show δ (D.sp.iXY 0 w) - p = _
      rw [map_sub]; abel
    rw [e]
    exact Submodule.add_mem _ (hδX _ hwp) (hn p (fun x hx => p_symm_zero _ (hp x hx)))
  · intro h hh
    obtain ⟨σ, hσ1, hσ2, hσ3, hσ4⟩ := hall h (fun w w' => hh w' w)
    refine ⟨σ, fun x y => hσ1 y x, ?_, ?_, ?_⟩
    · rw [normal_form_V0_eq] at hσ2; exact hσ2
    · intro w
      have h3 := hσ3 w
      rw [nf_X, hX] at h3; exact h3
    · intro w
      have h4 := hσ4 w
      rw [nf_X] at h4
      have h5 := hδX' _ h4
      rw [map_sub] at h5
      have e : δ.symm (((δ : (hS D).V →ₗ[D.host.E] (hS D).V).comp (D.sp.iXY 0)) (θ.symm (h (θ w)))) =
          D.sp.iXY 0 (θ.symm (h (θ w))) := LinearEquiv.symm_apply_apply δ _
      rw [e] at h5
      exact h5
end Formalism.MainNotions.KappaEndpoints
