-- Prove2me | solution 1 for GlobalTheory.FinPl.LastDiag.last_diag_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:20:59.919551+00:00
-- url     : https://prove2.me/submissions/d6fc5d62-994e-4c14-bb6d-7d6169dff7ef

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_bb.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSelfAnnihilatorAtPlacesStatement
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_70.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlaceIdempotentActsOnSupportedAndOff
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_1e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastDiagonalEntryTorusIntegralOfFlatMapNeZero
import Theorems.hex_a0.hex_28.Thm_GlobalTheory_FinPl_LastDiag_mxAt_mul_left
import Theorems.hex_c6.hex_1f.Thm_GlobalTheory_FinPl_LastDiag_mxAt_mul_right
import Theorems.hex_d6.hex_80.Thm_GlobalTheory_FinPl_LastDiag_wittExtZero_inclusionX_mem_homLatticeCompletion
import Theorems.hex_e4.hex_80.Thm_GlobalTheory_FinPl_LastDiag_wittExtZero_inclusionX_smul
import Theorems.hex_22.hex_b9.Thm_GlobalTheory_FinPl_LastDiag_incAdj_smul
import Theorems.hex_ae.hex_0f.Thm_GlobalTheory_FinPl_LastDiag_exists_idemAt
import Theorems.hex_b8.hex_5f.Thm_GlobalTheory_FinPl_LastDiag_fix_char
import Theorems.hex_5c.hex_61.Thm_GlobalTheory_FinPl_LastDiag_yZero_mul_diag
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_FinPl_LastDiag_symplO_incAdj_eq
import Theorems.hex_36.hex_a9.Thm_GlobalTheory_FinPl_LastDiag_mxAt_smul
import Theorems.hex_ea.hex_6a.Thm_P2M_GlobalTheory_FinPl_LastDiag_smul_isHalf__be39d92dbe16
import Theorems.hex_6d.hex_4c.Thm_GlobalTheory_FinPl_LastDiag_smul_eq_self
import Theorems.hex_45.hex_17.Thm_GlobalTheory_FinPl_LastDiag_add_smul_mx
import Theorems.hex_30.hex_f7.Thm_GlobalTheory_FinPl_LastDiag_chi_add
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_86.hex_06.Thm_GlobalTheory_AdIdem_idempotent_mem_intAE
import Theorems.hex_18.hex_5f.Thm_GlobalTheory_FinPl_LatMem_latO_mxAt
import Theorems.hex_1f.hex_3b.Thm_GlobalTheory_FinPl_placeIdem_acts
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_f0.hex_86.Thm_GlobalTheory_IwaPlace_mem_congGrp_iff
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO
import Theorems.hex_fa.hex_aa.Thm_GlobalTheory_MixModel_HypDec_pX_levi
import Theorems.hex_68.hex_02.Thm_GlobalTheory_MixModel_HypDec_symplO_incX_incAdj
import Theorems.hex_e6.hex_1a.Thm_GlobalTheory_OrientedHeis_symplO_skew
import Theorems.hex_61.hex_2b.Thm_GlobalTheory_SelfDualAt_smul_mem_latO
import Theorems.hex_b6.hex_6b.Thm_GlobalTheory_SplitScalar_isSplitIdem_conj
import Theorems.hex_6e.hex_ec.Thm_GlobalTheory_SplitScalar_symplO_skew
import Theorems.hex_54.hex_e8.Thm_GlobalTheory_T_homLatticeCompletion_self_annihilator_atPlaces
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.LastDiag
set_option maxHeartbeats 1000000
namespace GlobalTheory.FinPl.LastDiag
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (ρ : ℕ) (B : BesLev D ρ) (J : JacLev D ρ) (s : StepBF ψ B J) (LV : Lat B.V) (LV₀ : Lat B.V₀) (LW : Lat J.W) (LW₀ : Lat J.W₀) (v : Pl D), GoodBF ψ B J LV LV₀ LW LW₀ v → UnrAt s v → ∀ 𝔉, IsFlatBF s (· = v) 𝔉 → ∀ f, Vac ψ B.V J.W LV LW (· = v) f → ∀ t : GL (Fin ρ) (AE D), (∀ i j, i ≠ j → t.1 i j = 0) → J.d.levi t ∈ grpAt J.W (· = v) → 𝔉 (s.om (1, J.d.levi t) f) ≠ 0 → ∀ i : Fin ρ, i.1 + 1 = ρ → t.1 i i - 1 ∈ intAt D (· = v) := by
  intro D ψ ρ B J s LV LV₀ LW LW₀ v hG hU 𝔉 h𝔉 f hf t ht htG hne i hi
  obtain ⟨hθ, h2, hh⟩ := hf
  have hstd : IsStdChar D ψ (-1) := s.weil.std
  obtain ⟨eV, heV_int, heV_act, heV_cA, hhalf⟩ := exists_idemAt D v
  have heV_id : eV ∈ idAt D (· = v) := heV_int.1
  have hcA : ∀ c ∈ idAt D (· = v), cA D c ∈ idAt D (· = v) := fun c hc => by
    rw [← heV_act c hc, map_mul, heV_cA]; exact Ideal.mul_mem_left _ _ heV_id
  have hMx : ∀ c ∈ idAt D (· = v), MxAt (· = v) (J.d.incAdj B.V₀ (c • yZero B.V₀ ρ (vecB B.o B.ζ))) :=
    fun c hc k l => by
      rw [incAdj_smul, Matrix.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_right _ _ (hcA c hc)

  have hcong := (GlobalTheory.IwaPlace.mem_congGrp_iff J.W (idAt D (· = v)) _).1 htG
  have hM : MxAt (· = v) (mt J.W (J.d.levi t) - 1) := fun k l => by rw [Matrix.sub_apply]; exact hcong k l
  have htM : t.1 - 1 = J.d.pX ⬝ (mt J.W (J.d.levi t) - 1) ⬝ J.d.jX := by
    rw [Matrix.mul_sub, Matrix.sub_mul, J.d.pX_levi t, Matrix.mul_one, Matrix.mul_assoc, HypDec.pX_jX, Matrix.mul_one]
  have ha : t.1 i i - 1 ∈ idAt D (· = v) := by
    have := mxAt_mul_right (mxAt_mul_left J.d.pX hM) J.d.jX i i
    rwa [← htM, Matrix.sub_apply, Matrix.one_apply_eq] at this
  have hρ : 0 < ρ := by omega
  rw [← hG.last hρ _ ha]
  refine (GlobalTheory.T.homLatticeCompletion_self_annihilator_atPlaces D ψ hstd B.V₀ J.W LV₀ LW hG.sdV₀ hG.sdW (· = v) _ (hMx _ ha)).2 fun u' hu' => ?_
  obtain ⟨ξ, hξdef⟩ : ∃ ξ, ξ = J.d.pX ⬝ u' := ⟨_, rfl⟩
  have hξ : MxAt (· = v) ξ := hξdef ▸ mxAt_mul_left _ (GlobalTheory.FinPl.LatMem.latO_mxAt hu')
  have hu : B.d.ext0 J.W (J.d.incX B.V₀ ξ) ∈ latO B.V J.W (LV : Set _) (LW : Set _) (· = v) :=
    hξdef ▸ wittExtZero_inclusionX_mem_homLatticeCompletion B.d J.d hG.sdV hG.sdW hG.sdV₀ hG.monoV hG.monoW hu'
  have hξe : eV • ξ = ξ := smul_eq_self (fun a ha => (mul_comm eV a).trans (heV_act a ha)) hξ

  have hχ : ψ (symplO B.V₀ J.W (J.d.incAdj B.V₀ (yZero B.V₀ ρ (vecB B.o B.ζ))) (J.d.incX B.V₀ (t.1 ⬝ ξ))) = 1 := by
    rcases hG.tame.2 with h2v | ⟨e, ε, he, hε, hes⟩
    · obtain ⟨c, hcc, hcl⟩ := hhalf h2v
      have hcu := hcl _ _ _ _ _ hu
      rw [← wittExtZero_inclusionX_smul] at hcu
      have hfix := h2 _ hcu
      rw [← map_nsmul (B.d.ext0 J.W), ← map_nsmul (J.d.incX B.V₀)] at hfix
      have h2c : 2 • (c • ξ) = ξ := by
        rw [two_nsmul, add_smul_mx, hcc, hξe]
      rw [h2c] at hfix
      exact fix_char s h𝔉 hθ t hne ξ hξ hfix
    · have hact := (GlobalTheory.FinPl.placeIdem_acts D v ε hε).1
      have hce := GlobalTheory.SplitScalar.isSplitIdem_conj he
      have hfixE : ∀ e' : AE D, IsSplitIdem D e' →
          heisO ψ B.V J.W (B.d.ext0 J.W (J.d.incX B.V₀ (e' • ξ))) f = f := by
        intro e' he'
        have hmem := GlobalTheory.LatticeStable.smul_mem_latO D B.V J.W _ _ (· = v) e'
          (GlobalTheory.AdIdem.idempotent_mem_intAE D _ (by rw [← map_mul, he'.1])) _ hu
        rw [← wittExtZero_inclusionX_smul] at hmem
        refine hh e' he' _ hmem ?_
        rw [wittExtZero_inclusionX_smul]
        exact smul_isHalf' he'.1 _
      have hMe : ∀ e' : AE D, MxAt (· = v) (e' • ξ) := fun e' => mxAt_smul e' hξ
      have h1 := fix_char s h𝔉 hθ t hne _ (hMe e) (hfixE e he)
      have h2' := fix_char s h𝔉 hθ t hne _ (hMe (cA D e)) (hfixE _ hce)
      have hsum : e • ξ + cA D e • ξ = ξ := by
        rw [add_smul_mx, hes]
        exact smul_eq_self (fun a ha => (hact a).1 ha) hξ
      have hk := chi_add ψ J.d B.V₀ (yZero B.V₀ ρ (vecB B.o B.ζ)) t.1 (e • ξ) (cA D e • ξ)
      rw [hsum, h1, h2', mul_one] at hk
      exact hk
  have hε' := (GlobalTheory.T.homLatticeCompletion_self_annihilator_atPlaces D ψ hstd B.V₀ J.W LV₀ LW hG.sdV₀ hG.sdW (· = v) _ (hMx _ heV_id)).1
    ((hG.last hρ eV heV_id).2 heV_int) u' hu'
  rw [symplO_incAdj_eq, ← hξdef, Matrix.smul_mul, ← Matrix.mul_smul, hξe] at hε'
  have hχ' := hχ
  rw [GlobalTheory.SplitScalar.symplO_skew, HypDec.symplO_incX_incAdj, ← Matrix.mul_assoc,
    yZero_mul_diag _ _ t.1 ht i hi, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hχ'
  have hT : ψ (Algebra.trace (AF D.host.F) (AE D) (yZero B.V₀ ρ (vecB B.o B.ζ) ⬝ ξ).trace) = 1 := by
    rw [AddChar.map_neg_eq_inv] at hε'
    exact inv_eq_one.1 hε'
  rw [symplO_incAdj_eq, ← hξdef, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, sub_mul, one_mul, map_sub, neg_sub,
    sub_eq_add_neg, AddChar.map_add_eq_mul, hT, hχ', one_mul]
end GlobalTheory.FinPl.LastDiag
