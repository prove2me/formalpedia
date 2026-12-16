-- Prove2me | solution 1 for GlobalTheory.TwCoef.opsK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:22:53.13958+00:00
-- url     : https://prove2.me/submissions/14d4546e-6244-487f-9057-45638deaf321

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenSubHwOfSurjective
import Definitions.hex_da.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaLiftCompatible
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_59.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaLocalFactorStatement
import Definitions.hex_f1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartInvariantSubmoduleEquivStatement
import Definitions.hex_33.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviLiftMaximalCompact
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
import Definitions.hex_bb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockSpaceStableArchimedeanMaximalCompaStatement
import Definitions.hex_90.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerOfCoef
import Definitions.hex_e2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaQZeroRealMatrixStatement
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtAlgebraMapSgnAdSubOne
import Definitions.hex_56.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeadMinorMulDiagonal
import Definitions.hex_21.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealFrameTwistedCoeffsStatement
import Definitions.hex_10.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCharacterExponentArchimedeanStatement
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodCharactersParityStatement
import Definitions.hex_7e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleRepPairIdentity
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_6b.hex_b5.Thm_GlobalTheory_HwCoef_kInf_mul_mem
import Theorems.hex_d7.hex_ba.Thm_GlobalTheory_HwCoef_one_mem_kInf
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_IndLine_fockDeg_le_pol
import Theorems.hex_81.hex_c5.Thm_GlobalTheory_KerSubInf_acts_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_3e.hex_5b.Thm_GlobalTheory_LowCoef_acts_zero
import Theorems.hex_a0.hex_02.Thm_GlobalTheory_NormSign_descent
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_f2.hex_6d.Thm_GlobalTheory_RealLift_actsLaws
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_00.hex_cb.Thm_GlobalTheory_T_exists_archOperator_compact_unitaryW
import Theorems.hex_19.hex_92.Thm_GlobalTheory_T_polynomialFockSpace_stable_archimedeanMaximalCompact
import Theorems.hex_51.hex_3c.Thm_GlobalTheory_TwPartStab_acts_mul
import Theorems.hex_2a.hex_bf.Thm_GlobalTheory_TwPartStab_acts_zero
import Theorems.hex_4a.hex_21.Thm_GlobalTheory_TwPartStab_descent
import Theorems.hex_22.hex_d0.Thm_GlobalTheory_TwPartStab_fockDeg_stable
import Theorems.hex_90.hex_37.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_triple
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.TwCoef
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.TwCoef
theorem _root_.solution (B : Base F E) {a a' : ℕ} (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (R : RealMaps F a a') (Rf : FinMaps F a a') (hm : IsMatched B G X om om' R Rf) :
    ∃ T : UA σ G.W.J → (R.Pi →ₗ[ℂ] R.Pi),
      (∀ k ∈ KInf σ G.W B.emb, ∀ f : SInf F (Fin a × Fin (a + a')), ∃ f₁ : SInf F (Fin a × Fin (a + a')),
        Acts (evI F) (om (1, k)) f f₁) ∧
      (∀ k ∈ KInf σ G.W B.emb, ∀ f ∈ G.M.Pol B.ψ B.emb, ∀ f₁ : SInf F (Fin a × Fin (a + a')),
        Acts (evI F) (om (1, k)) f f₁ → R.p f₁ = T k (R.p f)) ∧
      (∀ k ∈ KInf σ G.W B.emb, ∀ k' ∈ KInf σ G.W B.emb, ∀ v, T (k * k') v = T k (T k' v)) ∧
      (∀ v, T 1 v = v) ∧
      (∀ k ∈ KInf σ G.W B.emb, ∀ v ∈ lowPartInf B G.M R.p, T k v ∈ lowPartInf B G.M R.p) := by
  have hB := hm.triple.base
  have hM := hm.triple.geo.hM
  have hw := hm.triple.weil
  have hL := GlobalTheory.RealLift.actsLaws F (Fin a × Fin (a + a'))
  have hop : ∀ k ∈ KInf σ G.W B.emb, ∃ A : SInf F (Fin a × Fin (a + a')) →ₗ[ℂ] SInf F (Fin a × Fin (a + a')),
      (∀ f : SInf F (Fin a × Fin (a + a')), Acts (evI F) (om (1, k)) f (A f)) ∧
      ∃ T : R.Pi →ₗ[ℂ] R.Pi, ∀ g ∈ G.M.Pol B.ψ B.emb, R.p (A g) = T (R.p g) := by
    intro k hk
    obtain ⟨A, hA⟩ := GlobalTheory.T.exists_archOperator_compact_unitaryW F E σ B _ _ G.V G.W G.M om X.β (X.β / X.α) hB hM hw k hk
    refine ⟨A, hA, GlobalTheory.TwPartStab.descent R.p hm.real.quot.onto A fun f hf hpf => ?_⟩
    have h0 := hm.real.cpt k hk f hf 0 (zero_mem _) (A f) 0 (hA f) (GlobalTheory.TwPartStab.acts_zero _) (by rw [hpf, map_zero])
    rw [h0, map_zero]
  choose! A hA T hT using hop
  have hpol : ∀ k ∈ KInf σ G.W B.emb, ∀ g ∈ G.M.Pol B.ψ B.emb, A k g ∈ G.M.Pol B.ψ B.emb := fun k hk g hg =>
    GlobalTheory.T.polynomialFockSpace_stable_archimedeanMaximalCompact F E σ B _ _ G.V G.W G.M om X.β (X.β / X.α) hB hM hw k hk g hg (A k g) (hA k hk g)
  have onto : ∀ v : R.Pi, ∃ g ∈ G.M.Pol B.ψ B.emb, R.p g = v := fun v => by
    have hv : v ∈ (G.M.Pol B.ψ B.emb).map R.p := by rw [hm.real.quot.onto]; trivial
    obtain ⟨g, hg, e⟩ := hv
    exact ⟨g, hg, e⟩
  refine ⟨T, fun k hk f => ⟨A k f, hA k hk f⟩, ?_, ?_, ?_, ?_⟩
  · intro k hk f hf f₁ h
    rw [(hL f f₁ (A k f)).2.2.2.1 _ h (hA k hk f), hT k hk f hf]
  · intro k hk k' hk' v
    obtain ⟨g, hg, rfl⟩ := onto v
    have hkk := GlobalTheory.HwCoef.kInf_mul_mem hk hk'
    have c := GlobalTheory.TwPartStab.acts_mul hw k' k (hA k' hk' g) (hA k hk (A k' g))
    have e := (hL _ _ _).2.2.2.1 _ c (hA _ hkk g)
    rw [← hT _ hkk g hg, ← e, hT k hk _ (hpol k' hk' g hg), hT k' hk' g hg]
  · intro v
    obtain ⟨g, hg, rfl⟩ := onto v
    have h1 : Acts (evI F) (om (1, 1)) g g := fun r _ => by
      rw [show ((1 : UA σ G.V.J), (1 : UA σ G.W.J)) = 1 from rfl, map_one]; rfl
    have e := (hL _ _ _).2.2.2.1 _ h1 (hA 1 GlobalTheory.HwCoef.one_mem_kInf g)
    rw [← hT 1 GlobalTheory.HwCoef.one_mem_kInf g hg, ← e]
  · intro k hk v hv
    obtain ⟨g, hg, rfl⟩ := hv
    exact ⟨A k g, GlobalTheory.TwPartStab.fockDeg_stable hB hw hk (hA k hk) _ hg,
      hT k hk g (fockDeg_le_pol _ _ _ _ hg)⟩
end GlobalTheory.TwCoef
