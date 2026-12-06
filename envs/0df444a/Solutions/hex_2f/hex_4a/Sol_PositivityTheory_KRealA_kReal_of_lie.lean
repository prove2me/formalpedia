-- Prove2me | solution 1 for PositivityTheory.KRealA.kReal_of_lie
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:29:29.840822+00:00
-- url     : https://prove2.me/submissions/5fef01c8-1643-46c7-8eda-e841045a0d04

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_ef.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyFinitePiTensorSumOfFactorOperators
import Definitions.hex_65.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakExponentialActionOnFockVectors
import Definitions.hex_fc.hex_1b.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_KRealAsmOne
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_17.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_EvIHalfTrace
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
import Definitions.hex_1c.hex_07.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLParity
import Definitions.hex_14.hex_71.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_PolRange
import Definitions.hex_6e.hex_b9.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_KRealAsm
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
import Theorems.hex_2a.hex_3a.Thm_PositivityTheory_KRealA_atPl_add
import Theorems.hex_b6.hex_99.Thm_PositivityTheory_KRealA_atPl_one
import Theorems.hex_80.hex_c7.Thm_PositivityTheory_KRealA_atPl_smul
import Theorems.hex_46.hex_8c.Thm_PositivityTheory_KRealA_atPl_zero
import Theorems.hex_46.hex_fd.Thm_PositivityTheory_KRealA_exp_equiv
import Theorems.hex_c0.hex_cd.Thm_PositivityTheory_KRealA_hasExp_div
import Theorems.hex_b4.hex_bd.Thm_PositivityTheory_KRealA_i_actslaws
import Theorems.hex_fd.hex_28.Thm_PositivityTheory_KRealA_i_derex
import Theorems.hex_ed.hex_68.Thm_PositivityTheory_KRealA_i_fockex
import Theorems.hex_8c.hex_a2.Thm_PositivityTheory_KRealA_i_frameex
import Theorems.hex_12.hex_8a.Thm_PositivityTheory_KRealA_i_genex
import Theorems.hex_62.hex_81.Thm_PositivityTheory_KRealA_i_kline
import Theorems.hex_85.hex_57.Thm_PositivityTheory_KRealA_i_lineex
import Theorems.hex_94.hex_0e.Thm_PositivityTheory_KRealA_i_parity
import Theorems.hex_08.hex_90.Thm_PositivityTheory_KRealA_i_polrange
import Theorems.hex_f7.hex_a9.Thm_PositivityTheory_KRealA_i_tensirr
import Theorems.hex_2d.hex_6c.Thm_PositivityTheory_KRealA_i_vacline
import Theorems.hex_48.hex_37.Thm_PositivityTheory_KRealA_incM_map_piInf
import Theorems.hex_5c.hex_26.Thm_PositivityTheory_KRealA_map_surj
import Theorems.hex_34.hex_3c.Thm_PositivityTheory_KRealA_onePlace
import Theorems.hex_fe.hex_e5.Thm_PositivityTheory_KRealA_side_quot
import Theorems.hex_45.hex_e6.Thm_PositivityTheory_KRealA_side_wcpt
import Theorems.hex_0c.hex_de.Thm_PositivityTheory_KRealA_side_wlie
import Theorems.hex_20.hex_4a.Thm_PositivityTheory_KRealA_zero_mem_upq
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
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.KRealA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (hsec : GlobalTheory.RealLift.LieSecond) (hfst : GlobalTheory.RealLift.LieFirst) : GlobalTheory.ThK.KReal := by
  intro F E _ _ _ _ _ σ B a a' G X om om' h
  obtain ⟨hb, hg, hc, hw, hw'⟩ := h
  choose N p p' hp hp' hirr hsc using fun w => onePlace a a' G.p G.q (B.mα w - B.mβ w) hg.even (hg.kappa w)
    (i_parity F E σ B a a' G X om om' ⟨hb, hg, hc, hw, hw'⟩ w) hg.eBig hg.aBig
  choose A hA hAθ using fun w => i_frameex _ _ _ _ _ (hg.hV.sig w) (hg.hV.cartan w)
  choose A' hA' hAθ' using fun w => i_frameex _ _ _ _ _ (hg.hV'.sig w) (hg.hV'.cartan w)
  choose C hC hCθ using fun w => i_frameex _ _ _ _ _ (hg.hW.sig w) (hg.hW.cartan w)
  have hA1 : ∀ w, IsFrame ((1 : ℂ) • (incM F G.V.J).map (piInf (B.emb w))) (A w) := fun w => by
    rw [incM_map_piInf, one_smul]; exact hA w
  have hA1' : ∀ w, IsFrame ((1 : ℂ) • (incM F G.V'.J).map (piInf (B.emb w))) (A' w) := fun w => by
    rw [incM_map_piInf, one_smul]; exact hA' w
  have hC1 : ∀ w, IsFrame (Complex.I • (incM F G.W.J).map (piInf (B.emb w))) (C w) := fun w => by
    rw [incM_map_piInf]; exact hC w
  have fr : Framed B.emb (incM F G.V.J) (incM F G.W.J) 1 Complex.I A C := ⟨one_mul _, hA1, hC1⟩
  have fr' : Framed B.emb (incM F G.V'.J) (incM F G.W.J) 1 Complex.I A' C := ⟨one_mul _, hA1', hC1⟩
  have hvl := i_vacline i_derex
  have hfe := i_fockex i_derex
  obtain ⟨Φ, hΦ⟩ := hfe F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ G.M.co 1 Complex.I A C hb.cm hb.std fr
  obtain ⟨Φ', hΦ'⟩ := hfe F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ G.M'.co 1 Complex.I A' C hb.cm hb.std fr'
  have hr := i_polrange i_actslaws i_derex hvl F E σ _ _ _ _ _ _ G.V G.W G.M B.ψ B.emb A C Φ hb.cm hb.std fr hAθ hCθ hΦ
  have hr' := i_polrange i_actslaws i_derex hvl F E σ _ _ _ _ _ _ G.V' G.W G.M' B.ψ B.emb A' C Φ' hb.cm hb.std fr' hAθ' hCθ hΦ'
  have hwp : IsUWeilPair (cA σ) (adeleClass F) B.ψ (-1) (incM F G.V.J) (incM F G.W.J) G.M.co X.β (X.β / X.α) om := hw
  have hwp' : IsUWeilPair (cA σ) (adeleClass F) B.ψ (-1) (incM F G.V'.J) (incM F G.W.J) G.M'.co X.α (X.α / X.β) om' := hw'
  have hW2 := hsec F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ G.M.co 1 Complex.I A C Φ _ X.β B.mβ hb.cm hb.std fr hΦ hwp.1 hc.expβ
  have hW2' := hsec F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ G.M'.co 1 Complex.I A' C Φ' _ X.α B.mα hb.cm hb.std fr' hΦ' hwp'.1
    hc.expα
  obtain ⟨d, hd, hB1⟩ := hwp.2.1
  obtain ⟨d', hd', hB1'⟩ := hwp'.2.1
  have hW1 := hfst F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ G.M.co d 1 Complex.I A C Φ _ _ _ hb.cm hb.std fr hΦ hd hB1
    (hasExp_div B.emb hc.expβ hc.expα)
  have hW1' := hfst F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ G.M'.co d' 1 Complex.I A' C Φ' _ _ _ hb.cm hb.std fr' hΦ' hd' hB1'
    (hasExp_div B.emb hc.expα hc.expβ)
  have hadm := fun g => (hwp.isUSplitting).adm g
  have hadm' := fun g => (hwp'.isUSplitting).adm g
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_leftInverse_of_injective Φ (LinearMap.ker_eq_bot.2 hΦ.1)
  obtain ⟨Ψ', hΨ'⟩ := LinearMap.exists_leftInverse_of_injective Φ' (LinearMap.ker_eq_bot.2 hΦ'.1)
  let Rm : RealMaps F a a' := ⟨PiTensorProduct ℂ fun w => (N w).V, PiTensorProduct.map p ∘ₗ Ψ, PiTensorProduct.map p' ∘ₗ Ψ'⟩
  refine ⟨Rm, ?_⟩
  have hx : ∀ w, (((((B.mα w - B.mβ w : ℤ) : ℚ) / 2 : ℚ) : ℂ) + (((B.mβ w - B.mα w : ℤ) : ℂ) / 2)) = 0 := fun w => by
    push_cast; ring
  have hx' : ∀ w, ((-(((B.mα w - B.mβ w : ℤ) : ℚ) / 2) : ℚ) : ℂ) + (((B.mα w - B.mβ w : ℤ) : ℂ) / 2) = 0 := fun w => by
    push_cast; ring
  have hct : ∀ w, (B.mβ w : ℂ) / 2 = ((0 : ℚ) : ℂ) + (B.mβ w : ℂ) / 2 := fun w => by push_cast; ring
  have hct' : ∀ w, (B.mα w : ℂ) / 2 = ((((B.mα w - B.mβ w : ℤ) : ℚ) / 2 : ℚ) : ℂ) + (B.mβ w : ℂ) / 2 := fun w => by
    push_cast; ring
  refine ⟨side_quot B G.M om N p Φ Ψ _ _ hp _ hx hΨ hr hb.cm A hA1 hAθ hW1 hadm,
    side_quot B G.M' om' N p' Φ' Ψ' _ _ hp' _ hx' hΨ' hr' hb.cm A' hA1' hAθ' hW1' hadm', ?_, ?_, ?_, ?_⟩
  · intro γ hγ f hf f' hf' f₁ f₁' h1 h1' e
    obtain ⟨Yg, -, hY⟩ := i_genex F E σ (Fin (a + a')) _ _ B.emb (incM F G.W.J) Complex.I C hb.cm hC1 γ hγ
    change (PiTensorProduct.map p ∘ₗ Ψ) f₁ = (PiTensorProduct.map p' ∘ₗ Ψ') f₁'
    rw [side_wlie B G.M om N p Φ Ψ _ _ hp _ _ hct hΨ hr C hW2 γ hγ Yg hY hf h1,
      side_wlie B G.M' om' N p' Φ' Ψ' _ _ hp' _ _ hct' hΨ' hr' C hW2' γ hγ Yg hY hf' h1']
    exact congrArg _ e
  · intro k hk f hf f' hf' f₁ f₁' h1 h1' e
    obtain ⟨γ, hγ, Yg, hgen, hKC, hγ1⟩ :=
      i_kline i_lineex F E σ (Fin (a + a')) _ _ B.emb (incM F G.W.J) Complex.I C G.W.θ hb.cm hC1 hCθ k hk.1 hk.2
    obtain ⟨T, L, U, e1, e2, hU, hL⟩ := side_wcpt B G.M om N p Φ Ψ _ _ hp _ _ hct hΨ hr C hW2 hadm γ hγ Yg hgen hKC hγ1 hf h1
    obtain ⟨T', L', U', e1', e2', hU', hL'⟩ :=
      side_wcpt B G.M' om' N p' Φ' Ψ' _ _ hp' _ _ hct' hΨ' hr' C hW2' hadm' γ hγ Yg hgen hKC hγ1 hf' h1'
    change (PiTensorProduct.map p ∘ₗ Ψ) f₁ = (PiTensorProduct.map p' ∘ₗ Ψ') f₁'
    change (PiTensorProduct.map p ∘ₗ Ψ) f = (PiTensorProduct.map p' ∘ₗ Ψ') f' at e
    rw [e2, e2']
    rw [e1, e1'] at e
    exact exp_equiv hU hU' hL hL' e
  · exact (i_tensirr _ _ _ N fun w => ⟨hirr w, hsc w⟩).1
  · intro N0 hN0 _
    refine (i_tensirr _ _ _ N fun w => ⟨hirr w, hsc w⟩).2 N0 fun w Z hZ y hy => ?_
    obtain ⟨T, rfl⟩ := map_surj p (fun w => (hp w).1) y
    let Yg : InfinitePlace F → Mat _ _ := Function.update (fun _ => 0) w Z
    have hYu : ∀ w', Yg w' ∈ upq _ _ := fun w' => by
      by_cases h : w' = w
      · subst h; simpa [Yg] using hZ
      · simpa [Yg, Function.update_of_ne h] using zero_mem_upq _ _
    obtain ⟨γ, hγ, hgen⟩ := i_lineex F E σ (Fin (a + a')) _ _ B.emb (incM F G.W.J) Complex.I C hb.cm hC1 Yg hYu
    have hpΦ : (PiTensorProduct.map p ∘ₗ Ψ) (Φ T) = PiTensorProduct.map p T := by
      rw [LinearMap.comp_apply, ← LinearMap.comp_apply Ψ Φ, hΨ, LinearMap.id_apply]
    have hf : Φ T ∈ G.M.Pol B.ψ B.emb := hr ▸ LinearMap.mem_range_self Φ T
    have hsd := hW2 γ hγ Yg hgen T
    have h1 := (i_actslaws F _ (Φ T) _ (Φ T)).1 _ (fun t => map_zero _) hsd
    have hin := hN0 γ hγ (Φ T) hf _ h1 (by change (PiTensorProduct.map p ∘ₗ Ψ) (Φ T) ∈ N0; rw [hpΦ]; exact hy)
    change (PiTensorProduct.map p ∘ₗ Ψ) _ ∈ N0 at hin
    rw [side_wlie B G.M om N p Φ Ψ _ _ hp _ _ hct hΨ hr C hW2 γ hγ Yg hgen hf h1, hpΦ] at hin
    have hsum : sumPl (fun w' => (N w').act (Yg w') + ((B.mβ w' : ℂ) / 2 * (Yg w').trace) • 1) =
        atPl w ((N w).act Z) + (((B.mβ w : ℂ) / 2) * Z.trace) • 1 := by
      unfold sumPl
      rw [Finset.sum_eq_single w]
      · simp [Yg, atPl_add, atPl_smul, atPl_one]
      · intro w' _ h
        simp [Yg, Function.update_of_ne h, atPl_zero]
      · simp
    rw [hsum, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply] at hin
    simpa using N0.sub_mem hin (N0.smul_mem (((B.mβ w : ℂ) / 2) * Z.trace) hy)
