-- Prove2me | solution 1 for GlobalTheory.LetterLen.letter_length_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:51:14.195662+00:00
-- url     : https://prove2.me/submissions/50e15b6e-0473-4682-b471-6fedbb35bd15

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_a8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSubspaceIsometric
import Definitions.hex_67.hex_46.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AnVecTorusLetter
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtExponentialDerivativeBijectiveTangent
import Definitions.hex_08.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermFormRsmulRight
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralDiscrMulOfTraceInt
import Definitions.hex_5a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmMetrisedLineLengthsEqSectionLieNorms
import Definitions.hex_87.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SplitBaseChange
import Definitions.hex_c8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsSplit
import Definitions.hex_5f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsTauCanonicalIffOfIsPullDegTauBimult
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieBasisCoordinatesBijectiveTangent
import Definitions.hex_21.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LetterSquaredLengthLeFlowHeight
import Theorems.hex_45.hex_a5.Thm_GlobalTheory_AbelianLetters_exists_subspace_isometric
import Theorems.hex_b6.hex_6a.Thm_GlobalTheory_ArcCM_NormTie_lengths_eq_norms
import Theorems.hex_09.hex_fc.Thm_GlobalTheory_ArcCM_exists_isSplit
import Theorems.hex_71.hex_89.Thm_GlobalTheory_ArcQ_anVec_torusLetter
import Theorems.hex_d3.hex_00.Thm_GlobalTheory_ArcQ_holArc_nilpotent
import Theorems.hex_db.hex_cf.Thm_GlobalTheory_ArcQ_pairE_properties
import Theorems.hex_8e.hex_a1.Thm_GlobalTheory_ArcQBC_gtTanR_of_letBC
import Theorems.hex_00.hex_8c.Thm_GlobalTheory_ArchLen_emb_cc
import Theorems.hex_8b.hex_f3.Thm_GlobalTheory_ArchLen_herm_smul_left
import Theorems.hex_04.hex_da.Thm_GlobalTheory_ArchLen_lengths_along_flow
import Theorems.hex_0f.hex_70.Thm_GlobalTheory_ArchLen_relab_inj
import Theorems.hex_8d.hex_da.Thm_GlobalTheory_ExpTan_anVec_bijective
import Theorems.hex_4d.hex_a4.Thm_GlobalTheory_LetterLen_eq_zero_of_trace
import Theorems.hex_16.hex_b0.Thm_GlobalTheory_LetterLen_exists_pull_form
import Theorems.hex_87.hex_21.Thm_GlobalTheory_LetterLen_exists_vec
import Theorems.hex_77.hex_66.Thm_GlobalTheory_LetterLen_herm_swap
import Theorems.hex_7e.hex_2a.Thm_GlobalTheory_LetterLen_isPull_scale
import Theorems.hex_f9.hex_8b.Thm_GlobalTheory_LetterLen_le_sq_of_log
import Theorems.hex_34.hex_b9.Thm_GlobalTheory_LetterLen_map_proj
import Theorems.hex_0d.hex_31.Thm_GlobalTheory_Reg_isTangent_of_isLieComb
import Theorems.hex_cf.hex_be.Thm_GlobalTheory_SplitBC_split_baseChange
import Theorems.hex_9b.hex_08.Thm_GlobalTheory_TauCanPull_tauCan_iff_of_isPullDeg
import Theorems.hex_48.hex_86.Thm_GlobalTheory_TorusTangent_main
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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.LetterLen
theorem solution : Known → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra c.F K₁] (a : ArcIn Dw l (RingHom.id c.F) K₁ (algebraMap c.F K₁)) (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR K₁)) (th : a.D₀.P.L.Sec) (jj : ℤ) (n' : ℕ) (La c₁ : ℝ) (s : CMIn a e th jj n' La c₁) (em : K₁ →+* ℂ) [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r) (Uw : UnfWit U) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (aC : ArcIn Dw l β ℂ (σ.comp β)) (p : Out.IsPullDeg em a.D₀ aC.D₀) (χ : Sp (PowerSeries ℂ) ⟶ Y.X) (W : Wit Y aC χ) (Ha : HolArc Y σ aC χ W Uw.F) (k : U.Comp) (ξ' : Fin r → E) (x x'' : (U.X k).dom) (sf : (U.X k).Ψ → ℂ) (w₁ : ℂ) (L : (Fin Uw.g → ℂ) ≃ₗ[ℂ] (Fin Uw.g → ℂ)) (gm : (Uw.F.Di Ha.i).La ≃ₗ[𝓞 E] (Uw.F.Di (Uw.ik k)).La) (ep : ℝ) (Hm : Matrix (Fin Uw.g) (Fin Uw.g) ℂ), σ = em.comp (algebraMap c.F K₁) → GoodEmb c σ → IsUnf U → InBC em (a.restrict β) aC p → 1 ≤ La → 0 < ep → (U.X k).IsIso ξ' → Ha.T < w₁.im → (∀ v, Uw.Pm k x (gm v) = L (Ha.Pw w₁ v)) → (∀ v v', (Uw.F.Di (Uw.ik k)).EF (gm v) (gm v') = (Uw.F.Di Ha.i).EF v v') → (∃ t, (∀ v', -(Uw.F.Di Ha.i).EF t v' = s.ξ (p.xe (Ha.y v'))) ∧ (Uw.φ k (gm t) : Fin r → E) = ξ') → x''.1 = (U.X k).flow ξ' sf x.1 → (∀ τ, (U.X k).tt ξ' x''.1 τ = ep) → IsRiem Uw.F (Uw.ik k) (Uw.Pm k x'') Hm → ∀ (τ : E →+* ℂ) (i : Fin (Dw.mult τ)) (eC : Out.GtPt aC.D₀ (epsR ℂ)) (z : Fin Uw.g → ℂ), LetBC p (e τ i) eC → AnVec Ha eC z → Real.pi * (hermForm Hm (L z) (L z)).re ≤ (La * Real.sqrt (max 1 ep⁻¹) * (s.line τ i).n em) ^ 2 := by
  intro hK E _ _ _ H Dw l Xo c K₁ _ _ _ a e th jj n' La c₁ s em _ _ σ r U Uw O _ β Y aC p χ W Ha k ξ' x x'' sf w₁ L gm
    ep Hm hσ hG hU hBC hLa hep hξ hw hP hEF ⟨t, ht, htξ⟩ hx htt hH τ i eC z hL hz
  classical
  letI := H.starRing
  have hGl : Out.GlobalFnsSt := hK.laws.globalFns
  obtain ⟨hlin, -, -, -, Hm₀, hH₀⟩ := Uw.period k x
  obtain ⟨hlin', -, -, hspan', -⟩ := Ha.period w₁ hw
  obtain ⟨hab, htor⟩ := ArchLen.lengths_along_flow E H Dw l Xo c σ r U Uw k ξ' x x'' sf Hm₀ Hm hG hU hξ hx hH₀ hH
  obtain ⟨nn, hN, -, -, hnn, hy, -⟩ := holArc_nilpotent E H Dw l Xo c σ O β Y aC χ W _ _ Uw.F Ha
  have hPw : ∀ v, Ha.y v = 0 → Ha.Pw w₁ v = Ha.P₀ v := fun v hv => by
    rw [Ha.Pw_eq, hN, hnn v hv, map_zero, smul_zero, add_zero]
  have ht0 : ∀ v', Ha.y v' = 0 → (Uw.F.Di Ha.i).EF t v' = 0 := fun v' hv' => by
    have := ht v'
    rwa [hv', map_zero, map_zero, neg_eq_zero] at this
  have hm : 1 ≤ Real.sqrt (max 1 ep⁻¹) := Real.one_le_sqrt.2 (le_max_left _ _)
  have htan : GtTanR eC := ArcQBC.gtTanR_of_letBC p hGl hL (s.tan τ i)
  unfold CMIn.line
  cases hk : s.kind τ i with
  | none =>
    obtain ⟨hb, hd⟩ := s.xi τ i hk
    obtain ⟨hsm, hadd, -⟩ := pairE_properties E a.D₀.X s.ξ
    let φ₀ : a.D₀.X →+ K₁ := AddMonoidHom.mk' (fun x => labK c K₁ τ (cc (pairE s.ξ x))) fun x y => by
      rw [hadd]; simp [cc]
    obtain ⟨b₂, d₂⟩ := (TorusTangent.main hGl K₁ a.D₀).2.2 ℂ aC.D₀ em p φ₀ (e τ i) eC hb hd hL
    let ξC : Module.Dual ℤ aC.D₀.X := s.ξ.comp p.xe.toIntLinearEquiv.toLinearMap
    have hpair : ∀ y, pairE (E := E) ξC y = pairE s.ξ (p.xe y) := fun y =>
      Finset.sum_congr rfl fun j _ => congrArg (fun q => _ * ((s.ξ q : ℤ) : E)) (hBC.2.1 _ y)
    have hv : ∀ y, xiVal (conjEmb (relab c σ τ)) ξC y = em (φ₀ (p.xe y)) := fun y => by
      rw [(pairE_properties E aC.D₀.X ξC).2.2.2.2, hpair]
      refine (ArchLen.emb_cc (relab c σ τ) _).symm.trans ?_
      exact RingHom.congr_fun hσ _
    have ha := anVec_torusLetter hGl E H Dw l Xo c σ O β Y aC χ W _ _ Uw.F Ha ξC t (conjEmb (relab c σ τ)) eC ht htan b₂
      fun y j hj => (d₂ y j hj).trans (congrArg _ (hv y).symm)
    have hcc : conjEmb (conjEmb (relab c σ τ)) = relab c σ τ := by ext u; simp [conjEmb]
    rw [hcc] at ha
    have hz' := ((ExpTan.anVec_bijective hGl E H Dw l Xo c σ O β Y aC χ W _ _ Uw.F Ha).1 eC htan).unique hz ha
    have hLz : L z = (2 * Real.pi * Complex.I : ℂ)⁻¹ • fun j => if (Uw.e j).1 = τ then Uw.Pm k x (gm t) j else 0 := by
      have := map_proj (fun j => relab c σ (Uw.e j).1) L.toLinearMap _ hspan' (by
        rintro u _ ⟨v, rfl⟩
        funext j
        have e₁ : (fun j => relab c σ (Uw.e j).1 (u : E) * Ha.Pw w₁ v j) = Ha.Pw w₁ (u • v) :=
          funext fun j => (hlin' u v j).symm
        rw [e₁, LinearEquiv.coe_coe, ← hP, ← hP, map_smul, hlin]) (relab c σ τ) (Ha.Pw w₁ t)
      simp only [(ArchLen.relab_inj c σ).eq_iff, LinearEquiv.coe_coe] at this hz'
      rw [hP, ← this, ← map_smul, hz', hPw t (hy t ht0)]
      congr 1
      funext j
      simp
    obtain ⟨τ', hτ'⟩ : ∃ τ' : (U.X k).Ψ, τ'.1 = relab c σ τ ∨ conjEmb τ'.1 = relab c σ τ := by
      by_cases hm : relab c σ τ ∈ (U.X k).Ψ
      · exact ⟨⟨_, hm⟩, Or.inl rfl⟩
      · refine ⟨⟨conjEmb (relab c σ τ), ?_⟩, Or.inr hcc⟩
        by_contra h'
        exact hm (((U.X k).cmType _).2 h')
    have key := htor (gm t) htξ τ τ' hτ'
    rw [htt] at key
    have hs : ∀ (q : ℂ) (u : Fin Uw.g → ℂ), (hermForm Hm (q • u) (q • u)).re = ‖q‖ ^ 2 * (hermForm Hm u u).re :=
      fun q u => by
        rw [← Complex.re_ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        simp only [hermForm, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        congr 1
        rw [Complex.star_def]; ring
    have hn : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      simp [abs_of_pos Real.pi_pos]
    rw [hLz, hs, hn]
    have hπ := Real.pi_gt_three
    have h1 : Real.pi * (2 * Real.pi)⁻¹ ^ 2 ≤ 1 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith
    have h2 : (0 : ℝ) ≤ Real.pi * (2 * Real.pi)⁻¹ ^ 2 := by positivity
    have h3 : ep⁻¹ ≤ max 1 ep⁻¹ := le_max_right _ _
    have h4 : max 1 ep⁻¹ ≤ (La * Real.sqrt (max 1 ep⁻¹) * 1) ^ 2 := by
      rw [_root_.mul_one, mul_pow, Real.sq_sqrt (by positivity)]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hLa)
    refine le_trans ?_ (h3.trans h4)
    rw [← _root_.mul_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ h2).trans (mul_le_of_le_one_left (inv_pos.2 hep).le h1)
    convert key
  | some m =>
    obtain ⟨w, hw₁, hw₂⟩ := s.eta τ i m hk
    have htw : IsTangent w := by
      obtain ⟨w', hw1, hw2⟩ := s.L_good.2.2.1 m
      obtain rfl : w = w' := by
        refine Over.OverMorphism.ext (s.good.2.2.2.1.1.1.hom_ext ?_ ((Over.w w).trans (Over.w w').symm))
        unfold LamLetters.IsLetter at hw₁ hw1
        cases hq : s.L.src m with
        | inl q => rw [hq] at hw₁ hw1; exact hw₁.trans hw1.symm
        | inr q => rw [hq] at hw₁ hw1; exact hw₁.trans hw1.symm
      exact GlobalTheory.Reg.isTangent_of_isLieComb s.basis.1 hw2
    have hpos : 0 < (s.L.ℓ m).n em := by
      have := s.L_good.2.2.2 m
      cases hq : s.L.src m with
      | inl q => rw [hq] at this; exact this ▸ (s.good.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q.2).1.2 em
      | inr q => rw [hq] at this; exact this ▸ (s.good.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q.2).1.2 em
    obtain ⟨wC, hwC, htC⟩ := exists_vec p w htw
    obtain ⟨hc, -⟩ := (TauCanPull.tauCan_iff_of_isPullDeg hK K₁ ℂ em a.D₀ aC.D₀ p n' em.injective a.bimult
      aC.bimult).1 s.tau
    obtain ⟨sC, hsC⟩ := exists_isSplit hK ℂ aC.D₀ n' s.n_pos hc
    have hsc := isPull_scale p (SplitBC.split_baseChange hK K₁ ℂ em a.D₀ aC.D₀ p n' s.sB sC em.injective s.split hsC
      w wC hwC).2 hL hw₂
    rw [map_inv₀, map_natCast] at hsc
    obtain ⟨V, hV, hV'⟩ := AbelianLetters.exists_subspace_isometric hK.laws hK.laws2 E H Dw l Xo c σ O β Y aC χ W _ _
      Uw.F Ha n' sC s.n_pos hsC.1 hsC.2.1 hsC.2.2
    obtain ⟨hzV, hlen⟩ := hV' wC eC z htC hsc hz
    obtain ⟨y, hy₁, hy₂⟩ := ((NormTie.lengths_eq_norms hK E H Dw l c K₁ a e th jj n' La c₁ s em).2.2.2 aC.D₀ p).2
      m w wC hw₁ hwC
    obtain ⟨Hm₁, hh, hf⟩ := exists_pull_form Hm₀ hH₀.1 L.toLinearMap
    simp only [LinearEquiv.coe_coe] at hf
    have hy₃ := hlen w₁ Hm₁ y hw ⟨hh, fun u hu => hf u u ▸ hH₀.2.1 _ (L.map_ne_zero_iff.2 hu), fun u v => by
      rw [hf, ← hP, ← hP, hH₀.2.2, hEF]⟩ hy₁
    have horth : ∀ v, Ha.y v = 0 → herm (U.X k).Gm (Uw.φ k (gm v) : Fin r → E) ξ' = 0 := fun v hv => by
      have := eq_zero_of_trace (x := cc (-(U.X k).ξ0) * herm (U.X k).Gm (Uw.φ k (gm v) : Fin r → E) ξ') fun u => by
        have e₁ := Uw.iso k (gm t) (gm (u • v))
        rw [hEF, ht0 _ (by rw [map_smul, hv, smul_zero]), htξ, map_smul, map_smul] at e₁
        have s1 : ((u • Uw.φ k (gm v) : (U.X k).Λ) : Fin r → E) = (u : E) • (Uw.φ k (gm v) : Fin r → E) := rfl
        rw [s1, herm_swap, ArchLen.herm_smul_left] at e₁
        have e₂ := Algebra.trace_eq_of_algEquiv ((IsCMField.complexConj E).restrictScalars ℚ)
          ((u : E) * (cc (-(U.X k).ξ0) * herm (U.X k).Gm (Uw.φ k (gm v) : Fin r → E) ξ'))
        rw [← e₂]
        refine Eq.trans ?_ (e₁.symm.trans (by simp))
        congr 1
        simp only [cc, AlgEquiv.coe_restrictScalars', map_mul, IsCMField.complexConj_apply_apply]
        ring
      exact (mul_eq_zero.1 this).resolve_left
        ((map_ne_zero (IsCMField.complexConj E)).2 (neg_ne_zero.2 (U.X k).ξ0_ne))
    have hsame := hab (V.map L.toLinearMap) (by
      rintro _ ⟨u, hu, rfl⟩
      refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (L.toLinearMap.restrictScalars ℝ) (hV u hu))
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨gm v, horth v hv, by rw [hP, hPw v hv]; rfl⟩) (L z) ⟨z, hzV, rfl⟩
    rw [hsame, ← hf, mul_right_comm]
    have hLa' : 0 < La := one_pos.trans_le hLa
    exact le_sq_of_log (mul_pos hLa' hpos) hm (hy₃ ▸ hy₂ hLa')
