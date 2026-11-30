-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.Roots.point_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:29:48.364859+00:00
-- url     : https://prove2.me/submissions/5b5fc03c-2b1c-4afa-aecb-9dcdea432bbf

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
import Definitions.hex_ee.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorRatioRegularOfInverseStatement
import Definitions.hex_d7.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProdIicBlockDiagDetFactorsStatement
import Definitions.hex_19.hex_68.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EqNegSumIicDifferencesStatement
import Definitions.hex_ad.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RatioSuccessiveNonzeroRegularStatement
import Definitions.hex_97.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ModelMonomialWeightProductStatement
import Definitions.hex_9e.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameTwistCompatStatement
import Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameTwistDegreeStatement
import Definitions.hex_44.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameHeightFormula
import Theorems.hex_0d.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Roots_unit_mul
import Theorems.hex_90.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Roots_span_eq_of_unit
import Theorems.hex_c8.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Roots_chart_block
import Theorems.hex_a2.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Roots_step_unit
import Theorems.hex_77.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Roots_rootLat_gen
import Theorems.hex_83.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_LatModel_dominates_regAt
import Theorems.hex_e5.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_LatModel_dominates_spec
import Theorems.hex_a0.hex_b5.Thm_GlobalTheory_T_hodgeCpt_frame_twist_compat
import Theorems.hex_c2.hex_94.Thm_GlobalTheory_T_hodgeCpt_frame_twist_degree
import Theorems.hex_3e.hex_12.Thm_GlobalTheory_T_model_monomial_weight_product
import Theorems.hex_f0.hex_f7.Thm_GlobalTheory_T_prod_Iic_blockDiag_det_factors
import Theorems.hex_29.hex_42.Thm_GlobalTheory_T_ratio_successive_nonzero_regular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Roots
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Roots
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ}
    {Ω : Type} [Field Ω] [CharZero Ω] {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)]
    {x₀ : (Σ k, J₀ k) → Ω} {𝔐 : HodgeCpt Y S x₀} {bW : WBases 𝔐} {bO : OmBases 𝔐}
    {n m : CMType H ⊕ CMType H → ℕ} {φ : ∀ s, Fin (n s) → Module.Dual Ω (EE 𝔐)}
    (hF : FormsOK 𝔐 bW bO m φ) (h : ModelOK (aOf 𝔐 bW bO φ) x₀ m)
    {𝔐' : HodgeCpt Y S (yv (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀)} {pr : 𝔐'.X ⟶ 𝔐.X} {j : 𝔐.Li →+ 𝔐'.Li}
    {Fl : 𝔐'.Flag} (hO : HodgeOver 𝔐' 𝔐 pr (algebraMap Ω (GenField Ω (rk (CMType H) D.p D.q))) j)
    (hV : ∀ s, 𝔐'.V s = (𝔐.V s).pull 𝔐'.ξ pr j) (hC : ColFlags 𝔐 bW bO j Fl)
    (τ : CMType H) (i : Fin (D.p + D.q)) (p' : Cpt 𝔐'.ξ) (cc : ∀ k, idx (p := D.p) (q := D.q) J₀ n k)
    (hc : InChart 𝔐'.ξ (seg (yv (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀)) cc p') :
    Fl.rootLat (τ, i) p' = Submodule.span (regAt 𝔐'.ξ p')
      {(∏ k, yv (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀ ⟨k, cc k⟩ ^
        (if h0 : (i : ℕ) = 0 then -(model (aOf 𝔐 bW bO φ) x₀ m h).dy (τ, i)
          else (model (aOf 𝔐 bW bO φ) x₀ m h).dy (τ, ⟨(i : ℕ) - 1, by have := i.2; omega⟩) -
            (model (aOf 𝔐 bW bO φ) x₀ m h).dy (τ, i)) k)} := by
  let yc : K₀ ⊕ StepIx (CMType H) D.p D.q → (GenField Ω (rk (CMType H) D.p D.q)) := fun k => yv (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀ ⟨k, cc k⟩
  obtain ⟨hY, hR⟩ := chart_block hc
  have hp : genPt 𝔐.ξ ⤳ pr p'.1 := LatModel.dominates_spec hO.1 p'
  obtain ⟨c₁, hc₁⟩ := 𝔐.tie.cover ⟨pr p'.1, hp⟩
  have hc₁' : InChart 𝔐.ξ (seg x₀) c₁ ⟨pr p'.1, hp⟩ := hc₁
  let Xb : (GenField Ω (rk (CMType H) D.p D.q)) := ∏ k, yc (.inl k)
  let Xc : (GenField Ω (rk (CMType H) D.p D.q)) := algebraMap Ω (GenField Ω (rk (CMType H) D.p D.q)) (seg x₀ c₁)
  have hXb : Xb = algebraMap Ω (GenField Ω (rk (CMType H) D.p D.q)) (seg x₀ fun k => cc (.inl k)) := by
    simp only [Xb, map_prod]; rfl
  have hXc : Xc = ∏ k, yv (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀ ⟨.inl k, c₁ k⟩ := by
    simp only [Xc, map_prod]; rfl
  have hXc0 : Xc ≠ 0 := (map_ne_zero _).2 hc₁.1
  have hXb0 : Xb ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hY _
  have hX : unitAt 𝔐'.ξ p' (Xb / Xc) := by
    refine ⟨div_ne_zero hXb0 hXc0, ?_, ?_⟩
    · rw [hXb, show Xc = algebraMap Ω (GenField Ω (rk (CMType H) D.p D.q)) (seg x₀ c₁) from rfl, ← map_div₀]
      exact LatModel.dominates_regAt hO.1 p' hp (hc₁'.2 _)
    · rw [inv_div, hXc, show Xb = ∏ k, yc (.inl k) from rfl, ← Finset.prod_div_distrib]
      exact prod_mem fun k _ => hR (.inl k) (c₁ k)
  obtain ⟨UW, CW, hUW, hBW, hCW, hLW, hGW⟩ := GlobalTheory.T.hodgeCpt_frame_twist_compat E H D l Xo c Y S Ω K₀ J₀ x₀ 𝔐 bW bO n m φ hF 𝔐' pr j Fl hO hV hC τ p' hp c₁ hc₁'
  obtain ⟨UO, CO, hUO, hBO, hCO, hLO, hGO⟩ := GlobalTheory.T.hodgeCpt_frame_twist_degree E H D l Xo c Y S Ω K₀ J₀ x₀ 𝔐 bW bO n m φ hF 𝔐' pr j Fl hO hV hC τ p' hp c₁ hc₁'
  let tW : Fin D.p → (GenField Ω (rk (CMType H) D.p D.q)) := fun l => UW l l
  let tO : Fin D.q → (GenField Ω (rk (CMType H) D.p D.q)) := fun l => UO l l
  have unitW : ∀ t : Fin D.p, unitAt 𝔐'.ξ p' ((∏ l : Fin ((t : ℕ) + 1), tW (Fin.castLE t.2 l)) *
      yc (.inr ⟨.inl τ, t⟩) / Xb ^ (((t : ℕ) + 1) * m (.inl τ))) := fun t =>
    step_unit (map_pow _ _ _) hUW hBW hCW hLW hX t (cc (.inr ⟨.inl τ, t⟩)) (hY (.inr ⟨.inl τ, t⟩))
      (hR (.inr ⟨.inl τ, t⟩))
  have unitO : ∀ t : Fin D.q, unitAt 𝔐'.ξ p' ((∏ l : Fin ((t : ℕ) + 1), tO (Fin.castLE t.2 l)) *
      yc (.inr ⟨.inr τ, t⟩) / Xb ^ (((t : ℕ) + 1) * m (.inr τ))) := fun t =>
    step_unit (map_pow _ _ _) hUO hBO hCO hLO hX t (cc (.inr ⟨.inr τ, t⟩)) (hY (.inr ⟨.inr τ, t⟩))
      (hR (.inr ⟨.inr τ, t⟩))
  let G : Fin (D.p + D.q) → (GenField Ω (rk (CMType H) D.p D.q)) := fun i =>
    if h : (i : ℕ) < D.p then tW ⟨i, h⟩ else tO ⟨(i : ℕ) - D.p, by have := i.2; omega⟩
  have hG1 : ∀ (i : Fin (D.p + D.q)) (h : (i : ℕ) < D.p), G i = tW ⟨i, h⟩ := fun i h => dif_pos h
  have hG2 : ∀ (i : Fin (D.p + D.q)) (h : D.p ≤ (i : ℕ)), G i = tO ⟨(i : ℕ) - D.p, by have := i.2; omega⟩ :=
    fun i h => dif_neg (not_lt.2 h)
  let Ee : Fin (D.p + D.q) → (GenField Ω (rk (CMType H) D.p D.q)) := fun i => ∏ k, yc k ^ (-((model (aOf 𝔐 bW bO φ) x₀ m h).dy (τ, i) k))
  have hEe : ∀ i, Ee i ≠ 0 := fun i => Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hY _)
  have hDE : ∀ i, unitAt 𝔐'.ξ p' ((∏ k ∈ Finset.Iic i, G k) / Ee i) := by
    intro i
    obtain ⟨e1, e2⟩ := GlobalTheory.T.model_monomial_weight_product (CMType H) D.p D.q Ω n (aOf 𝔐 bW bO φ) K₀ J₀ x₀ m h (GenField Ω (rk (CMType H) D.p D.q)) yc hY τ i
    obtain ⟨g1, g2⟩ := GlobalTheory.T.prod_Iic_blockDiag_det_factors (GenField Ω (rk (CMType H) D.p D.q)) D.p D.q tW tO G hG1 hG2 i
    by_cases hi : (i : ℕ) < D.p
    · have e : Ee i = _ := e1 hi
      rw [e, g1 hi]
      have := unitW ⟨i, hi⟩
      have hy : yc (.inr ⟨.inl τ, ⟨i, hi⟩⟩) ≠ 0 := hY _
      convert this using 1
      exact div_div_eq_mul_div _ _ _
    · have hi' := not_lt.1 hi
      have e : Ee i = _ := e2 hi'
      rw [e, g2 hi', div_div_eq_mul_div, pow_add, mul_mul_mul_comm, mul_div_mul_comm]
      have hl : (i : ℕ) - D.p < D.q := by have := i.2; omega
      refine unit_mul ?_ (unitO ⟨(i : ℕ) - D.p, hl⟩)
      by_cases h0 : 0 < D.p
      · rw [dif_pos h0]
        have e1 : D.p - 1 + 1 = D.p := by omega
        have := unitW ⟨D.p - 1, by omega⟩
        have eP : (∏ l : Fin (D.p - 1 + 1), tW (Fin.castLE (by omega) l)) = ∏ l, tW l :=
          Fintype.prod_equiv (finCongr e1) _ _ fun l => congrArg tW (Fin.ext rfl)
        have eX : (D.p - 1 + 1) * m (.inl τ) = D.p * m (.inl τ) := by rw [e1]
        simp only [eP, eX] at this
        exact this
      · rw [dif_neg h0]
        have hp0 : D.p = 0 := by omega
        have eX : D.p * m (.inl τ) = 0 := by rw [hp0, zero_mul]
        haveI : IsEmpty (Fin D.p) := by rw [hp0]; infer_instance
        rw [eX, pow_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one, div_one]
        exact ⟨one_ne_zero, one_mem _, by simp⟩
  have hT := GlobalTheory.T.ratio_successive_nonzero_regular (GenField Ω (rk (CMType H) D.p D.q)) (regAt 𝔐'.ξ p') _ G Ee hEe hDE i
  have hW : (∏ k, yv (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀ ⟨k, cc k⟩ ^
        (if h0 : (i : ℕ) = 0 then -(model (aOf 𝔐 bW bO φ) x₀ m h).dy (τ, i)
          else (model (aOf 𝔐 bW bO φ) x₀ m h).dy (τ, ⟨(i : ℕ) - 1, by have := i.2; omega⟩) - (model (aOf 𝔐 bW bO φ) x₀ m h).dy (τ, i)) k) =
      if h0 : (i : ℕ) = 0 then Ee i else Ee i / Ee ⟨(i : ℕ) - 1, by have := i.2; omega⟩ := by
    by_cases h0 : (i : ℕ) = 0
    · simp only [dif_pos h0]
      rfl
    · simp only [dif_neg h0]
      show _ = (∏ k, yc k ^ (-((model (aOf 𝔐 bW bO φ) x₀ m h).dy (τ, i) k))) / ∏ k, yc k ^ (-((model (aOf 𝔐 bW bO φ) x₀ m h).dy (τ, ⟨(i : ℕ) - 1, by have := i.2; omega⟩) k))
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Pi.sub_apply, ← zpow_sub₀ (hY k)]
      congr 1
      ring
  have hroot : Fl.rootLat (τ, i) p' = Submodule.span (regAt 𝔐'.ξ p') {G i} := by
    by_cases hi : (i : ℕ) < D.p
    · rw [rootLat_gen Fl (τ, i) p' (q := ⟨.inl τ, ⟨i, hi⟩⟩) (by simp [HodgeCpt.rootIdx, hi]) (hGW ⟨i, hi⟩),
        hG1 i hi]
      simp [HodgeCpt.rootSgn, hi]
      rfl
    · have hi' := not_lt.1 hi
      have hl : (i : ℕ) - D.p < D.q := by have := i.2; omega
      rw [rootLat_gen Fl (τ, i) p' (q := ⟨.inr τ, (⟨(i : ℕ) - D.p, hl⟩ : Fin D.q).rev⟩) (by
        simp only [HodgeCpt.rootIdx, dif_neg hi]
        congr 1
        apply Fin.ext
        simp [Fin.val_rev]
        omega) (hGO ⟨(i : ℕ) - D.p, hl⟩), hG2 i hi']
      simp [HodgeCpt.rootSgn, hi]
      rfl
  rw [hroot, hW]
  exact span_eq_of_unit hT
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Roots
