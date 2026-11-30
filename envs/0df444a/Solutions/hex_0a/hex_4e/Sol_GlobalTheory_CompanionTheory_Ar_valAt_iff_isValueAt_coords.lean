-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.valAt_iff_isValueAt_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:06:21.392066+00:00
-- url     : https://prove2.me/submissions/e0723569-4532-452b-861e-a8420ea44a63

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_5a.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAt
import Theorems.hex_44.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_TieValue_val_mul
import Theorems.hex_0f.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_TieValue_val_int
import Theorems.hex_46.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_TieValue_val_unique
import Theorems.hex_2d.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_TieValue_val_inv
import Theorems.hex_22.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_TieValue_val_eval
import Theorems.hex_76.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_TieValue_eval_scale
import Theorems.hex_ee.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_TieValue_chartMonomial_homog
import Theorems.hex_08.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_TieValue_eval_chartMonomial
import Theorems.hex_48.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_TieValue_chart_form
import Theorems.hex_f5.hex_5a.Thm_GlobalTheory_T_regAt_iff_chart_localization
import Theorems.hex_21.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_mul_0d39b8f19b1f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open TieValue
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω), CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) → ∀ (z : Spec (CommRingCat.of ℂ) ⟶ X) (w : (Σ k, J k) → ℂ), genPt ξ ⤳ centre z → CoordsAt ξ y z w → ∀ (a : Ω) (v : ℂ), ValAt ξ z a v ↔ GroundTheory.Heights₂.Heights.LowerBoundFree.IsValueAt y a w v := by
  intro X Ω _ ξ K _ J _ y tie z w hgen hw a v
  classical
  have hinj := tie.gen.inj
  choose c hc using hw.1
  have hy : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => (hw.2 k (c k) (hc k)).1
  have hwc : ∀ k, w ⟨k, c k⟩ ≠ 0 := fun k => (hc k).ne_zero
  let u : (Σ k, J k) → Ω := fun p => y p / y ⟨p.1, c p.1⟩
  let e : (Σ k, J k) → ℂ := fun p => w p / w ⟨p.1, c p.1⟩
  have hu1 : ∀ k, u ⟨k, c k⟩ = 1 := fun k => div_self (hy k)
  have he1 : ∀ k, e ⟨k, c k⟩ = 1 := fun k => div_self (hwc k)
  have hue : ∀ p, ValAt ξ z (u p) (e p) := by
    rintro ⟨k, i⟩
    obtain ⟨r, hr, hwr⟩ := (hw.2 k (c k) (hc k)).2 i
    have hre : e ⟨k, i⟩ = r := by
      show w ⟨k, i⟩ / w ⟨k, c k⟩ = r
      rw [hwr, mul_div_assoc, div_self (hwc k), _root_.mul_one]
    rw [hre]
    exact hr
  have scaleY : ∀ {G : ReciprocityTheory.ChartRestriction.G.Geo.MRing J} {d : K → ℕ}, IsMultiHomog G d →
      MvPolynomial.aeval y G = (∏ k, y ⟨k, c k⟩ ^ d k) * MvPolynomial.eval₂ (Int.castRingHom Ω) u G := by
    intro G d hG
    rw [← eval_scale u (fun k => y ⟨k, c k⟩) hG, MvPolynomial.aeval_def, algebraMap_int_eq]
    congr 1
    funext p
    exact (mul_div_cancel₀ _ (hy p.1)).symm
  have scaleW : ∀ {G : ReciprocityTheory.ChartRestriction.G.Geo.MRing J} {d : K → ℕ}, IsMultiHomog G d →
      MvPolynomial.eval w (MvPolynomial.map (Int.castRingHom ℂ) G) =
        (∏ k, w ⟨k, c k⟩ ^ d k) * MvPolynomial.eval₂ (Int.castRingHom ℂ) e G := by
    intro G d hG
    rw [← eval_scale e (fun k => w ⟨k, c k⟩) hG, MvPolynomial.eval_map]
    congr 1
    funext p
    exact (mul_div_cancel₀ _ (hwc p.1)).symm
  have hM : ∀ d : K → ℕ, (∏ k, y ⟨k, c k⟩ ^ d k) ≠ 0 := fun d =>
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hy k)
  have hMw : ∀ d : K → ℕ, (∏ k, w ⟨k, c k⟩ ^ d k) ≠ 0 := fun d =>
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hwc k)
  have hval := fun G => val_eval hgen hue G
  constructor
  · intro hv
    let p : Cpt ξ := ⟨centre z, hgen⟩
    have hchart : InChart ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) c p := by
      refine ⟨Finset.prod_ne_zero_iff.mpr fun k _ => hy k, fun c' => ?_⟩
      have h1 : (∏ k, y ⟨k, c' k⟩) / ∏ k, y ⟨k, c k⟩ =
          MvPolynomial.eval₂ (Int.castRingHom Ω) u (chartMonomial c' fun _ => 1) := by
        simp [chartMonomial, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_X, Finset.prod_div_distrib, u]
      show (∏ k, y ⟨k, c' k⟩) / ∏ k, y ⟨k, c k⟩ ∈ regAt ξ p
      rw [h1]
      obtain ⟨_, s, hs, _⟩ := hval (chartMonomial c' fun _ => 1)
      exact ⟨s, hs⟩
    have ha : a ∈ regAt ξ p := by
      obtain ⟨_, s, hs, _⟩ := hv
      exact ⟨s, hs⟩
    obtain ⟨s, hs, hunit, hsa⟩ := (GlobalTheory.T.regAt_iff_chart_localization X Ω ξ ℤ _ _ tie c p hchart a).mp ha
    obtain ⟨ds, Gs, hGs, hsG⟩ := chart_form y c hy hs
    obtain ⟨dt, Gt, hGt, htG⟩ := chart_form y c hy hsa
    have hVs : ValAt ξ z s (MvPolynomial.eval₂ (Int.castRingHom ℂ) e Gs) := by
      have := hval Gs
      rwa [show MvPolynomial.eval₂ (Int.castRingHom Ω) u Gs = s from hsG] at this
    have hVt : ValAt ξ z (s * a) (MvPolynomial.eval₂ (Int.castRingHom ℂ) e Gt) := by
      have := hval Gt
      rwa [show MvPolynomial.eval₂ (Int.castRingHom Ω) u Gt = s * a from htG] at this
    have hr : MvPolynomial.eval₂ (Int.castRingHom ℂ) e Gs ≠ 0 := by
      intro h0
      obtain ⟨q, hq⟩ := hunit.2.2
      have hV' : ValAt ξ z s⁻¹ ((Scheme.stalkClosedPointTo z).hom q) := ⟨hgen, q, hq, rfl⟩
      have h1 := val_mul hVs hV'
      rw [mul_inv_cancel₀ hunit.1, h0, zero_mul] at h1
      have h2 : ValAt ξ z (1 : Ω) (1 : ℂ) := by simpa using val_int (ξ := ξ) (z := z) hgen 1
      exact zero_ne_one (val_unique hinj h1 h2)
    have hre : MvPolynomial.eval₂ (Int.castRingHom ℂ) e Gt =
        MvPolynomial.eval₂ (Int.castRingHom ℂ) e Gs * v := val_unique hinj hVt (val_mul hVs hv)
    have hg : IsMultiHomog (Gt * chartMonomial c ds) (dt + ds) :=
      GroundTheory.Heights₂.Heights.LowerBoundFree.isMultiHomog_mul hGt (chartMonomial_homog c ds)
    have hh : IsMultiHomog (Gs * chartMonomial c dt) (dt + ds) := by
      rw [add_comm dt ds]
      exact GroundTheory.Heights₂.Heights.LowerBoundFree.isMultiHomog_mul hGs (chartMonomial_homog c dt)
    have ug : MvPolynomial.eval₂ (Int.castRingHom Ω) u (Gt * chartMonomial c ds) = s * a := by
      rw [MvPolynomial.eval₂_mul, eval_chartMonomial u c ds hu1, _root_.mul_one]
      exact htG
    have uh : MvPolynomial.eval₂ (Int.castRingHom Ω) u (Gs * chartMonomial c dt) = s := by
      rw [MvPolynomial.eval₂_mul, eval_chartMonomial u c dt hu1, _root_.mul_one]
      exact hsG
    have eg : MvPolynomial.eval₂ (Int.castRingHom ℂ) e (Gt * chartMonomial c ds) =
        MvPolynomial.eval₂ (Int.castRingHom ℂ) e Gs * v := by
      rw [MvPolynomial.eval₂_mul, eval_chartMonomial e c ds he1, _root_.mul_one, hre]
    have eh : MvPolynomial.eval₂ (Int.castRingHom ℂ) e (Gs * chartMonomial c dt) =
        MvPolynomial.eval₂ (Int.castRingHom ℂ) e Gs := by
      rw [MvPolynomial.eval₂_mul, eval_chartMonomial e c dt he1, _root_.mul_one]
    refine ⟨dt + ds, Gt * chartMonomial c ds, Gs * chartMonomial c dt, hg, hh, ?_, ?_, ?_, ?_⟩
    · rw [scaleY hh, uh]
      exact mul_ne_zero (hM _) hunit.1
    · rw [scaleY hg, scaleY hh, ug, uh]
      ring
    · rw [scaleW hh, eh]
      exact mul_ne_zero (hMw _) hr
    · rw [scaleW hg, scaleW hh, eg, eh, mul_div_mul_left _ _ (hMw _), mul_div_cancel_left₀ _ hr]
  · rintro ⟨d, g, h, hg, hh, hyh, hgh, hwh, rfl⟩
    have hu : MvPolynomial.eval₂ (Int.castRingHom Ω) u h ≠ 0 := by
      intro h0
      exact hyh (by rw [scaleY hh, h0, mul_zero])
    have he : MvPolynomial.eval₂ (Int.castRingHom ℂ) e h ≠ 0 := by
      intro h0
      exact hwh (by rw [scaleW hh, h0, mul_zero])
    have ha : a = MvPolynomial.eval₂ (Int.castRingHom Ω) u g *
        (MvPolynomial.eval₂ (Int.castRingHom Ω) u h)⁻¹ := by
      rw [scaleY hg, scaleY hh] at hgh
      have h1 : MvPolynomial.eval₂ (Int.castRingHom Ω) u g =
          a * MvPolynomial.eval₂ (Int.castRingHom Ω) u h :=
        mul_left_cancel₀ (hM d) (by rw [hgh]; ring)
      rw [h1, _root_.mul_assoc, mul_inv_cancel₀ hu, _root_.mul_one]
    have hv : MvPolynomial.eval w (MvPolynomial.map (Int.castRingHom ℂ) g) /
        MvPolynomial.eval w (MvPolynomial.map (Int.castRingHom ℂ) h) =
        MvPolynomial.eval₂ (Int.castRingHom ℂ) e g * (MvPolynomial.eval₂ (Int.castRingHom ℂ) e h)⁻¹ := by
      rw [scaleW hg, scaleW hh, mul_div_mul_left _ _ (hMw _), div_eq_mul_inv]
    rw [hv, ha]
    exact val_mul (hval g) (val_inv (hval h) he)
end GlobalTheory.CompanionTheory.Ar
