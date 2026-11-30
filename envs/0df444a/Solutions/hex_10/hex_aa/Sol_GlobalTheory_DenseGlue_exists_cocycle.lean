-- Prove2me | solution 1 for GlobalTheory.DenseGlue.exists_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:01:59.302134+00:00
-- url     : https://prove2.me/submissions/af48a5b8-9dd2-4e6f-91ae-5ed4e3f2aef7

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoNormalisedAlongSectionRetract
import Definitions.hex_d2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDvrOfCover
import Theorems.hex_40.hex_7c.Thm_GlobalTheory_DenseGlue_gm_mul_of_dense
import Theorems.hex_de.hex_03.Thm_GlobalTheory_DenseGlue_exists_cmp_ext
import Theorems.hex_bb.hex_50.Thm_GlobalTheory_DenseGlue_exists_cmp_comp
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_DenseGlue_gm_self_of_isOn
import Theorems.hex_1e.hex_97.Thm_GlobalTheory_Cartier_IsRegularFn_mul_right_cancel
import Theorems.hex_a0.hex_11.Thm_GlobalTheory_PicGlue_germ_pull_eq_stalkMap
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace Opposite GlobalTheory.GenericExtend GlobalTheory.PicGlue
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.DenseGlue
namespace GlobalTheory.DenseGlue
theorem _root_.solution {X P : Scheme.{0}} [IsLocallyNoetherian X] [GlobalTheory.IsNormalScheme X] [IsReduced X] (U : X.Opens)
    [IsDominant U.ι] (p : P ⟶ X) [Smooth p] [GeometricallyIntegral p] {e : X ⟶ P} (he : e ≫ p = 𝟙 X)
    {L₀ : LB P} (h₀ : IsOn (p ⁻¹ᵁ U) L₀) (r₀ : RigD e L₀) {Ix : Type} (V : Ix → X.Opens) (L : Ix → LB P)
    (hL : ∀ i, IsOn (p ⁻¹ᵁ V i) (L i)) (r : ∀ i, RigD e (L i)) (v : ∀ i, Cmp (p ⁻¹ᵁ (V i ⊓ U)) (L i) L₀)
    (hv : ∀ i, IsoOn _ (L i) L₀ (v i)) (hn : ∀ i, PicGlue.Norm e _ (L i) L₀ (v i) (r i) r₀) :
    ∃ w : ∀ i k, Cmp (p ⁻¹ᵁ V i ⊓ p ⁻¹ᵁ V k) (L i) (L k), (∀ i k, IsoOn _ (L i) (L k) (w i k)) ∧
      ∀ (i j k : Ix) (x : P) (a : (L i).ι) (b : (L j).ι) (c : (L k).ι), x ∈ (L i).U a → x ∈ (L j).U b →
        x ∈ (L k).U c → gm (𝟙 P) x _ (w i j a b) * gm (𝟙 P) x _ (w j k b c) = gm (𝟙 P) x _ (w i k a c) := by
  have hm : ∀ i a, ∀ x ∈ p ⁻¹ᵁ U, x ∈ (L i).U a → x ∈ p ⁻¹ᵁ (V i ⊓ U) := fun i a x hx ha ↦ ⟨(hL i).le a ha, hx⟩
  choose u hu using fun i k ↦ exists_cmp_comp h₀ (v i) (v k) (hv i) (hv k) (hm i) (hm k)
    (gm_self_of_isOn (hL i)) (gm_self_of_isOn (hL k))
  have hui : ∀ i k, IsoOn _ (L i) (L k) (u i k) := fun i k x hx a a' b b' ha ha' hb hb' ↦ by
    obtain ⟨d, hd⟩ := h₀.cov x hx
    have k₁ := hv i x (hm i a x hx ha) a a' d d ha ha' hd hd
    have k₂ := hv k x (hm k b x hx hb) b b' d d hb hb' hd hd
    rw [gm_self_of_isOn h₀ d x hd, mul_one] at k₁ k₂
    have e₁ := hu i k x hx a b d ha hb hd
    have e₂ := hu i k x hx a' b' d ha' hb' hd
    apply mul_right_cancel (b := gm (𝟙 P) x _ (v k b' d))
    rw [mul_assoc, ← k₂, e₁, mul_assoc, e₂, k₁]
  have hun : ∀ i k, PicGlue.Norm e _ (L i) (L k) (u i k) (r i) (r k) := fun i k y a b hy ha hb ↦ by
    obtain ⟨d, hd⟩ := h₀.cov _ hy
    have k₁ := hn i y a d (hm i a _ hy ha) ha hd
    have k₂ := hn k y b d (hm k b _ hy hb) hb hd
    have e₁ := congrArg (Units.map (e.stalkMap y).hom.toMonoidHom) (hu i k _ hy a b d ha hb hd)
    rw [map_mul, ← germ_pull_eq_stalkMap e y (p ⁻¹ᵁ U ⊓ ((L i).U a ⊓ (L k).U b)) ⟨hy, ha, hb⟩,
      ← germ_pull_eq_stalkMap e y (p ⁻¹ᵁ (V k ⊓ U) ⊓ ((L k).U b ⊓ L₀.U d)) ⟨hm k b _ hy hb, hb, hd⟩,
      ← germ_pull_eq_stalkMap e y (p ⁻¹ᵁ (V i ⊓ U) ⊓ ((L i).U a ⊓ L₀.U d)) ⟨hm i a _ hy ha, ha, hd⟩] at e₁
    rw [← k₁, ← k₂, ← e₁, mul_assoc]
  choose w hw using fun i k ↦ exists_cmp_ext U p he (hL i) (hL k) (u i k) (hui i k) (r i) (r k) (hun i k)
    (p ⁻¹ᵁ V i ⊓ p ⁻¹ᵁ V k)
  refine ⟨w, fun i k x hx a a' b b' ha ha' hb hb' ↦ ?_, fun i j k x a b c ha hb hc ↦ ?_⟩
  · refine gm_mul_of_dense U p _ _ _ _ (fun z hz h₁ h₂ h₃ h₄ ↦ ?_) x ⟨hx, ha, hb⟩ ⟨hb, hb'⟩ ⟨ha, ha'⟩
      ⟨hx, ha', hb'⟩
    rw [hw i k z hz a b h₁.1 h₁.2.1 h₁.2.2, hw i k z hz a' b' h₄.1 h₄.2.1 h₄.2.2]
    exact hui i k z hz a a' b b' h₃.1 h₃.2 h₂.1 h₂.2
  · have := gm_mul_of_dense U p (w i j a b) (w j k b c) (w i k a c) (1 : Γ(P, ⊤)ˣ) (fun z hz h₁ h₂ h₃ _ ↦ by
      obtain ⟨d, hd⟩ := h₀.cov z hz
      rw [map_one, mul_one, hw i j z hz a b h₁.1 h₁.2.1 h₁.2.2, hw j k z hz b c h₂.1 h₂.2.1 h₂.2.2,
        hw i k z hz a c h₃.1 h₃.2.1 h₃.2.2]
      apply mul_right_cancel (b := gm (𝟙 P) z _ (v k c d))
      rw [mul_assoc, hu j k z hz b c d h₂.2.1 h₂.2.2 hd, hu i j z hz a b d h₁.2.1 h₁.2.2 hd,
        hu i k z hz a c d h₃.2.1 h₃.2.2 hd]) x
      ⟨⟨(hL i).le a ha, (hL j).le b hb⟩, ha, hb⟩ ⟨⟨(hL j).le b hb, (hL k).le c hc⟩, hb, hc⟩
      ⟨⟨(hL i).le a ha, (hL k).le c hc⟩, ha, hc⟩ trivial
    rwa [map_one, mul_one] at this
end GlobalTheory.DenseGlue
