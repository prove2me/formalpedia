-- Prove2me | solution 1 for GlobalTheory.GalTrace.valR_secTrace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:33:01.160589+00:00
-- url     : https://prove2.me/submissions/37065327-f3b3-48ff-8f5d-3f898d9fd940

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_98.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgeTraceHodgePull
import Theorems.hex_d6.hex_84.Thm_GlobalTheory_GalTrace_etTrace_eq_sum
import Theorems.hex_36.hex_e0.Thm_GlobalTheory_Points_ext_of_valR
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR KaehlerDifferential GlobalTheory.W1
set_option autoImplicit false
open Opposite TensorProduct Limits GlobalTheory.Points
noncomputable section
open GlobalTheory GlobalTheory.GalTrace
namespace GlobalTheory.GalTrace
theorem _root_.solution {k : Type} [CommRing k] {Z Y : Scheme.{0}} (s : Z ⟶ Sp k) (s' : Y ⟶ Sp k)
    (c : Y ⟶ Z) [IsFinite c] [Etale c] {U : Z.Opens} (hU : IsAffineOpen U) (z : Sp ℂ ⟶ Z)
    (hz : ⊤ ≤ z ⁻¹ᵁ U) {ι : Type} (R : Finset ι) (y : ι → (Sp ℂ ⟶ Y)) (hy : ∀ r, y r ≫ c = z)
    (hinj : Set.InjOn y R) (hsurj : ∀ t : Sp ℂ ⟶ Y, t ≫ c = z → ∃ r ∈ R, y r = t)
    (b : Sec s' (c ⁻¹ᵁ U)) :
    valR z U (secTrace s s' hU b) = ∑ r ∈ R, valR (y r) (c ⁻¹ᵁ U) b := by
  letI := secAlg s s' c U
  haveI := sec_finite (s := s) (s' := s') (f := c) hU
  haveI := sec_etale (s := s) (s' := s') (f := c) hU
  letI : Algebra (Sec s U) ℂ := RingHom.toAlgebra (R := Sec s U) (valMap z U hz).hom
  have hm : ∀ r, ⊤ ≤ y r ⁻¹ᵁ (c ⁻¹ᵁ U) := fun r ↦ by
    rw [← Scheme.Hom.comp_preimage, hy r]; exact hz
  let τ : ι → (Sec s' (c ⁻¹ᵁ U) →ₐ[Sec s U] ℂ) := fun r ↦
    { (valMap (y r) (c ⁻¹ᵁ U) (hm r)).hom with
      commutes' := fun a ↦ ((valR_eq (y r) _ (hm r) _).symm.trans (valR_comp (y r) c U a).symm).trans
        (by rw [hy r]; exact valR_eq z U hz a) }
  have hτ : ∀ r (b : Sec s' (c ⁻¹ᵁ U)), τ r b = valR (y r) (c ⁻¹ᵁ U) b :=
    fun r b ↦ (valR_eq (y r) _ (hm r) b).symm
  have key := etTrace_eq_sum R τ (fun r hr r' hr' e ↦ hinj hr hr'
    (ext_of_valR (hU.preimage c) (hm r) (hm r') fun b ↦
      (hτ r b).symm.trans ((AlgHom.congr_fun e b).trans (hτ r' b)))) (fun t ↦ ?_) b
  · exact (valR_eq z U hz _).trans (key.trans (Finset.sum_congr rfl fun r _ ↦ hτ r b))
  · let φ : Γ(Y, c ⁻¹ᵁ U) ⟶ CommRingCat.of ℂ := CommRingCat.ofHom t.toRingHom
    have h1 := le_preimage_specMap_fromSpec (hU.preimage c) φ
    have h2 : ∀ b : Γ(Y, c ⁻¹ᵁ U),
        valR (Spec.map φ ≫ (hU.preimage c).fromSpec) (c ⁻¹ᵁ U) b = t b := fun b ↦ by
      rw [valR_eq _ _ h1, valMap_specMap_fromSpec]; rfl
    obtain ⟨r, hr, e⟩ := hsurj (Spec.map φ ≫ (hU.preimage c).fromSpec)
      (ext_of_valR hU h1 hz fun a ↦ by
        rw [valR_comp, h2, valR_eq z U hz]; exact t.commutes a)
    exact ⟨r, hr, AlgHom.ext fun b ↦ (hτ r b).trans (by rw [e]; exact h2 b)⟩
end GlobalTheory.GalTrace
