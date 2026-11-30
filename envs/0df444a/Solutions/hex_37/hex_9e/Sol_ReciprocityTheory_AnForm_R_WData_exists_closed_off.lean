-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.WData.exists_closed_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:51:26.349007+00:00
-- url     : https://prove2.me/submissions/3a1cc204-87f7-47b1-bfca-1e1447e4658f

import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Definitions.hex_2c.hex_92.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_RingKrullDimLocRingEqOfMinimalPrime
import Definitions.hex_07.hex_ae.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_NeZeroOfSpanEqMaximalIdeal
import Theorems.hex_6d.hex_6c.Thm_ReciprocityTheory_AnForm_R_ne_zero_of_span_eq_maximalIdeal
import Theorems.hex_06.hex_d3.Thm_ReciprocityTheory_AnForm_R_AffPres_existsUnique_closed_coord
import Theorems.hex_af.hex_10.Thm_ReciprocityTheory_AnForm_R_AffPres_isRegularLocalRing_stalk_iff
import Theorems.hex_15.hex_ad.Thm_ReciprocityTheory_AnForm_R_AffPres_map_maximalIdeal_stalk
import Theorems.hex_2f.hex_82.Thm_ReciprocityTheory_AnForm_R_AffPres_ringKrullDim_stalk
import Theorems.hex_6e.hex_23.Thm_ReciprocityTheory_AnForm_R_AffPres_zero_bdIdeal_iff
import Theorems.hex_e1.hex_a9.Thm_ReciprocityTheory_AnForm_R_WData_snc_Zb
import Theorems.hex_de.hex_b0.Thm_ReciprocityTheory_AnForm_R_WData_support_Zb
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_98.hex_96.Thm_ReciprocityTheory_AnForm_R_exists_sncData
import Theorems.hex_1a.hex_f8.Thm_ReciprocityTheory_AnForm_R_regular_point_unique_minimalPrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory IsLocalRing
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
namespace ReciprocityTheory.AnForm.R
namespace WData
theorem _root_.solution (w : WData P D hP) (Q : AffPres (w.π ≫ toSpecC hP)) (x : w.M) (hxV : x.1 ∈ Q.V)
    (𝔮 : Ideal (MvPolynomial (Fin Q.n) ℂ)) (h𝔮min : 𝔮 ∈ Q.K.minimalPrimes)
    (h𝔮x : 𝔮 ≤ ptIdeal (Q.coord x.1 hxV)) (G : MvPolynomial (Fin Q.n) ℂ)
    (hG : eval (Q.coord x.1 hxV) G ≠ 0) :
    ∃ x' : w.M, ∃ hx' : x'.1 ∈ Q.V,
      𝔮 ≤ ptIdeal (Q.coord x'.1 hx') ∧
        w.π.base x'.1 ∉ (projB P D hP : Set (projX P hP)) ∧ eval (Q.coord x'.1 hx') G ≠ 0 := by
  generalize hp : Q.coord x.1 hxV = p at h𝔮x hG
  have := w.regular x.1
  haveI hregL : IsRegularLocalRing (locRing Q.K p) := by
    rw [← hp]; exact (Q.isRegularLocalRing_stalk_iff x.1 hxV x.2).mp (w.regular x.1)
  haveI : IsDomain (locRing Q.K p) := ReciprocityTheory.CA.AB.RegA.IsRegularLocalRing.isDomain _
  set d := (maximalIdeal (w.W.presheaf.stalk x.1)).spanFinrank with hdd
  have hd : ringKrullDim (w.W.presheaf.stalk x.1) = d :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal).symm
  obtain ⟨S, -, -⟩ := exists_sncData w.snc_Zb Q w.compEquiv d x.1 hxV x.2 hd
  rw [hp] at S
  have hdL : ringKrullDim (locRing Q.K p) = d := by
    rw [← hp, ← Q.ringKrullDim_stalk x.1 hxV x.2]; exact hd
  have hmax : Ideal.map (algebraMap _ (locRing Q.K p)) (ptIdeal p) = maximalIdeal (locRing Q.K p) := by
    subst hp
    rw [← Q.map_maximalIdeal_stalk x.1 hxV x.2]; exact map_ringEquiv_maximalIdeal _

  set 𝔮' := RingHom.ker (algebraMap (MvPolynomial (Fin Q.n) ℂ) (locRing Q.K p)) with h𝔮'
  have h𝔮'prime : 𝔮'.IsPrime := RingHom.ker_isPrime _
  have hK𝔮' : Q.K ≤ 𝔮' := by
    intro f hf
    rw [h𝔮', RingHom.mem_ker, IsScalarTower.algebraMap_apply (MvPolynomial (Fin Q.n) ℂ) (locPt p),
      Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hf)
  have h𝔮'p : 𝔮' ≤ ptIdeal p := by
    intro f hf
    by_contra hfp
    rw [h𝔮', RingHom.mem_ker, IsScalarTower.algebraMap_apply (MvPolynomial (Fin Q.n) ℂ) (locPt p),
      Ideal.Quotient.algebraMap_eq] at hf
    have hu : IsUnit (algebraMap (MvPolynomial (Fin Q.n) ℂ) (locPt p) f) :=
      IsLocalization.map_units (locPt p) (⟨f, hfp⟩ : (ptIdeal p).primeCompl)
    have := (hu.map (Ideal.Quotient.mk (Ideal.map (algebraMap _ (locPt p)) Q.K))).ne_zero
    exact this hf
  have h𝔮𝔮' : 𝔮 ≤ 𝔮' := by
    obtain ⟨Q', hQ'min, hQ'le⟩ := Ideal.exists_minimalPrimes_le hK𝔮'
    obtain ⟨q0, -, -, hu, -⟩ := regular_point_unique_minimalPrime Q.K p
    rw [hu 𝔮 h𝔮min h𝔮x, ← hu Q' hQ'min (hQ'le.trans h𝔮'p)]
    exact hQ'le
  have h𝔮prime : 𝔮.IsPrime := h𝔮min.1.1
  set F := S.h * ∏ l ∈ S.J, S.r l with hF
  have hFbd : F ∈ Q.bdIdeal w.Zb := S.mem_bd
  have hFq : F ∉ 𝔮 := by
    intro hmem
    rcases h𝔮prime.mem_or_mem hmem with hh | hprod
    · exact S.eval_h (by simpa [ptIdeal, RingHom.mem_ker] using h𝔮x hh)
    · haveI := h𝔮prime
      obtain ⟨l, -, hl⟩ := Ideal.IsPrime.prod_mem_iff.mp hprod
      have h0 : algebraMap _ (locRing Q.K p) (S.r l) = 0 := h𝔮𝔮' hl
      exact ne_zero_of_span_eq_maximalIdeal hdL (fun l => algebraMap _ (locRing Q.K p) (S.r l))
        (S.span_eq.trans hmax) l h0

  have hGq : G ∉ 𝔮 := fun hG𝔮 => hG (by simpa [ptIdeal, RingHom.mem_ker] using h𝔮x hG𝔮)
  have hFGq : F * G ∉ 𝔮 := fun hm => (h𝔮prime.mem_or_mem hm).elim hFq hGq
  obtain ⟨y, hy𝔮, hyFG⟩ : ∃ y : Fin Q.n → ℂ, (∀ f ∈ 𝔮, eval y f = 0) ∧ eval y (F * G) ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hFGq
    have : F * G ∈ vanishingIdeal ℂ (zeroLocus ℂ 𝔮) := by
      rw [mem_vanishingIdeal_iff]
      intro y hy
      exact hno y (fun f hf => by simpa using hy f hf)
    rwa [vanishingIdeal_zeroLocus_eq_radical, h𝔮prime.radical] at this
  obtain ⟨x'', ⟨hx''V, hcl, hco⟩, -⟩ :=
    Q.existsUnique_closed_coord y (fun f hf => hy𝔮 f (h𝔮min.1.2 hf))
  have hyF : eval y F ≠ 0 := fun h0 => hyFG (by rw [eval_mul, h0, zero_mul])
  have hyG : eval y G ≠ 0 := fun h0 => hyFG (by rw [eval_mul, h0, mul_zero])
  refine ⟨⟨x'', hcl⟩, hx''V, ?_, ?_, by rw [hco]; exact hyG⟩
  · intro f hf
    show f ∈ ptIdeal (Q.coord x'' hx''V)
    rw [hco, ptIdeal, RingHom.mem_ker]
    exact hy𝔮 f hf
  · intro hB
    have hsupp : x'' ∈ (w.Zb.support : Set w.W) := by
      rw [w.support_Zb]; exact hB
    have := (Q.zero_bdIdeal_iff w.Zb x'' hx''V hcl).mpr hsupp F hFbd
    rw [hco] at this
    exact hyF this
end WData
end ReciprocityTheory.AnForm.R
