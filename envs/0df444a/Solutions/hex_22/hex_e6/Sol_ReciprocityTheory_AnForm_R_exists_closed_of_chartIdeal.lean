-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.exists_closed_of_chartIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:39:48.789257+00:00
-- url     : https://prove2.me/submissions/eaac9449-50e4-490a-9b1e-d5b5aed76dba

import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_01.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BijOnClosedPointsOfIsIso
import Definitions.hex_e5.hex_6c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsBasicOpenCover
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Theorems.hex_c9.hex_60.Thm_ReciprocityTheory_AnForm_R_mem_basicOpen_iff_val_ne
import Theorems.hex_b6.hex_ca.Thm_ReciprocityTheory_AnForm_R_gammaChart_symm_C
import Theorems.hex_5d.hex_3d.Thm_ReciprocityTheory_AnForm_R_isClosed_of_isClosed_open
import Theorems.hex_8c.hex_9c.Thm_ReciprocityTheory_AnForm_R_val_const
import Theorems.hex_84.hex_9e.Thm_ReciprocityTheory_AnForm_R_val_ringHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution (p : (k : K) → ι k) (z : (Σ k, ι k) → ℂ)
    (hz : ∀ h ∈ chartIdeal P p, eval z h = 0) :
    ∃ (y : projX P hP) (hy : y ∈ (chartOpen hP p).1), IsClosed ({y} : Set (projX P hP)) ∧
      ∀ q, val (toSpecC hP) (chartCoord hP p q) y hy = z q := by
  have hU : IsAffineOpen (chartOpen hP p).1 := (chartOpen hP p).2
  let ψ : chartRing P p →+* ℂ := Ideal.Quotient.lift _ (eval z) hz
  let χ : Γ(projX P hP, (chartOpen hP p).1) →+* ℂ := ψ.comp (gammaChart hP p).toRingHom
  have hχC : ∀ c, χ (constSec (toSpecC hP) (chartOpen hP p).1 c) = c := by
    intro c
    rw [← gammaChart_symm_C]
    simp [χ, ψ]
  have hχ : Function.Surjective χ := fun c => ⟨_, hχC c⟩
  have hm : (RingHom.ker χ).IsMaximal := RingHom.ker_isMaximal_of_surjective χ hχ
  let pt : PrimeSpectrum Γ(projX P hP, (chartOpen hP p).1) := ⟨RingHom.ker χ, hm.isPrime⟩
  let y : projX P hP := hU.fromSpec.base pt
  have hy : y ∈ (chartOpen hP p).1 := by
    have h0 : y ∈ Set.range hU.fromSpec := ⟨pt, rfl⟩
    rwa [hU.range_fromSpec] at h0
  have hb : ∀ a, y ∈ (projX P hP).basicOpen a ↔ a ∉ RingHom.ker χ := by
    intro a
    have h1 : pt ∈ hU.fromSpec ⁻¹ᵁ (projX P hP).basicOpen a ↔ y ∈ (projX P hP).basicOpen a := Iff.rfl
    rw [← h1, hU.fromSpec_preimage_basicOpen]
    exact PrimeSpectrum.mem_basicOpen _ _
  have hpt : IsClosed ({pt} : Set (PrimeSpectrum Γ(projX P hP, (chartOpen hP p).1))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hm
  let hh := Scheme.homeoOfIso hU.isoSpec.symm
  have hc0 : IsClosed ({hh pt} : Set (chartOpen hP p).1) := by
    have := hh.isClosedMap {pt} hpt
    convert this using 1
    exact Set.image_singleton.symm
  have hval : (hh pt).1 = y := by
    show _ = hU.fromSpec.base pt
    rw [← hU.isoSpec_inv_ι]
    rfl
  have hc : IsClosed ({y} : Set (projX P hP)) := by
    have := isClosed_of_isClosed_open (sW := toSpecC hP) _ (hh pt) hc0
    rwa [hval] at this
  obtain ⟨φ, hφ⟩ := val_ringHom (toSpecC hP) (chartOpen hP p).1 y hy hc
  refine ⟨y, hy, hc, fun q => ?_⟩
  have hmem : chartCoord hP p q - constSec (toSpecC hP) (chartOpen hP p).1 (z q) ∈ RingHom.ker χ := by
    rw [RingHom.mem_ker, map_sub, hχC, sub_eq_zero]
    simp [χ, ψ, chartCoord]
  have h0 : val (toSpecC hP) (chartCoord hP p q - constSec (toSpecC hP) (chartOpen hP p).1 (z q)) y hy = 0 := by
    by_contra hne
    exact ((hb _).1 ((mem_basicOpen_iff_val_ne (toSpecC hP) _ y hy hc).2 hne)) hmem
  rw [← hφ, map_sub, hφ, hφ, val_const (toSpecC hP) _ y hy hc, sub_eq_zero] at h0
  exact h0
end ReciprocityTheory.AnForm.R
