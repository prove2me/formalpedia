-- Prove2me | solution 1 for GlobalTheory.T.fockHarmonicValueSpace_map_eq_dualWeylModuleFunctions
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:33:15.151841+00:00
-- url     : https://prove2.me/submissions/cc67dbda-23fd-47e9-82bb-1467f28894e1

import Mathlib
import Definitions.hex_ab.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockHarmonicValueSpaceMapEqDualWeylModuleFunctio
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_cf.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockHarmonicValueSpaceMapEqDualWeylModuleFunctioStatement
import Theorems.hex_89.hex_44.Thm_GlobalTheory_ExportSeries_DeltaExtremal_aeval_minorMinus
import Theorems.hex_84.hex_dc.Thm_GlobalTheory_ExportSeries_DeltaExtremal_aeval_minorPlus
import Theorems.hex_39.hex_8b.Thm_GlobalTheory_ExportSeries_DeltaExtremal_eval_extremal
import Theorems.hex_01.hex_b0.Thm_GlobalTheory_ExportSeries_DeltaExtremal_lead_self
import Theorems.hex_34.hex_e3.Thm_GlobalTheory_ExportSeries_DeltaExtremal_lead_zero
import Theorems.hex_2a.hex_05.Thm_GlobalTheory_ExportSeries_DeltaExtremal_sum_drops
import Theorems.hex_66.hex_f7.Thm_GlobalTheory_ExportSeries_Onto_coefFn_actP
import Theorems.hex_82.hex_58.Thm_GlobalTheory_ExportSeries_Onto_invTrK_invTrK
import Theorems.hex_61.hex_d4.Thm_GlobalTheory_ExportSeries_harmFn_apply
import Theorems.hex_ce.hex_6c.Thm_GlobalTheory_ExportSeries_harmFn_fockGL
import Theorems.hex_48.hex_e5.Thm_GlobalTheory_OrbitSpan_VV_eq_span_orbit
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ExportSeries.DeltaExtremal
variable {D : D7} {m n : ℕ}
theorem prod_exponents {n p q : ℕ} (ap am : ℕ → ℕ) (c : ℤ) (lam : DomWeight n) (hle : p + q ≤ n)
    (hl : ∀ i : Fin n, lam.w i = (if i.val < p then (ap i : ℤ) else if n - q ≤ i.val then -(am (n - 1 - i) : ℤ) else 0) + c)
    (L : ℕ → ℂ) (h0 : L 0 = 1) (hd : L n ≠ 0) :
    L n ^ c * ((∏ i ∈ Finset.range p, L (i + 1) ^ (ap i - if i + 1 < p then ap (i + 1) else 0)) *
      ∏ i ∈ Finset.range q, (L (n - (i + 1)) * (L n)⁻¹) ^ (am i - if i + 1 < q then am (i + 1) else 0)) =
    L n ^ lam.detShift * ∏ s : Fin n, L (s + 1) ^ (lam.natW s - Formalism.GradedWeylDivisibility.nuNext lam.natW s) := by
  rcases n with _ | k
  · obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    simp [h0]
  have hanti : ∀ i j (hi : i < k + 1) (hj : j < k + 1), i ≤ j → lam.w ⟨j, hj⟩ ≤ lam.w ⟨i, hi⟩ :=
    fun i j hi hj h => lam.anti (show (⟨i, hi⟩ : Fin (k + 1)) ≤ ⟨j, hj⟩ from h)
  have ham : ∀ i, i + 1 < q → am (i + 1) ≤ am i := by
    intro i hi
    have := hanti (k - (i + 1)) (k - i) (by omega) (by omega) (by omega)
    rw [hl, hl] at this
    dsimp only at this
    rw [show k + 1 - 1 - (k - i) = i by omega, show k + 1 - 1 - (k - (i + 1)) = i + 1 by omega] at this
    split_ifs at this <;> omega
  have hshift : lam.detShift = lam.w ⟨k, Nat.lt_succ_self k⟩ := by
    simp [DomWeight.detShift]
  set A : ℕ → ℕ := fun i => if i < p then ap i - if i + 1 < p then ap (i + 1) else 0 else 0 with hA
  set B : ℕ → ℕ := fun i => if i < q then am i - if i + 1 < q then am (i + 1) else 0 else 0 with hB
  have eA : (∏ i ∈ Finset.range p, L (i + 1) ^ (ap i - if i + 1 < p then ap (i + 1) else 0)) =
      (∏ i ∈ Finset.range k, L (i + 1) ^ A i) * L (k + 1) ^ A k := by
    rw [← Finset.prod_range_succ (fun i => L (i + 1) ^ A i),
      ← Finset.prod_subset (Finset.range_subset_range.2 (show p ≤ k + 1 by omega))
        (fun i _ hi => by rw [hA]; dsimp only; rw [if_neg (fun h => hi (Finset.mem_range.2 h)), pow_zero])]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hA]; dsimp only; rw [if_pos (Finset.mem_range.1 hi)]
  have eB : (∏ i ∈ Finset.range q, L (k + 1 - (i + 1)) ^ (am i - if i + 1 < q then am (i + 1) else 0)) =
      ∏ i ∈ Finset.range k, L (i + 1) ^ B (k - 1 - i) := by
    have : ∏ i ∈ Finset.range (k + 1), L (k + 1 - (i + 1)) ^ B i = ∏ i ∈ Finset.range k, L (i + 1) ^ B (k - 1 - i) := by
      rw [Finset.prod_range_succ, Nat.sub_self, h0, one_pow, mul_one, ← Finset.prod_range_reflect]
      refine Finset.prod_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [show k + 1 - (k - 1 - i + 1) = i + 1 by omega]
    rw [← this, ← Finset.prod_subset (Finset.range_subset_range.2 (show q ≤ k + 1 by omega))
        (fun i _ hi => by rw [hB]; dsimp only; rw [if_neg (fun h => hi (Finset.mem_range.2 h)), pow_zero])]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hB]; dsimp only; rw [if_pos (Finset.mem_range.1 hi)]
  have eR : ∏ s : Fin (k + 1), L (s + 1) ^ (lam.natW s - Formalism.GradedWeylDivisibility.nuNext lam.natW s) =
      ∏ i ∈ Finset.range k, L (i + 1) ^ (A i + B (k - 1 - i)) := by
    rw [Fin.prod_univ_castSucc, show lam.natW (Fin.last k) = 0 by
      rw [DomWeight.natW, hshift]; simp [Fin.last], Nat.zero_sub, pow_zero, mul_one,
      ← Fin.prod_univ_eq_prod_range (fun i => L (i + 1) ^ (A i + B (k - 1 - i)))]
    refine Finset.prod_congr rfl fun s _ => ?_
    obtain ⟨s, hs⟩ := s
    have hs' : s + 1 < k + 1 := by omega
    simp only [Fin.castSucc_mk, Formalism.GradedWeylDivisibility.nuNext, dif_pos hs', DomWeight.natW, hshift]
    congr 1
    have a1 := hanti s (s + 1) (by omega) hs' (by omega)
    have a2 := hanti (s + 1) k hs' (by omega) (by omega)
    have b1 := hl ⟨s, by omega⟩
    have b2 := hl ⟨s + 1, hs'⟩
    dsimp only at b1 b2
    rw [show k + 1 - 1 - s = k - 1 - s + 1 by omega] at b1
    rw [show k + 1 - 1 - (s + 1) = k - 1 - s by omega] at b2
    rw [hA, hB]
    dsimp only
    split_ifs at b1 b2 ⊢ <;> omega
  have eS : lam.detShift = c + (A k : ℤ) - ((if 0 < q then am 0 else 0 : ℕ) : ℤ) := by
    rw [hshift, hl, hA]
    dsimp only
    rw [show k + 1 - 1 - k = 0 by omega]
    split_ifs <;> omega
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [eA, eB, eR, eS, sum_drops q am ham, zpow_sub₀ hd, zpow_add₀ hd, zpow_natCast, zpow_natCast]
  simp only [pow_add, Finset.prod_mul_distrib, inv_pow]
  ring
end GlobalTheory.ExportSeries.DeltaExtremal
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ExportSeries.DeltaExtremal
variable {D : D7} {m n : ℕ}
theorem harmFn_delta : ∀ (D : D7) (m n : ℕ) (w : Weight D n) (B : GLR D n), w.Good → (∀ τ, w.p τ + w.q τ ≤ m) → ∃ s : ℤˣ, ∀ x, harmFn m w B (w.delta m) x = ((s : ℤ) : ℂ) * coefFn (RingHom.id ℂ) w.lam (ten fun τ => extremal ℂ n (w.lam τ)) (B⁻¹ * x) := by
  intro D m n w B hw hm
  refine ⟨∏ τ, ∏ i ∈ Finset.range (w.q τ), Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (i + 1))) ^
    (w.am τ i - if i + 1 < w.q τ then w.am τ (i + 1) else 0), fun x => ?_⟩
  rw [harmFn_apply, coefFn, ten]
  generalize B⁻¹ * x = y
  rw [Weight.delta, Datum.delta, map_prod, map_prod]
  simp only [detFam, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_prod, Units.val_zpow_eq_zpow_val,
    GeneralLinearGroup.val_det_apply, Int.cast_prod, Units.val_pow_eq_pow_val, Int.cast_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  have h1 := hw.le τ
  have h2 := hm τ
  have hd : lead (y τ).val n ≠ 0 := by
    rw [lead_self]; exact (GeneralLinearGroup.det (y τ)).ne_zero
  rw [eval_extremal, ← lead_self, ← prod_exponents (w.ap τ) (w.am τ) (w.c τ) (w.lam τ) h1 (hw.lam_eq τ) _ (lead_zero _) hd,
    deltaAt, map_mul, map_prod, map_prod,
    Finset.prod_congr rfl fun i hi => by
      have := Finset.mem_range.1 hi
      rw [map_pow, aeval_minorPlus w.p y τ (by omega) (by omega) (by omega)],
    Finset.prod_congr (s₁ := Finset.range (w.q τ)) rfl fun i hi => by
      have := Finset.mem_range.1 hi
      rw [map_pow, aeval_minorMinus w.p y τ (by omega) (by omega), mul_pow, ← lead_self],
    Finset.prod_mul_distrib]
  ring
end GlobalTheory.ExportSeries.DeltaExtremal
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.fockMinorProduct_eq_sign_dualWeylExtremalVector : ∀ (D : D7) (m n : ℕ) (w : Weight D n) (B : GLR D n), w.Good → (∀ τ, w.p τ + w.q τ ≤ m) → ∃ s : ℤˣ, ∀ x, harmFn m w B (w.delta m) x = ((s : ℤ) : ℂ) * coefFn (RingHom.id ℂ) w.lam (ten fun τ => extremal ℂ n (w.lam τ)) (B⁻¹ * x) := by
  first | exact @GlobalTheory.ExportSeries.DeltaExtremal.harmFn_delta | exact GlobalTheory.ExportSeries.DeltaExtremal.harmFn_delta | (intros; apply GlobalTheory.ExportSeries.DeltaExtremal.harmFn_delta <;> assumption)
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
open MvPolynomial
namespace GlobalTheory.ExportSeries.Onto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {n : ℕ}
theorem map_harm_eq (D : D7) (m n : ℕ) (w : Weight D n) (B : GLR D n) (hw : w.Good) (hm : ∀ τ, w.p τ + w.q τ ≤ m) :
    (harm m w B).map (harmFn m w B) =
      Submodule.span ℂ {φ | ∃ F : VV ℂ w.lam, φ = coefFn (RingHom.id ℂ) w.lam (F : Pol ℂ D.what₂.Tau n)} := by
  obtain ⟨s, hs⟩ := GlobalTheory.T.fockMinorProduct_eq_sign_dualWeylExtremalVector D m n w B hw hm
  have hs0 : ((s : ℤ) : ℂ) ≠ 0 := by exact_mod_cast s.ne_zero
  have h1 : {φ | ∃ F : VV ℂ w.lam, φ = coefFn (RingHom.id ℂ) w.lam (F : Pol ℂ D.what₂.Tau n)} =
      ((VV ℂ w.lam).map (coefLin w.lam) : Set (GLR D n → ℂ)) := by
    ext φ
    constructor
    · rintro ⟨F, rfl⟩
      exact ⟨F, F.2, rfl⟩
    · rintro ⟨F, hF, rfl⟩
      exact ⟨⟨F, hF⟩, rfl⟩
  have key : ∀ u : GLR D n, harmFn m w B (fockGL m w B u (w.delta m)) =
      ((s : ℤ) : ℂ) • coefLin w.lam (actP w.lam (invTrK (u * B)) (ten fun τ => extremal ℂ n (w.lam τ))) := fun u => by
    funext x
    rw [harmFn_fockGL, hs, Pi.smul_apply, smul_eq_mul]
    congr 1
    change _ = coefFn _ _ _ _
    rw [coefFn_actP, _root_.mul_inv_rev, mul_assoc]
  rw [h1, Submodule.span_eq, GlobalTheory.OrbitSpan.VV_eq_span_orbit, harm, Submodule.map_span, Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    rw [key]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    have h2 := key (invTrK g * B⁻¹)
    rw [inv_mul_cancel_right, invTrK_invTrK] at h2
    refine (Submodule.smul_mem_iff _ hs0).1 ?_
    beta_reduce
    rw [← h2]
    exact Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩
end GlobalTheory.ExportSeries.Onto
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (m n : ℕ) (w : Weight D n) (B : GLR D n), w.Good → (∀ τ, w.p τ + w.q τ ≤ m) → (harm m w B).map (harmFn m w B) = Submodule.span ℂ {φ | ∃ F : VV ℂ w.lam, φ = coefFn (RingHom.id ℂ) w.lam (F : Pol ℂ D.what₂.Tau n)} := by
  first | exact @GlobalTheory.ExportSeries.Onto.map_harm_eq | exact GlobalTheory.ExportSeries.Onto.map_harm_eq | (intros; apply GlobalTheory.ExportSeries.Onto.map_harm_eq <;> assumption)
