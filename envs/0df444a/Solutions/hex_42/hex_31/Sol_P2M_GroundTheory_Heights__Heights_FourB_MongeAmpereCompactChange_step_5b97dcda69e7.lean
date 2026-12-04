-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_MongeAmpereCompactChange_step_5b97dcda69e7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:53:16.070173+00:00
-- url     : https://prove2.me/submissions/81a6d2ad-9fe1-4c53-9e9c-fb0ec9c0daf1

import Mathlib
import Definitions.hex_d7.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_Statements
import Definitions.hex_df.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_CompactSupportStokes
import Definitions.hex_2a.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PMongeAmpereCompactChange
import Theorems.hex_c5.hex_94.Thm_P2M_GroundTheory_Heights__Heights_FourB_MongeAmpereCompactChange_locDens_perm_952114d1e445
import Theorems.hex_09.hex_02.Thm_P2M_GroundTheory_Heights__Heights_FourB_MongeAmpereCompactChange_integrableOn_indicator_fcc359dbc895
import Theorems.hex_da.hex_32.Thm_P2M_GroundTheory_Heights__Heights_FourB_CompactSupportStokes_stokes_compact_support_38bb40224c06
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_b4.hex_f0.Thm_ReciprocityTheory_AnForm_M_locDens_cons_add
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_82.hex_8b.Thm_ReciprocityTheory_AnForm_M_st_isPotential_cons
import Theorems.hex_a5.hex_b1.Thm_ReciprocityTheory_AnForm_M_st_locDens_cons_eq_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open MeasureTheory Filter Topology Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
open GroundTheory.Heights₂.Heights.FourB.MongeAmpereCompactChange
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.FourB.MongeAmpereCompactChange
theorem _root_.solution [T2Space X] {n : ℕ} (A : FinHolAtlas (n + 1) X) (χ : ChartPartition A)
    (Ψ : Fin (n + 1) → LocPot X) (hΨ : ∀ i, IsPotential A (Ψ i)) (a : Fin (n + 1)) (v : X → ℝ)
    (hv : A.Smooth v) (hvc : HasCompactSupport v) {K : Set X} (hK : IsCompact K)
    (hvK : tsupport v ⊆ K) :
    integralWith A χ (Function.update Ψ a (Ψ a + LocPot.ofFun v)) (K.indicator 1) =
      integralWith A χ Ψ (K.indicator 1) := by
  classical
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 a
  have hne : ∀ i : Fin n, σ i.succ ≠ a := by
    intro i h
    have : i.succ = σ a := by rw [← h, Equiv.swap_apply_self]
    rw [Equiv.swap_apply_right] at this
    exact Fin.succ_ne_zero i this
  set R : Fin n → LocPot X := fun i => Ψ (σ i.succ) with hRdef
  have hR : ∀ i, IsPotential A (R i) := fun i => hΨ _
  have hperm : ∀ Z : LocPot X, Function.update Ψ a Z ∘ σ = Fin.cons Z R := by
    intro Z
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [σ, Equiv.swap_apply_left]
    · simp [hRdef, Function.update_of_ne (hne i)]
  have hd : ∀ k, ∀ y ∈ (A.chart k).target,
      locDens A (Function.update Ψ a (Ψ a + LocPot.ofFun v)) k y =
        locDens A Ψ k y + locDens A (Fin.cons (LocPot.ofFun v) R) k y := by
    intro k y hy
    rw [← locDens_perm A _ σ, hperm, locDens_cons_add A _ _ R (hΨ a) (isPotential_ofFun A v hv) k hy,
      ← hperm (Ψ a), locDens_perm, Function.update_eq_self]
  have h0 : integralWith A χ (Fin.cons (LocPot.ofFun v) R) (K.indicator 1) = 0 := by
    rw [← CompactSupportStokes.stokes_compact_support A χ R hR v hv hvc]
    unfold integralWith
    refine Finset.sum_congr rfl fun k _ =>
      setIntegral_congr_fun (A.chart k).open_target.measurableSet fun y hy => ?_
    by_cases h : (A.chart k).symm y ∈ K
    · simp [indicator_of_mem h]
    · rw [st_locDens_cons_eq_zero A k v R hy (fun h' => h (hvK h'))]
      simp
  rw [← add_zero (integralWith A χ Ψ (K.indicator 1)), ← h0]
  unfold integralWith
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_add (integrableOn_indicator A χ Ψ hΨ k hK)
    (integrableOn_indicator A χ _ (st_isPotential_cons A hv hR) k hK)]
  refine setIntegral_congr_fun (A.chart k).open_target.measurableSet fun y hy => ?_
  rw [hd k y hy]
  ring
end GroundTheory.Heights₂.Heights.FourB.MongeAmpereCompactChange
