-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.SlopeFiltration.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:59:34.295478+00:00
-- url     : https://prove2.me/submissions/d1984ef6-0287-42c1-84e2-406488d0b0c7

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
import Theorems.hex_5c.hex_47.Thm_GroundTheory_PAdicHodge_PhiModule_subquotMap_ne_zero
import Theorems.hex_87.hex_82.Thm_GroundTheory_PAdicHodge_PhiModule_subquotMap_eq_zero
import Theorems.hex_a2.hex_2f.Thm_GroundTheory_PAdicHodge_PhiModule_SlopeFiltration_N_mono
import Theorems.hex_48.hex_98.Thm_GroundTheory_PAdicHodge_PhiModule_SlopeFiltration_lt_length_of_ne_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
variable {F : FrobeniusLift K}
variable {A B : Type*} [AddCommGroup A] [Module (Robba K) A] [Module.Free (Robba K) A]
  [Module.Finite (Robba K) A] [AddCommGroup B] [Module (Robba K) B] [Module.Free (Robba K) B]
  [Module.Finite (Robba K) B]
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M] [Module.Free (Robba K) M]
  [Module.Finite (Robba K) M]
open GroundTheory.PAdicHodge.PhiModule.SlopeFiltration
variable {Φ : M →ₛₗ[F.phi] M}
namespace GroundTheory.PAdicHodge.PhiModule.SlopeFiltration
theorem _root_.solution (S₁ S₂ : SlopeFiltration F Φ) {i : ℕ} (hi₁ : i < S₁.length) (hi₂ : i < S₂.length)
    (hN : S₁.N i = S₂.N i) (hs : S₁.slope i ≤ S₂.slope i) :
    S₁.N (i + 1) ≤ S₂.N (i + 1) ∧ S₂.slope i ≤ S₁.slope i := by
  classical
  have := S₁.saturated i
  have := S₁.saturated (i + 1)
  constructor
  · by_contra hcon
    have hex : ∃ j, S₁.N (i + 1) ≤ S₂.N j := ⟨S₂.length, by rw [S₂.N_of_le _ le_rfl]; exact le_top⟩
    set j := Nat.find hex
    have hj : S₁.N (i + 1) ≤ S₂.N j := Nat.find_spec hex
    have hj1 : i + 1 < j := by
      by_contra hle
      exact hcon (hj.trans (S₂.N_mono (not_lt.1 hle)))
    obtain ⟨k, hk⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hkmin : ¬ S₁.N (i + 1) ≤ S₂.N k := Nat.find_min hex (by omega)
    have hkl : k < S₂.length := S₂.lt_length_of_ne_top fun htop => hkmin (htop ▸ le_top)
    have := S₂.saturated k
    have := S₂.saturated (k + 1)
    have hPZ : S₁.N i ≤ S₂.N k := hN ▸ S₂.N_mono (by omega)
    have hXY : S₁.N (i + 1) ≤ S₂.N (k + 1) := hk ▸ hj
    have hlt : S₁.slope i < S₂.slope k := lt_of_le_of_lt hs (S₂.slope_lt i k (by omega) hkl)
    exact subquotMap_ne_zero hXY hPZ hkmin (subquotMap_eq_zero (S₁.stable i) (S₁.stable (i + 1))
      (S₂.stable k) (S₂.stable (k + 1)) hXY hPZ (S₁.pure i hi₁) (S₂.pure k hkl) hlt)
  · by_contra hcon
    rw [not_le] at hcon

    have hle : S₁.N (i + 1) ≤ S₂.N (i + 1) := by
      by_contra hcon'
      have hex : ∃ j, S₁.N (i + 1) ≤ S₂.N j :=
        ⟨S₂.length, by rw [S₂.N_of_le _ le_rfl]; exact le_top⟩
      set j := Nat.find hex
      have hj : S₁.N (i + 1) ≤ S₂.N j := Nat.find_spec hex
      have hj1 : i + 1 < j := by
        by_contra hle
        exact hcon' (hj.trans (S₂.N_mono (not_lt.1 hle)))
      obtain ⟨k, hk⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hkmin : ¬ S₁.N (i + 1) ≤ S₂.N k := Nat.find_min hex (by omega)
      have hkl : k < S₂.length := S₂.lt_length_of_ne_top fun htop => hkmin (htop ▸ le_top)
      have := S₂.saturated k
      have := S₂.saturated (k + 1)
      have hPZ : S₁.N i ≤ S₂.N k := hN ▸ S₂.N_mono (by omega)
      have hXY : S₁.N (i + 1) ≤ S₂.N (k + 1) := hk ▸ hj
      have hlt : S₁.slope i < S₂.slope k := lt_of_le_of_lt hs (S₂.slope_lt i k (by omega) hkl)
      exact subquotMap_ne_zero hXY hPZ hkmin (subquotMap_eq_zero (S₁.stable i) (S₁.stable (i + 1))
        (S₂.stable k) (S₂.stable (k + 1)) hXY hPZ (S₁.pure i hi₁) (S₂.pure k hkl) hlt)
    have := S₂.saturated i
    have := S₂.saturated (i + 1)
    have hnot : ¬ S₁.N (i + 1) ≤ S₂.N i := fun h' =>
      not_le_of_gt (S₁.lt_succ i hi₁) (by rw [hN]; exact h')
    exact subquotMap_ne_zero hle hN.le hnot (subquotMap_eq_zero (S₁.stable i) (S₁.stable (i + 1))
      (S₂.stable i) (S₂.stable (i + 1)) hle hN.le (S₁.pure i hi₁) (S₂.pure i hi₂) hcon)
end GroundTheory.PAdicHodge.PhiModule.SlopeFiltration
