-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CanonicalFiltration_IsCanonicalFrom_relSlope_le_5a60fa0cfb06
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:31:16.471918+00:00
-- url     : https://prove2.me/submissions/4fc3bee3-2d43-4e84-9582-04cd1bc509a1

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
import Theorems.hex_51.hex_88.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_lt_of_saturated_48adb8d35732
import Theorems.hex_bf.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_defect_sup_inf_4c8adb470736
import Theorems.hex_93.hex_31.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_relSlope_le_iff_761cba4e8284
import Theorems.hex_6c.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_relSlope_lt_iff_c9c578475d33

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.CanonicalFiltration
variable {K : Type} [Field K] [NumberField K] (E : HermitianBundle.{0} K)
namespace GroundTheory.Heights₂.Heights.CanonicalFiltration
namespace IsCanonicalFrom
theorem _root_.solution (hsub : DegreeSupInf.Statement) {F : Submodule (𝓞 K) E.carrier}
    {k : ℕ} {g : Fin (k + 2) → Submodule (𝓞 K) E.carrier} (hg : IsCanonicalFrom E F g)
    {H : Submodule (𝓞 K) E.carrier} (hFH : F < H) :
    E.relSlope F H ≤ E.relSlope F (g 1) ∧ (E.relSlope F H = E.relSlope F (g 1) → H ≤ g 1) := by
  have hF : E.Saturated F := hg.bot ▸ hg.saturated 0
  have hone : (1 : Fin (k + 2)) = ⟨1, by omega⟩ := Fin.ext (by simp)
  have hzero : g ⟨0, by omega⟩ = F := by
    rw [← hg.bot]
    exact congrArg g (Fin.ext (by simp))
  rw [hone]
  set s0 := E.relSlope F (g ⟨1, by omega⟩) with hs0
  have key : ∀ j : ℕ, ∀ (hj : j + 1 < k + 2) (H : Submodule (𝓞 K) E.carrier), F < H →
      H ≤ g ⟨j + 1, hj⟩ → E.relSlope F H ≤ s0 ∧ (E.relSlope F H = s0 → H ≤ g ⟨1, by omega⟩) := by
    intro j
    induction j with
    | zero =>
      intro hj H hFH hHle
      have hz' : g (Fin.castSucc (⟨0, by omega⟩ : Fin (k + 1))) = F := hzero
      have h := hg.semistable ⟨0, by omega⟩ H (by rw [hz']; exact hFH) hHle
      rw [hz'] at h
      exact ⟨h, fun _ ↦ hHle⟩
    | succ j ih =>
      intro hj H hFH hHle
      by_cases hHA : H ≤ g ⟨j + 1, by omega⟩
      · exact ih (by omega) H hFH hHA
      have hFA : F ≤ g ⟨j + 1, by omega⟩ := by
        rw [← hzero]
        exact hg.strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
      have hAsat : E.Saturated (g ⟨j + 1, by omega⟩) := hg.saturated _
      have hAB : g ⟨j + 1, by omega⟩ ≤ g ⟨j + 1 + 1, hj⟩ :=
        hg.strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
      have hAU : g ⟨j + 1, by omega⟩ < H ⊔ g ⟨j + 1, by omega⟩ :=
        lt_of_le_of_ne le_sup_right (fun h ↦ hHA (le_sup_left.trans h.ge))
      have hUB : H ⊔ g ⟨j + 1, by omega⟩ ≤ g ⟨j + 1 + 1, hj⟩ := sup_le hHle hAB
      have hss : E.relSlope (g ⟨j + 1, by omega⟩) (H ⊔ g ⟨j + 1, by omega⟩) ≤
          E.relSlope (g ⟨j + 1, by omega⟩) (g ⟨j + 1 + 1, hj⟩) :=
        hg.semistable ⟨j + 1, by omega⟩ _ hAU hUB
      have hanti := hg.anti
        (show (⟨0, by omega⟩ : Fin (k + 1)) < ⟨j + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      simp only [Fin.castSucc_mk, Fin.succ_mk, zero_add] at hanti
      rw [hzero] at hanti
      have hU := lt_of_le_of_lt hss hanti
      rw [relSlope_lt_iff E (rank_lt_of_saturated E hAsat hAU)] at hU
      have hsm := defect_sup_inf E hsub s0 H (g ⟨j + 1, by omega⟩)
      have hI : E.normDegree (H ⊓ g ⟨j + 1, by omega⟩) - s0 * E.rank (H ⊓ g ⟨j + 1, by omega⟩) ≤
          E.normDegree F - s0 * E.rank F := by
        rcases (le_inf hFH.le hFA : F ≤ H ⊓ g ⟨j + 1, by omega⟩).lt_or_eq with hlt | heq
        · exact (relSlope_le_iff E (rank_lt_of_saturated E hF hlt) s0).mp
            (ih (by omega) _ hlt inf_le_right).1
        · rw [← heq]
      have hlt : E.relSlope F H < s0 := by
        rw [relSlope_lt_iff E (rank_lt_of_saturated E hF hFH)]
        linarith
      exact ⟨hlt.le, fun h ↦ absurd h hlt.ne⟩
  have htop : g ⟨k + 1, by omega⟩ = ⊤ := hg.top
  exact key k (by omega) H hFH (by rw [htop]; exact le_top)
end IsCanonicalFrom
end GroundTheory.Heights₂.Heights.CanonicalFiltration
