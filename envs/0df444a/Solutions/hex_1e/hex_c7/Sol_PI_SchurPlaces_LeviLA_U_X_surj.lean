-- Prove2me | solution 1 for PI.SchurPlaces.LeviLA.U_X_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:21:40.868849+00:00
-- url     : https://prove2.me/submissions/4b1feea3-285e-4d29-b9de-0528afbf5910

import Mathlib
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
import Theorems.hex_d5.hex_1b.Thm_PI_SchurPlaces_LeviLA_spanLt_top
import Theorems.hex_8c.hex_00.Thm_PI_SchurPlaces_LeviLA_e_mem
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
open PI PI.SchurPlaces PI.SchurPlaces.LeviLA
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
variable {r k : ℕ}
variable {ε} {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {w : Fin k → Fin n → ℂ}
variable (U : (Matrix (Fin n) (Fin n) ℂ)ˣ)
namespace PI.SchurPlaces.LeviLA
theorem _root_.solution (hS : InS e z (U : Matrix (Fin n) (Fin n) ℂ)) {x : Fin n → ℂ} (hx : x ∈ Xs e) :
    ∃ x' ∈ Xs e, (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ x' = x := by
  set M := (Xs e).map (Matrix.mulVecLin (U : Matrix (Fin n) (Fin n) ℂ)) with hM
  have key : ∀ m : ℕ, spanLt e m ≤ M := by
    intro m
    induction m with
    | zero =>
      unfold spanLt
      rw [Submodule.span_le]
      rintro v ⟨b, hb, rfl⟩
      exact absurd hb (Nat.not_lt_zero _)
    | succ m ih =>
      unfold spanLt
      rw [Submodule.span_le]
      rintro v ⟨b, hb, rfl⟩
      by_cases hbm : b.1 < m
      · exact ih (Submodule.subset_span ⟨b, hbm, rfl⟩)
      · have hb' : b.1 = m := by
          have : b.1 < m + 1 := hb
          omega
        have h1 : ((U : Matrix (Fin n) (Fin n) ℂ) - 1) *ᵥ e b ∈ M := by
          have := hS.1 b
          rw [hb'] at this
          exact ih this
        have h2 : (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ e b ∈ M := ⟨e b, e_mem e b, rfl⟩
        have e1 : e b = (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ e b -
            ((U : Matrix (Fin n) (Fin n) ℂ) - 1) *ᵥ e b := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_sub_cancel]
        rw [e1]
        exact M.sub_mem h2 h1
  have hx' : x ∈ M := by
    rw [← spanLt_top] at hx
    exact key r hx
  obtain ⟨x', hx', hxe⟩ := hx'
  exact ⟨x', hx', hxe⟩
end PI.SchurPlaces.LeviLA
