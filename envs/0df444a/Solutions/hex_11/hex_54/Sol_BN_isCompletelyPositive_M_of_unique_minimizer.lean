-- Prove2me | solution 1 for BN.isCompletelyPositive_M_of_unique_minimizer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:00:26.334309+00:00
-- url     : https://prove2.me/submissions/114324ae-32af-4ec5-a713-60513f7900f9

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_16.hex_90.Thm_BN_normalize_inner
import Theorems.hex_96.hex_2f.Thm_BN_isCompletelyPositive_M_smul_sq_iff
import Theorems.hex_a9.hex_d2.Thm_BN_isCompletelyPositive_M_iff_submatrix
import Theorems.hex_8a.hex_29.Thm_BN_gram_rotateTo
import Theorems.hex_6a.hex_2c.Thm_BN_gram_smul_vec
import Theorems.hex_8b.hex_4b.Thm_BN_gram_eq_Xconfig_submatrix
import Theorems.hex_41.hex_2e.Thm_BN_exists_config_of_unique_minimizer
import Theorems.hex_8a.hex_bb.Thm_BN_isCompletelyPositive_M_Xconfig_sorted
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix
import Theorems.hex_ab.hex_8c.Thm_BN_IsTotallyNonneg_apply
import Theorems.hex_ab.hex_83.Thm_BN_Xconfig_isSymm


set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 400000
namespace BN
theorem _root_.solution (z : n → Fin 2 → ℝ)
    (hnz : ∀ i, z i ≠ 0)
    (hopen : ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ ∀ i, 0 < w ⬝ᵥ z i)
    (hneg : ∃ i j, z i ⬝ᵥ z j < 0) (i0 : n)
    (hside : ∀ i, 0 ≤ det2 (normalize (z i0)) (z i))
    (huniq : ∀ i, det2 (normalize (z i0)) (z i) = 0 → i = i0) :
    IsCompletelyPositive (M (gram z)) := by
  obtain ⟨k, p, hk, s, t, ρ, x, e, c, hc, hs, ht, hρ, hx, hz⟩ :=
    exists_config_of_unique_minimizer z hnz hopen hneg i0 hside huniq
  haveI : NeZero k := ⟨hk.ne'⟩
  set u := normalize (z i0)
  have hu : u ⬝ᵥ u = 1 := normalize_inner (hnz i0)
  let z' : n → Fin 2 → ℝ := fun i => c • rotateTo u (z i)
  have hgram : gram z' = (c ^ 2) • gram z := by
    change gram (fun i => c • rotateTo u (z i)) = _
    rw [gram_smul_vec, gram_rotateTo u hu]
  apply (isCompletelyPositive_M_smul_sq_iff hc (gram z)).mpr
  rw [← hgram]
  have hz' : ∀ i, z' i = configVec s t ρ x (e i) := hz
  have hsub : gram z' = (Xconfig s t ρ x).submatrix e e :=
    gram_eq_Xconfig_submatrix hz'
  have he : Function.Injective (e : n → ConfigIdx k p) := e.injective
  have hzero : ∀ α, α ∉ Set.range (e : n → ConfigIdx k p) →
      ∀ β, Xconfig s t ρ x α β = 0 := by
    intro α hα
    exact (hα ⟨e.symm α, Equiv.apply_symm_apply _ _⟩).elim
  rw [hsub]
  exact (isCompletelyPositive_M_iff_submatrix (n := ConfigIdx k p)
      (Xconfig_isSymm s t ρ x) he hzero).mp
    (isCompletelyPositive_M_Xconfig_sorted s t ρ x hs ht hρ hx)
end BN
