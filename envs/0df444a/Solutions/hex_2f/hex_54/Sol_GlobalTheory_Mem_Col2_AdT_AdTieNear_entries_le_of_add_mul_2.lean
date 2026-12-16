-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.AdT.AdTieNear.entries_le_of_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T06:29:04.43852+00:00
-- url     : https://prove2.me/submissions/040d0cfe-71a8-4be6-a1e9-72fa1b19156e

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_7f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletionStatement
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_53.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalAutomorphismsNearSameAdelicCongruent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.AdTieNear
theorem _root_.solution {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) K) (c : WithZero (Multiplicative ℤ)) (hA : ∀ r s, v (A r s) < 1)
    (h : ∀ r s, v ((D + A * D) r s) ≤ c) (r s : Fin n) : v (D r s) ≤ c := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨⟨r0, s0⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n × Fin n))
    (fun p => v (D p.1 p.2)) ⟨(r, s), Finset.mem_univ _⟩
  have hM : v (D r s) ≤ v (D r0 s0) := hmax (r, s) (Finset.mem_univ _)
  have hpos : v (D r0 s0) ≠ 0 := (lt_of_le_of_lt zero_le' (hcon.trans_le hM)).ne'
  have hlt : v ((A * D) r0 s0) < v (D r0 s0) := by
    rw [Matrix.mul_apply]
    apply v.map_sum_lt hpos
    intro j _
    rw [map_mul]
    calc v (A r0 j) * v (D j s0) ≤ v (A r0 j) * v (D r0 s0) :=
          by gcongr; exact hmax (j, s0) (Finset.mem_univ _)
      _ < 1 * v (D r0 s0) := mul_lt_mul_of_pos_right (hA r0 j) (zero_lt_iff.mpr hpos)
      _ = v (D r0 s0) := one_mul _
  have heq : v ((D + A * D) r0 s0) = v (D r0 s0) := by
    rw [Matrix.add_apply]
    exact v.map_add_eq_of_lt_left hlt
  have h2 := h r0 s0
  rw [heq] at h2
  exact absurd (hcon.trans_le hM) (not_lt.mpr h2)
