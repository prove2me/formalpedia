-- Prove2me | solution 1 for TractableComposite.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T21:45:41.396163+00:00
-- url     : https://prove2.me/submissions/bdea6ba0-0c53-49dc-95db-673495c8643c

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Supermodularity_Monotonicity_SupermodularOn
import Definitions.hex_0b.hex_a5.Def_TractableComposite_phiBar
import Definitions.hex_6e.hex_17.Def_TractableComposite_vtx
import Definitions.hex_bd.hex_6c.Def_TractableComposite_Q
import Definitions.hex_47.hex_21.Def_TractableComposite_vertQ
import Definitions.hex_ca.hex_c2.Def_TractableComposite_concOn
import Definitions.hex_fb.hex_10.Def_TractableComposite_ConcaveExtendable
import Definitions.hex_1c.hex_c3.Def_TractableComposite_IsMovement
import Definitions.hex_5f.hex_fe.Def_TractableComposite_stairVtx
import Definitions.hex_4c.hex_31.Def_TractableComposite_stairSimplex
import Theorems.hex_18.hex_42.Thm_TractableComposite_lemma_2

open TractableComposite

namespace Prop4Aux

lemma vtx_affineIndependent {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (ha : ∀ i, StrictMono (a i)) (i : Fin d) :
    AffineIndependent ℝ (vtx a i) := by
  rw [affineIndependent_iff]
  intro s w hw0 hcomb j hj
  -- Extend w to all of Fin (n + 1) as w'
  let w' : Fin (n + 1) → ℝ := fun k => if k ∈ s then w k else 0
  have hw'_sum : ∑ k : Fin (n + 1), w' k = 0 := by
    rw [← Finset.sum_filter]
    have : Finset.univ.filter (fun k => k ∈ s) = s := by ext k; simp
    rwa [this]
  have hw'_comb : ∀ l : Fin (n + 1), ∑ k : Fin (n + 1), w' k * vtx a i k l = 0 := by
    intro l
    have h1 := congr_fun hcomb l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    have h2 : ∑ k : Fin (n + 1), w' k * vtx a i k l = ∑ k ∈ s, w k * vtx a i k l := by
      simp only [w', ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      have : Finset.univ.filter (fun k => k ∈ s) = s := by ext k; simp
      rw [this]
    rw [h2, h1]
  have htail_zero : ∀ l : Fin (n + 1), ∑ k : Fin (n + 1) with l ≤ k, w' k = 0 := by
    intro l
    refine Fin.cases ?_ ?_ l
    · have : Finset.univ.filter (fun k : Fin (n + 1) => (0 : Fin (n + 1)) ≤ k) = Finset.univ := by
        ext k; simp
      rwa [this]
    · intro r
      have hdiff : ∑ k : Fin (n + 1), w' k * (vtx a i k r.succ - vtx a i k r.castSucc) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hw'_comb r.succ, hw'_comb r.castSucc, sub_self]
      have hterm : ∀ k : Fin (n + 1),
          w' k * (vtx a i k r.succ - vtx a i k r.castSucc) =
            if r.succ ≤ k then w' k * (a i r.succ - a i r.castSucc) else 0 := by
        intro k
        simp only [vtx]
        split_ifs with hle
        · have h1 : min r.succ k = r.succ := min_eq_left hle
          have h2 : min r.castSucc k = r.castSucc :=
            min_eq_left ((Fin.castSucc_le_succ r).trans hle)
          rw [h1, h2]
        · have hlt : k ≤ r.castSucc := by
            rw [Fin.le_iff_val_le_val]
            rw [Fin.le_iff_val_le_val] at hle
            simp only [Fin.val_succ, Fin.val_castSucc] at hle ⊢
            omega
          have h1 : min r.succ k = k := min_eq_right (hlt.trans (Fin.castSucc_le_succ r))
          have h2 : min r.castSucc k = k := min_eq_right hlt
          rw [h1, h2, sub_self, mul_zero]
      simp_rw [hterm] at hdiff
      rw [← Finset.sum_filter, ← Finset.sum_mul] at hdiff
      have hpos : a i r.succ - a i r.castSucc ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt (ha i Fin.castSucc_lt_succ))
      exact (mul_eq_zero.mp hdiff).resolve_right hpos
  have hw'_zero : w' j = 0 := by
    by_cases hlt : j.val < n
    · have hfilt : Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k) =
          insert j (Finset.univ.filter (fun k : Fin (n + 1) => (⟨j.val + 1, by omega⟩ : Fin (n + 1)) ≤ k)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_iff_val_le_val, Fin.ext_iff]
        omega
      have h1 := htail_zero j
      rw [hfilt, Finset.sum_insert, htail_zero ⟨j.val + 1, by omega⟩, add_zero] at h1
      · exact h1
      · simp [Fin.le_iff_val_le_val]
    · have hfilt : Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k) = {j} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_iff_val_le_val, Fin.ext_iff]
        omega
      have h1 := htail_zero j
      rwa [hfilt, Finset.sum_singleton] at h1
  simpa [w', hj] using hw'_zero

lemma vtx_monotone {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (ha : ∀ i, StrictMono (a i)) (i : Fin d) :
    Monotone (vtx a i) := by
  intro j₁ j₂ hj l
  exact (ha i).monotone (min_le_min_left l hj)

lemma vtx_first {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ) (i : Fin d) (j : Fin (n + 1)) :
    vtx a i j 0 = vtx a i 0 0 := by
  simp [vtx]

end Prop4Aux

theorem solution {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i)) (φ : (Fin d → ℝ) → ℝ) (hφ : Continuous φ)
    (hext : ConcaveExtendable (Q a) (vertQ a) (phiBar φ))
    (hsup : Supermodularity.Monotonicity.SupermodularOn (phiBar φ) (vertQ a)) :
    (∀ s ∈ Q a, ∃ π : Fin (d * n) → Fin d, IsMovement π ∧ s ∈ stairSimplex (vtx a) π) ∧
    ∀ π : Fin (d * n) → Fin d, IsMovement π →
    ∀ w : Fin (d * n + 1) → ℝ, (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
      concOn (Q a) (phiBar φ) (∑ k, w k • stairVtx (vtx a) π k) =
        ∑ k, w k * phiBar φ (stairVtx (vtx a) π k) := by
  let _ := hφ
  exact TractableComposite.lemma_2 hd hn (vtx a)
    (Prop4Aux.vtx_affineIndependent a ha)
    (Prop4Aux.vtx_monotone a ha)
    (Prop4Aux.vtx_first a)
    (phiBar φ) hext hsup
