-- Prove2me | solution 1 for GreedNorm.tbounded_cost_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:15:36.541295+00:00
-- url     : https://prove2.me/submissions/f97996af-2c45-476d-b5bf-7700c082e920

import Definitions.hex_ab.hex_48.Def_SymNormLoad_IsMonotoneSymmetricNorm
import Definitions.hex_13.hex_98.Def_GreedNorm_IsThreshold
import Definitions.hex_c1.hex_5a.Def_GreedNorm_expansion
import Definitions.hex_f4.hex_89.Def_GreedNorm_IsTBoundedVec

set_option autoImplicit false

open GreedNorm

theorem solution {m : ℕ} (ε : ℝ) (hε : 0 < ε) (t : ℕ → ℝ) (ht : IsThreshold m ε t)
    (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) (hvt : IsTBoundedVec ε t v)
    (g : (Fin m → ℝ) → ℝ) (hg : SymNormLoad.IsMonotoneSymmetricNorm g) :
    g v ≤ g (expansion m ε t) := by
  classical
  let p : Equiv.Perm (Fin m) := Tuple.sort (fun i => -v i)
  have hanti : Antitone (v ∘ p) := by
    intro i j hij
    have hh := (Tuple.monotone_sort (fun a => -v a)) hij
    exact neg_le_neg_iff.mp hh
  have hdom : v ∘ p ≤ expansion m ε t := by
    intro i
    have hm : 1 ≤ m := by
      have hi := i.isLt
      omega
    have hone : 1 ∈ POS m ε := by
      simp only [POS, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ⟨0, ?_⟩⟩
      simpa using Nat.min_eq_left hm
    let Q : Finset ℕ := (POS m ε).filter (fun ℓ => ℓ ≤ i.val + 1)
    have hQ : Q.Nonempty :=
      ⟨1, Finset.mem_filter.mpr ⟨hone, by omega⟩⟩
    have hprev : prev m ε (i.val + 1) ∈ Q := by
      simpa [prev, Q] using (Finset.sup_mem_of_nonempty (s := Q) (f := id) hQ)
    obtain ⟨hprevPOS, hprevle⟩ := Finset.mem_filter.mp hprev
    change v (p i) ≤ t (prev m ε (i.val + 1))
    by_contra hnot
    have hlt : t (prev m ε (i.val + 1)) < (v ∘ p) i := lt_of_not_ge hnot
    have hcount : i.val <
        (Finset.univ.filter (fun j => t (prev m ε (i.val + 1)) < (v ∘ p) j)).card :=
      (Tuple.lt_card_gt_iff_apply_gt_of_antitone hanti).mpr hlt
    have hcard :
        (Finset.univ.filter (fun j => t (prev m ε (i.val + 1)) < (v ∘ p) j)).card =
          (Finset.univ.filter (fun j => t (prev m ε (i.val + 1)) < v j)).card := by
      apply Finset.card_equiv p
      intro j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    rw [hcard] at hcount
    have hbound := hvt (prev m ε (i.val + 1)) hprevPOS
    omega
  calc
    g v = g (v ∘ p) := (hg.perm p v).symm
    _ ≤ g (expansion m ε t) := hg.mono _ _ (fun i => hv (p i)) hdom
