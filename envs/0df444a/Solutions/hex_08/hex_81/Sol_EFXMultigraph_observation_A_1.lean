-- Prove2me | solution 1 for EFXMultigraph.observation_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:05:44.495265+00:00
-- url     : https://prove2.me/submissions/92372019-9604-4111-8d3b-802d8fa3d96d

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles

set_option autoImplicit false


namespace EFXMultigraph
namespace PkgA

theorem prstep_min {G : Type*} [DecidableEq G] {k : ℕ} {v : Finset G → ℝ}
    (hmono : IsMonotoneValuation v) (hk : (Finset.univ : Finset (Fin k)).Nonempty)
    {Y Y' : Fin k → Finset G} (h : PRStep v Y Y') :
    Finset.univ.inf' hk (fun j => v (Y j)) ≤ Finset.univ.inf' hk (fun j => v (Y' j)) := by
  obtain ⟨j, _, _, i, hij, g, _, hlt, rfl⟩ := h
  apply Finset.le_inf'
  intro r _
  have hmin : Finset.univ.inf' hk (fun j => v (Y j)) ≤ v (Y j) :=
    Finset.inf'_le _ (Finset.mem_univ _)
  by_cases hrj : r = j
  · subst hrj
    simp only [Function.update_self]
    exact hmin.trans (hmono _ _ (Finset.subset_insert _ _))
  · rw [Function.update_of_ne hrj]
    by_cases hri : r = i
    · subst hri; rw [Function.update_self]; exact hmin.trans hlt.le
    · rw [Function.update_of_ne hri]; exact Finset.inf'_le _ (Finset.mem_univ _)

end PkgA
end EFXMultigraph

open EFXMultigraph in
theorem solution {m k : ℕ} (v : Finset (Fin m) → ℝ) (hnn : IsNonnegValuation v)
    (hmono : IsMonotoneValuation v) (Y Y' : Fin k → Finset (Fin m))
    (hdisj : Pairwise fun a b => Disjoint (Y a) (Y b)) (hk : (Finset.univ : Finset (Fin k)).Nonempty)
    (hY : PROutput v Y Y') :
    Finset.univ.inf' hk (fun j => v (Y j)) ≤ Finset.univ.inf' hk (fun j => v (Y' j)) := by
  obtain ⟨hr, -⟩ := hY
  induction hr with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans (PkgA.prstep_min hmono hk hs)
