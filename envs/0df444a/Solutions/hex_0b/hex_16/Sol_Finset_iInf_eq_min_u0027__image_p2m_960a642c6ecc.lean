-- Prove2me | solution 1 for Finset.iInf_eq_min_u0027__image_p2m_960a642c6ecc
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:09:38.572355+00:00
-- url     : https://prove2.me/submissions/3d973564-92d6-4c06-808c-71e9e84062db

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
import Mathlib.Tactic


variable {α ι : Type*} [CompleteLinearOrder α]

-- Move those next to the ciInf/ciSup versions

theorem _root_.solution (f : ι → α) {s : Finset ι} (h : s.Nonempty)
    (h' : (s.image f).Nonempty := by simpa using h) :
    ⨅ i ∈ s, f i = (s.image f).min' h'  := by
  apply le_antisymm
  · obtain ⟨i, hi, he⟩ := Finset.mem_image.1 (Finset.min'_mem _ h')
    rw [← he]
    exact iInf₂_le i hi
  · exact le_iInf₂ fun i hi => Finset.min'_le _ _ (Finset.mem_image_of_mem f hi)


