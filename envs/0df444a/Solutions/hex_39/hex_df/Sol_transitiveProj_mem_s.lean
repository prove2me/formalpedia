-- Prove2me | solution 1 for transitiveProj_mem_s
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:05:16.633722+00:00
-- url     : https://prove2.me/submissions/cdfd9f8b-2471-4703-8023-8339dd9b55fb

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
import Theorems.hex_14.hex_c2.Thm_transitiveProj_of_le
import Theorems.hex_dc.hex_da.Thm_transitiveProj_mem_nets

set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {s : Set A} {D : ℝ} (dn : DyadicNets s D)
    (hnet_nonempty : ∀ k, (dn.nets k).Nonempty)
    (K k : ℕ) (u : A) (hu : u ∈ dn.nets K) :
    transitiveProj dn hnet_nonempty K k u ∈ s := by
  by_cases hk : K ≤ k
  · rw [transitiveProj_of_le dn hnet_nonempty K k hk]
    exact dn.nets_subset K hu
  · push Not at hk
    exact dn.nets_subset k (transitiveProj_mem_nets dn hnet_nonempty K k hk u)
