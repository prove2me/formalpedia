-- Prove2me | solution 1 for transitiveProj_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:51:54.083784+00:00
-- url     : https://prove2.me/submissions/a19a5e11-31bf-4797-b11a-1066c8fb7397

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining

set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {s : Set A} {D : ℝ} (dn : DyadicNets s D)
    (hnet_nonempty : ∀ k, (dn.nets k).Nonempty)
    (K k : ℕ) (hk : k < K) (u : A) :
    transitiveProj dn hnet_nonempty K k u =
      projectToNet dn k (hnet_nonempty k) (transitiveProj dn hnet_nonempty K (k + 1) u) := by
  conv_lhs => unfold transitiveProj
  simp [not_le.mpr hk]
