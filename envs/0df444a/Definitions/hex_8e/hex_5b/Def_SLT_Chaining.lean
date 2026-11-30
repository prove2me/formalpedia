-- Prove2me | Definitions.hex_8e.hex_5b.Def_SLT_Chaining
-- name    : SLT_Chaining
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:51:06.943918+00:00
-- url     : https://prove2.me/theorems/8e5ba00a-2098-5333-9bae-3a21294e05bf
-- title:
--   Chaining
-- statement:
--   Definitions and structural lemmas for Chaining, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
def dyadicScale (D : ℝ) (k : ℕ) : ℝ := D * (2 : ℝ)^(-(k : ℤ))
lemma dyadicScale_pos {D : ℝ} (hD : 0 < D) (k : ℕ) : 0 < dyadicScale D k := by
  unfold dyadicScale
  apply mul_pos hD
  apply zpow_pos (by norm_num : (0 : ℝ) < 2)
structure DyadicNets (s : Set A) (D : ℝ) where
  /-- The epsilon-net at each level -/
  nets : ℕ → Finset A
  /-- Each net is indeed an epsilon-net at the appropriate scale -/
  isNet : ∀ k, IsENet (nets k) (dyadicScale D k) s
  /-- Each net consists of points in s -/
  nets_subset : ∀ k, (nets k : Set A) ⊆ s
structure GoodDyadicNets (s : Set A) (D : ℝ) (hD : 0 < D) (hs : TotallyBounded s) extends DyadicNets s D where
  /-- Each net at scale k has cardinality ≤ coveringNumber at scale k+1 -/
  card_bound : ∀ k, (nets k).card ≤ (coveringNumber (dyadicScale D (k + 1)) s).untop
      (ne_top_of_lt (coveringNumber_lt_top_of_totallyBounded (dyadicScale_pos hD (k + 1)) hs))
def nearestInFinset (t : Finset A) (ht : t.Nonempty) (x : A) : A :=
  -- Just use the witness from the nonempty condition if we can't find argmin
  -- This is a simple definition that doesn't require complicated API
  Classical.choose (Finset.exists_mem_eq_inf' ht (fun y => dist x y))
def projectToNet {s : Set A} {D : ℝ} (dn : DyadicNets s D) (k : ℕ)
    (ht : (dn.nets k).Nonempty) (x : A) : A :=
  nearestInFinset (dn.nets k) ht x
def transitiveProj {s : Set A} {D : ℝ} (dn : DyadicNets s D)
    (hnet_nonempty : ∀ k, (dn.nets k).Nonempty)
    (K k : ℕ) (u : A) : A :=
  if h : K ≤ k then u
  else projectToNet dn k (hnet_nonempty k) (transitiveProj dn hnet_nonempty K (k + 1) u)
termination_by K - k
end


