-- Prove2me | solution 1 for GlobalTheory.ChiGrid.StairConj.mem_mul_inv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:07:37.458867+00:00
-- url     : https://prove2.me/submissions/6a9f6c8c-4aec-4ebc-88a6-a558cdf42d96

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_66.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMulInvIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChiGrid GlobalTheory.ChiGrid.StairConj
namespace GlobalTheory.ChiGrid.StairConj
theorem _root_.solution {E : Type} [Field E] [NumberField E] (c : E → E) (hc : ∀ x, c (c x) = x)
    (hm : ∀ x y, c (x * y) = c x * c y) {A A' B B' : FractionalIdeal (𝓞 E)⁰ E} (hB : B ≠ 0) (hB' : B' ≠ 0)
    (hA : ∀ x, x ∈ A' ↔ c x ∈ A) (hBB : ∀ x, x ∈ B' ↔ c x ∈ B) (x : E) :
    x ∈ A' * B'⁻¹ ↔ c x ∈ A * B⁻¹ := by
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, FractionalIdeal.mem_div_iff_of_ne_zero hB,
    FractionalIdeal.mem_div_iff_of_ne_zero hB']
  constructor
  · intro h y hy
    have h1 := (hA _).1 (h (c y) ((hBB _).2 (by rwa [hc])))
    rwa [hm, hc] at h1
  · intro h y hy
    rw [hA, hm]
    exact h _ ((hBB _).1 hy)
end GlobalTheory.ChiGrid.StairConj
