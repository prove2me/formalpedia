-- Prove2me | solution 1 for GroundTheory.Global.Cyclotomic.exists_mem_decompositionDegreeImageIn_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:08.551901+00:00
-- url     : https://prove2.me/submissions/4ebfa6bc-f5a1-49c5-954f-9a7d15c226a2

import Mathlib
import Definitions.hex_15.hex_71.Def_GroundTheory_GlobalFields_GlobalReciprocity_PrimesAbove
import Definitions.hex_fb.hex_87.Def_GroundTheory_GlobalFields_GlobalReciprocity_DegreeLift
import Theorems.hex_c0.hex_5a.Thm_GroundTheory_Global_Cyclotomic_exists_mem_stabilizer_degreeComponent_ne_one
import Theorems.hex_dc.hex_ad.Thm_GroundTheory_Global_Cyclotomic_toPadicInt_degree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Cyclotomic
open IsDedekindDomain NumberField IntermediateField GroundTheory.LocalField.Abstract ProfiniteInteger
open scoped Pointwise GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable (P : Ideal (𝓞 ℚ̄))
namespace GroundTheory.Global.Cyclotomic
theorem _root_.solution [P.IsPrime] (p : ℕ) [Fact p.Prime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] (L : GroundTheory.Global.FiniteSubfield) (q : Nat.Primes) : ∃ e ∈ decompositionDegreeImageIn P L.1, toPadicInt q e ≠ 0 := by
  obtain ⟨σ, hσP, hσq⟩ := exists_mem_stabilizer_degreeComponent_ne_one (p := p) P q
  set N := (FiniteSubfield.galoisClosure L).1.fixingSubgroup
  have : N.Normal := CyclotomicSymbol.fixingSubgroup_normal (FiniteSubfield.galoisClosure L)
  have hn : N.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  refine ⟨_, ⟨σ ^ N.index, ⟨pow_mem hσP _, IntermediateField.fixingSubgroup_le
    (show L.1 ≤ (FiniteSubfield.galoisClosure L).1 from FiniteSubfield.le_galoisClosure L)
    (N.pow_index_mem σ)⟩, rfl⟩, ?_⟩
  show toPadicInt q (Multiplicative.toAdd (degree (σ ^ N.index))) ≠ 0
  rw [map_pow, toAdd_pow, map_nsmul, toPadicInt_degree, nsmul_eq_mul]
  refine mul_ne_zero (Nat.cast_ne_zero (R := ℤ_[q]).2 hn) fun h ↦ hσq ?_
  rw [← ofAdd_toAdd (degreeComponent q σ), h, ofAdd_zero]
end GroundTheory.Global.Cyclotomic
