-- Prove2me | Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:13:17.426256+00:00
-- url     : https://prove2.me/theorems/2e2abaac-ece1-46d2-a824-b332da8c472a
-- title:
--   Hahn Series Coeff Ring Hom Map Coeff
-- statement:
--   Definitions and structural lemmas for Hahn Series Coeff Ring Hom Map Coeff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesCoeffRingHomMapCoeff.lean

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub


set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
namespace GlobalTheory.KroneckerCongruence
section Frob
variable {R : Type} [CommRing R]
end Frob
section Roots
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ}
end Roots
end GlobalTheory.KroneckerCongruence
namespace GlobalTheory.KroneckerCongruence
section Mat
end Mat
section Val
variable {Ω : Type} [Field Ω] (V : ValuationSubring Ω)
def liftV (x : HahnSeries ℚ Ω) (h : ∀ r, x.coeff r ∈ V) : HahnSeries ℚ V where
  coeff r := ⟨x.coeff r, h r⟩
  isPWO_support' := x.isPWO_support.mono fun r hr h0 => hr (Subtype.ext h0)
def hahnSeriesCoeffRingHomMap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : HahnSeries ℚ R →+* HahnSeries ℚ S where
  toFun x := x.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
end Val
end GlobalTheory.KroneckerCongruence
namespace GlobalTheory.KroneckerCongruence
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
end GlobalTheory.KroneckerCongruence
namespace GlobalTheory.KZ
end GlobalTheory.KZ


