-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.LatTest.grLat_shear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:16:31.205147+00:00
-- url     : https://prove2.me/submissions/997fa9c3-f6b1-4c5f-9b25-d1a27b4f098b

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsDiffGenerator
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigSubEqDifferentSmulEigQuot
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatTest
open Module NumberField TensorProduct
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
  {V : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
namespace GlobalTheory.CompanionTheory.Ar.HT.LatTest
theorem _root_.solution (b : Basis (Fin 2) C V) (a : C) :
    grLat (Submodule.span O {b 0, a • b 0 + b 1}) b 0 = Submodule.span O {(1 : C)} := by
  apply le_antisymm
  · rintro _ ⟨x, ⟨hx, hF⟩, rfl⟩
    obtain ⟨o, o', rfl⟩ := Submodule.mem_span_pair.1 hx
    have h1 := b.flag_le_ker_coord (k := (0 : Fin 2).succ) (l := 1) (by decide) hF
    rw [LinearMap.mem_ker, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower] at h1
    have h2 : o' • (1 : C) = 0 := by simpa using h1
    change b.coord 0 _ ∈ _
    rw [map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
    have h3 : o' • a = 0 := by rw [← one_mul a, ← smul_mul_assoc, h2, zero_mul]
    refine Submodule.mem_span_singleton.2 ⟨o, ?_⟩
    simp [h3]
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨b 0, ⟨Submodule.subset_span (by simp), b.self_mem_flag (by decide)⟩, by simp⟩
end GlobalTheory.CompanionTheory.Ar.HT.LatTest
