-- Prove2me | Definitions.hex_ae.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KmapSubMemOfASet
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_KmapSubMemOfASet
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:20.031248+00:00
-- url     : https://prove2.me/theorems/ae1832c3-2be4-50e9-a4b6-2757c6a2ef23
-- title:
--   Kmap Sub Mem Of ASet
-- statement:
--   Definitions and structural lemmas for Kmap Sub Mem Of ASet, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KmapSubMemOfASet.lean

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
namespace GlobalTheory.KZ.GalCont
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
theorem exp_inj (X : Tower Ω ε) : Function.Injective X.exp :=
  X.exp.toRingHom.injective
theorem gal_eq_of_coeff (X : Tower Ω ε) (s : Ω ≃ₐ[ℚ] Ω) (f : X.K)
    (h : ∀ r, s ((X.exp f).coeff r) = (X.exp f).coeff r) : X.gal s f = f := by
  apply exp_inj X
  ext r
  rw [X.gal_exp]
  exact h r
theorem coeff_alg (c : Ω) (r : ℚ) :
    ((algebraMap Ω (HahnSeries ℚ Ω)) c).coeff r = if r = 0 then c else 0 := by
  rw [HahnSeries.algebraMap_apply']
  simp [PowerSeries.algebraMap_apply, HahnSeries.coeff_single, eq_comm]
theorem gal_algebraMap (X : Tower Ω ε) (s : Ω ≃ₐ[ℚ] Ω) (c : Ω) (hc : s c = c) :
    X.gal s (algebraMap Ω X.K c) = algebraMap Ω X.K c := by
  apply gal_eq_of_coeff
  intro r
  rw [AlgHom.commutes, coeff_alg]
  split_ifs
  · exact hc
  · exact map_zero s
def fixSet (X : Tower Ω ε) : Set X.K :=
  {f | ∃ E : Finset Ω, ∀ s : Ω ≃ₐ[ℚ] Ω, (∀ x ∈ E, s x = x) → X.gal s f = f}
def fixField (X : Tower Ω ε) : IntermediateField Ω X.K where
  carrier := fixSet X
  mul_mem' := by
    classical
    rintro a b ⟨E, hE⟩ ⟨F, hF⟩
    refine ⟨E ∪ F, fun s hs => ?_⟩
    rw [map_mul, hE s (fun x hx => hs x (Finset.mem_union_left _ hx)),
      hF s (fun x hx => hs x (Finset.mem_union_right _ hx))]
  add_mem' := by
    classical
    rintro a b ⟨E, hE⟩ ⟨F, hF⟩
    refine ⟨E ∪ F, fun s hs => ?_⟩
    rw [map_add, hE s (fun x hx => hs x (Finset.mem_union_left _ hx)),
      hF s (fun x hx => hs x (Finset.mem_union_right _ hx))]
  algebraMap_mem' c := ⟨{c}, fun s hs => gal_algebraMap X s c (hs c (Finset.mem_singleton_self c))⟩
  inv_mem' := by
    rintro a ⟨E, hE⟩
    exact ⟨E, fun s hs => by rw [map_inv₀, hE s hs]⟩
end GlobalTheory.KZ.GalCont


