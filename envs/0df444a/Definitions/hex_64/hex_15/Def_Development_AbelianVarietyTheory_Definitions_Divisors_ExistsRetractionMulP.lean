-- Prove2me | Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:07:56.593424+00:00
-- url     : https://prove2.me/theorems/6415facc-442e-48bf-8b51-b838460355b5
-- title:
--   Exists Retraction Mul P
-- statement:
--   Definitions and structural lemmas for Exists Retraction Mul P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsRetractionMulP.lean

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Theorems.hex_f4.hex_42.Thm_GlobalTheory_PDiv_kerIdeal_comp_of_surjective
import Theorems.hex_22.hex_5b.Thm_GlobalTheory_PDiv_kerIdeal_of_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Coalgebra
namespace GlobalTheory.HTPair
open GlobalTheory.PDiv
structure QuotTower {p : ℕ} {O : Type} [CommRing O] (G : PDivGroup p O) : Type 1 where

  B : ℕ → Type
  [commRing : ∀ m, CommRing (B m)]
  [hopf : ∀ m, HopfAlgebra O (B m)]
  [cocomm : ∀ m, IsCocomm O (B m)]
  [finite : ∀ m, Module.Finite O (B m)]
  [projective : ∀ m, Module.Projective O (B m)]

  j : ∀ m, B m →ₐc[O] G.A (m + 1)

  ρ : ∀ m, G.A (m + 1) →ₗ[O] B m

  r : ∀ m, B (m + 1) →ₐc[O] B m

  s : ∀ m, G.A m →ₐc[O] B m

  ρ_j : ∀ m b, ρ m (j m b) = b

  r_surjective : ∀ m, Function.Surjective (r m)

  j_r : ∀ m b, j m (r m b) = G.res (m + 1) (j (m + 1) b)

  j_s : ∀ m a, j m (s m a) = G.mulP m a

  tors_le : ∀ m, torsionIdeal O (G.A (m + 1)) p ≤ kerIdeal (j m)
attribute [instance] QuotTower.commRing QuotTower.hopf QuotTower.cocomm QuotTower.finite
  QuotTower.projective
def IsInv {O A : Type} [CommRing O] [CommRing A] [HopfAlgebra O A]
    (Q : Subgroup (WithConv (A →ₐ[O] O))) (a : A) : Prop :=
  ∀ x : WithConv (A →ₐ[O] O), ∀ q ∈ Q, (x * q).ofConv a = x.ofConv a
def ptIdeal {O A : Type} [CommRing O] [CommRing A] [HopfAlgebra O A]
    (Q : Subgroup (WithConv (A →ₐ[O] O))) : Ideal A :=
  ⨅ q : Q, RingHom.ker q.1.ofConv
def QuotTower.trivial {p : ℕ} {O : Type} [CommRing O] (G : PDivGroup p O) : QuotTower G where
  B m := G.A (m + 1)
  j _ := BialgHom.id O _
  ρ _ := LinearMap.id
  r m := G.res (m + 1)
  s m := G.mulP m
  ρ_j _ _ := rfl
  r_surjective m := G.res_surjective (m + 1)
  j_r _ _ := rfl
  j_s _ _ := rfl
  tors_le m := by
    rw [kerIdeal_of_surjective (f := BialgHom.id O (G.A (m + 1))) Function.surjective_id,
      ← kerIdeal_of_surjective (f := BialgHom.id O (G.A (m + 1))) Function.surjective_id]
    have h := kerIdeal_comp_of_surjective (mulBy O (G.A (m + 1)) p)
      (f := BialgHom.id O (G.A (m + 1))) Function.surjective_id
    rw [kerIdeal_of_surjective (f := BialgHom.id O (G.A (m + 1))) Function.surjective_id]
    refine Ideal.map_le_iff_le_comap.2 fun a ha => ?_
    have ha' : counit (R := O) a = 0 := ha
    change counit (R := O) (mulBy O (G.A (m + 1)) p a) = 0
    rw [CoalgHomClass.counit_comp_apply, ha']
theorem exists_retraction_mulP {p : ℕ} {O : Type} [CommRing O] (G : PDivGroup p O) (m : ℕ) :
    ∃ ρ : G.A (m + 1) →ₗ[O] G.A m, ∀ a, ρ (G.mulP m a) = a := by
  let f : G.A m →ₗ[O] G.A (m + 1) := (G.mulP m : G.A m →ₐ[O] G.A (m + 1)).toLinearMap
  have hs : Function.Surjective f.dualMap := fun φ => by
    obtain ⟨ψ, hψ⟩ := G.dual_mulP_surjective m (WithConv.toConv φ)
    exact ⟨ψ.ofConv, congrArg WithConv.ofConv hψ⟩
  obtain ⟨σ, hσ⟩ := f.dualMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  refine ⟨(Module.evalEquiv O (G.A m)).symm.toLinearMap ∘ₗ σ.dualMap ∘ₗ
    (Module.evalEquiv O (G.A (m + 1))).toLinearMap, fun a => ?_⟩
  change (Module.evalEquiv O (G.A m)).symm _ = a
  rw [LinearEquiv.symm_apply_eq]
  ext φ
  exact LinearMap.congr_fun (LinearMap.congr_fun hσ φ) a
def QuotTower.full {p : ℕ} {O : Type} [CommRing O] (G : PDivGroup p O) : QuotTower G where
  B m := G.A m
  j m := G.mulP m
  ρ m := (exists_retraction_mulP G m).choose
  r m := G.res m
  s _ := BialgHom.id O _
  ρ_j m := (exists_retraction_mulP G m).choose_spec
  r_surjective := G.res_surjective
  j_r m b := by rw [G.mulP_res, G.res_mulP]
  j_s _ _ := rfl
  tors_le m := by
    rw [← kerIdeal_comp_of_surjective _ (G.res_surjective m), G.mulP_comp_res]
example {p : ℕ} {O : Type} [CommRing O] (G : PDivGroup p O) (m : ℕ) :
    (QuotTower.full G).B m = G.A m := rfl
example {p : ℕ} {O : Type} [CommRing O] (G : PDivGroup p O) (m : ℕ) (a : G.A m) :
    (QuotTower.full G).j m a = G.mulP m a := rfl
end GlobalTheory.HTPair


