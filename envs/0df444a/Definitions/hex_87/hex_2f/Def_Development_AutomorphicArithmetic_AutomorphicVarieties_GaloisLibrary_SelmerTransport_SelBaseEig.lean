-- Prove2me | Definitions.hex_87.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_SelBaseEig
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_SelBaseEig
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:19:46.817049+00:00
-- url     : https://prove2.me/theorems/872f4535-3ca9-4c74-a35b-f63276746cb9
-- title:
--   Sel Base Eig
-- statement:
--   Definitions and structural lemmas for Sel Base Eig, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/SelmerTransport/SelBaseEig.lean

import Definitions.hex_31.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_RestrictionMemInvariantH1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal UpperTheory.V.Base
namespace UpperTheory.V.Base.SelmerBaseEigenCoordinates
open TensorProduct
section Abstract
variable {R O ι : Type} [CommRing R] [CommRing O] [Algebra R O] [Fintype ι] (b : Module.Basis ι R O)
  {N N' : Type} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module O N']
structure Coords (J : N →+ N') (C : ι → N' →+ N) : Prop where
  smul : ∀ (r : R) x, J (r • x) = algebraMap R O r • J x
  sum : ∀ y, ∑ i, b i • J (C i y) = y
  coord : ∀ i (o : O) x, C i (o • J x) = b.repr o i • x
variable {b} {J : N →+ N'} {C : ι → N' →+ N}
theorem Coords.length [IsLocalRing R] [IsLocalRing O] [IsLocalHom (algebraMap R O)] (h : Coords b J C) :
    Module.length O N' =
      Module.length R N * Module.length O (O ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R O)) := by
  classical
  haveI : Module.Free R O := Module.Free.of_basis b
  let F : O →+ N →+ N' :=
    { toFun := fun o =>
        { toFun := fun x => o • J x
          map_zero' := by simp
          map_add' := fun x y => by simp [smul_add] }
      map_zero' := by ext; simp
      map_add' := fun o o' => by ext; simp [add_smul] }
  have hF : ∀ (r : R) (o : O) (x : N), F (r • o) x = F o (r • x) := by
    intro r o x
    show (r • o) • J x = o • J (r • x)
    rw [h.smul, smul_smul, Algebra.smul_def, mul_comm]
  let φ : O ⊗[R] N →+ N' := TensorProduct.liftAddHom F hF
  have hφ : ∀ (o : O) (x : N), φ (o ⊗ₜ[R] x) = o • J x := fun o x => by
    simp [φ, F, TensorProduct.liftAddHom_tmul]
  let ψ : N' → O ⊗[R] N := fun y => ∑ i, b i ⊗ₜ[R] C i y
  have hψφ : ∀ t, ψ (φ t) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp [ψ]
    | tmul o x =>
      simp only [ψ, hφ, h.coord]
      simp only [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, b.sum_repr]
    | add s t hs ht =>
      simp only [ψ, map_add, TensorProduct.tmul_add, Finset.sum_add_distrib] at hs ht ⊢
      rw [hs, ht]
  have hφψ : ∀ y, φ (ψ y) = y := by
    intro y
    simp only [ψ, map_sum, hφ, h.sum]
  have hφs : ∀ (o : O) t, φ (o • t) = o • φ t := by
    intro o t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul o' x => rw [TensorProduct.smul_tmul', hφ, hφ, smul_eq_mul, mul_smul]
    | add s t hs ht => rw [smul_add, map_add, map_add, hs, ht, smul_add]
  let e : N' ≃ₗ[O] O ⊗[R] N :=
    { toFun := ψ
      invFun := φ
      left_inv := hφψ
      right_inv := hψφ
      map_add' := fun y y' => by simp [ψ, map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      map_smul' := fun o y => by
        show ψ (o • y) = o • ψ y
        conv_lhs => rw [← hφψ y, ← hφs, hψφ] }
  rw [e.length_eq, IsLocalRing.length_baseChange]
end Abstract
section Coh
variable {G : Type} [Group G] [TopologicalSpace G]
  {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M] [DiscreteTopology M]
  {O M' : Type} [CommRing O] [AddCommGroup M'] [Module O M']
  [TopologicalSpace M'] [IsTopologicalAddGroup M'] [ContinuousConstSMul O M'] [DiscreteTopology M']
  (ρ : Representation R G M) (ρ' : Representation O G M') (u : M →+ M') (hu : ∀ g m, u (ρ g m) = ρ' g (u m))
  (U : Subgroup G)
def zMap : Z1U ρ U →+ Z1U ρ' U where
  toFun f := ⟨u ∘ f.1, continuous_of_discreteTopology.comp f.2.1, fun g h => by
    simp only [Function.comp_apply, f.2.2 g h, map_add]
    exact congrArg _ (hu _ _)⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero u)
  map_add' f f' := Subtype.ext (funext fun g => map_add u _ _)
def hMap : H1U ρ U →+ H1U ρ' U :=
  QuotientAddGroup.map (Submodule.toAddSubgroup _) (Submodule.toAddSubgroup _) (zMap ρ ρ' u hu U) fun f hf => by
    obtain ⟨m, hm⟩ := (mem_coboundaries1 _ _).1 hf
    refine (mem_coboundaries1 _ _).2 ⟨u m, fun g => ?_⟩
    have e : f.1 g = ρ g m - m := hm g
    change u (f.1 g) = ρ' g (u m) - u m
    rw [e, map_sub, hu]
end Coh
end UpperTheory.V.Base.SelmerBaseEigenCoordinates


