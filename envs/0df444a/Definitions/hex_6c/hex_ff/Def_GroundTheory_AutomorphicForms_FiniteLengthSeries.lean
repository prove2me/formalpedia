-- Prove2me | Definitions.hex_6c.hex_ff.Def_GroundTheory_AutomorphicForms_FiniteLengthSeries
-- name    : GroundTheory_AutomorphicForms_FiniteLengthSeries
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:15:06.015131+00:00
-- url     : https://prove2.me/theorems/6cff47b1-6abe-5d0c-b191-0e4615e4b831
-- title:
--   Finite Length Series
-- statement:
--   Definitions and structural lemmas for Finite Length Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthSeries.lean

import Mathlib
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Automorphic
open Function Parabolic
universe u
section Series
variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V}
def subquotientRep (A B : Subrepresentation ρ) :
    Representation ℂ G (B.toSubmodule ⧸ A.toSubmodule.comap B.toSubmodule.subtype) :=
  Representation.quotient B.toRepresentation (A.toSubmodule.comap B.toSubmodule.subtype)
    (fun g _ hx => A.apply_mem_toSubmodule g hx)
def subquotientMk (A B : Subrepresentation ρ) :
    Representation.IntertwiningMap B.toRepresentation (subquotientRep A B) :=
  quotientMk _ _
def subrepInclusionOfLE {A B : Subrepresentation ρ} (h : A ≤ B) :
    Representation.IntertwiningMap A.toRepresentation B.toRepresentation :=
  ⟨Submodule.inclusion (p := A.toSubmodule) (p' := B.toSubmodule) fun _ hx => h hx,
    fun _ => LinearMap.ext fun _ => rfl⟩
variable {W U : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {α : Representation ℂ G W} {γ : Representation ℂ G U}
end Series
namespace Parabolic
open Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
section IndMap
variable {β : Fin n → ℕ} {W W' W'' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup W''] [Module ℂ W''] {σ : Representation ℂ (levi F n β) W}
  {σ' : Representation ℂ (levi F n β) W'} {σ'' : Representation ℂ (levi F n β) W''}
theorem comp_mem_parabolicIndSpace (f : Representation.IntertwiningMap σ σ')
    {φ : GL (Fin n) F → W} (hφ : φ ∈ parabolicIndSpace F n β σ) :
    (f ∘ φ) ∈ parabolicIndSpace F n β σ' := by
  obtain ⟨h1, K, hK, hφK⟩ := hφ
  refine ⟨fun p g => ?_, K, hK, fun k hk g => ?_⟩
  · show f (φ ((p : GL (Fin n) F) * g)) = inflateTwist F n β σ' p (f (φ g))
    rw [h1 p g, inflateTwist_apply, inflateTwist_apply, map_smul,
      Representation.IntertwiningMap.isIntertwining]
  · show f (φ (g * k)) = f (φ g)
    rw [hφK k hk g]
def parabolicIndMap (f : Representation.IntertwiningMap σ σ') :
    Representation.IntertwiningMap (parabolicInd F n β σ) (parabolicInd F n β σ') where
  toLinearMap :=
    { toFun := fun φ => ⟨f ∘ (φ : GL (Fin n) F → W), comp_mem_parabolicIndSpace f φ.2⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add f _ _)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => map_smul f _ _) }
  isIntertwining' _ := LinearMap.ext fun _ => rfl
end IndMap
section Jacquet
variable {V : Type u} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
end Jacquet
end Parabolic
end GroundTheory.Automorphic


