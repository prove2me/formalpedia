-- Prove2me | solution 1 for Formalism.MainNotions.N.length_torsionBy_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:58:42.142382+00:00
-- url     : https://prove2.me/submissions/453d0cf7-5ebb-4f7b-a203-cc8e529ba3c5

import Mathlib
import Definitions.hex_32.hex_a7.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseLen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N
section Len
variable {O : Type} [CommRing O]
private theorem length_le_length_ker_add_length {N P : Type} [AddCommGroup N] [Module O N]
    [AddCommGroup P] [Module O P] (f : N →ₗ[O] P) :
    Module.length O N ≤ Module.length O ↥(LinearMap.ker f) + Module.length O P := by
  have hs : Function.Surjective f.rangeRestrict := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  have hex : Function.Exact (LinearMap.ker f).subtype f.rangeRestrict := by
    first
      | exact LinearMap.exact_iff.2 (by rw [LinearMap.ker_rangeRestrict, Submodule.range_subtype])
      | exact fun y => ⟨fun hy => ⟨⟨y, LinearMap.mem_ker.2 (congrArg Subtype.val hy)⟩, rfl⟩,
          by rintro ⟨z, rfl⟩; exact Subtype.ext (LinearMap.mem_ker.1 z.2)⟩
  rw [Module.length_eq_add_of_exact (LinearMap.ker f).subtype f.rangeRestrict
    Subtype.val_injective hs hex]
  exact add_le_add le_rfl
    (Module.length_le_of_injective (LinearMap.range f).subtype Subtype.val_injective)
end Len
section Quot
variable {O LL V : Type} [CommRing O] [Field LL] [Algebra O LL] [AddCommGroup V] [Module LL V] [Module O V]
  [IsScalarTower O LL V]
end Quot
end Formalism.MainNotions.N
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
variable {O : Type} [CommRing O]
namespace Formalism.MainNotions.N
theorem _root_.solution {M : Type} [AddCommGroup M] [Module O M] (a : O) (c : ℕ) :
    Module.length O ↥(Submodule.torsionBy O M (a ^ c)) ≤ (c : ℕ∞) * Module.length O ↥(Submodule.torsionBy O M a) := by
  induction c with
  | zero =>
    have hs : Subsingleton ↥(Submodule.torsionBy O M (a ^ 0)) := by
      refine ⟨fun x y => Subtype.ext ?_⟩
      have h1 : ∀ z : M, a ^ 0 • z = 0 → z = 0 := fun z hz => by
        rwa [pow_zero, one_smul] at hz
      have hx := x.2
      have hy := y.2
      rw [Submodule.mem_torsionBy_iff] at hx hy
      rw [h1 _ hx, h1 _ hy]
    have h0 : Module.length O ↥(Submodule.torsionBy O M (a ^ 0)) = 0 := by
      first
        | exact Module.length_eq_zero_iff.2 hs
        | exact Module.length_eq_zero
    rw [h0]
    first
      | exact zero_le _
      | exact zero_le
      | simp
  | succ c ih =>
    have hpow : a * a ^ c = a ^ (c + 1) := by ring
    let f : ↥(Submodule.torsionBy O M (a ^ (c + 1))) →ₗ[O] ↥(Submodule.torsionBy O M a) :=
      LinearMap.codRestrict (Submodule.torsionBy O M a)
        (a ^ c • (Submodule.torsionBy O M (a ^ (c + 1))).subtype) (fun x => by
          have hx := x.2
          rw [Submodule.mem_torsionBy_iff] at hx
          rw [Submodule.mem_torsionBy_iff]
          show a • a ^ c • (x : M) = 0
          rw [smul_smul, hpow]
          exact hx)
    let g : ↥(LinearMap.ker f) →ₗ[O] ↥(Submodule.torsionBy O M (a ^ c)) :=
      LinearMap.codRestrict (Submodule.torsionBy O M (a ^ c))
        ((Submodule.torsionBy O M (a ^ (c + 1))).subtype ∘ₗ (LinearMap.ker f).subtype) (fun y => by
          have hy := congrArg Subtype.val (LinearMap.mem_ker.1 y.2)
          rw [Submodule.mem_torsionBy_iff]
          exact hy)
    have hg : Function.Injective g := by
      intro y z h
      have h' := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h')
    calc Module.length O ↥(Submodule.torsionBy O M (a ^ (c + 1)))
        ≤ Module.length O ↥(LinearMap.ker f) + Module.length O ↥(Submodule.torsionBy O M a) :=
          length_le_length_ker_add_length f
      _ ≤ Module.length O ↥(Submodule.torsionBy O M (a ^ c)) +
            Module.length O ↥(Submodule.torsionBy O M a) :=
          add_le_add (Module.length_le_of_injective g hg) le_rfl
      _ ≤ (c : ℕ∞) * Module.length O ↥(Submodule.torsionBy O M a) +
            Module.length O ↥(Submodule.torsionBy O M a) :=
          add_le_add ih le_rfl
      _ = ((c + 1 : ℕ) : ℕ∞) * Module.length O ↥(Submodule.torsionBy O M a) := by
          push_cast
          ring
end Formalism.MainNotions.N
