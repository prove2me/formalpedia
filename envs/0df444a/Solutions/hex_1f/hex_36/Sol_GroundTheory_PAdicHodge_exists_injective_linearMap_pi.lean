-- Prove2me | solution 1 for GroundTheory.PAdicHodge.exists_injective_linearMap_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:45:34.772876+00:00
-- url     : https://prove2.me/submissions/cae95753-7ce2-4e9b-b9ae-07b40388b767

import Mathlib
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open Module Submodule
variable {R : Type*} [CommRing R] [IsDomain R]
variable {M : Type*} [AddCommGroup M] [Module R M]
namespace GroundTheory.PAdicHodge
theorem _root_.solution [Module.Finite R M] [IsTorsionFree R M] :
    ∃ (n : ℕ) (f : M →ₗ[R] (Fin n → R)), Function.Injective f := by
  classical
  obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := M)
  obtain ⟨I, indepI, hI⟩ := exists_maximal_linearIndepOn R s
  let N := span R (Set.range (fun i : I => s i))
  let b : Basis I R N := Basis.span indepI
  have exists_a : ∀ i : Fin k, ∃ a : R, a ≠ 0 ∧ a • s i ∈ N := by
    intro i
    by_cases hi : i ∈ I
    · exact ⟨1, one_ne_zero, by
        rw [one_smul]; exact subset_span ⟨⟨i, hi⟩, rfl⟩⟩
    · obtain ⟨a, ha, ha'⟩ := hI i hi
      refine ⟨a, ha, ?_⟩
      have : s '' I = Set.range (fun i : I => s i) := Set.image_eq_range s I
      rw [this] at ha'
      exact ha'
  choose a ha ha' using exists_a
  let A : R := ∏ i, a i
  have hA : A ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)
  have hAM : ∀ x : M, A • x ∈ N := by
    intro x
    have hx : x ∈ span R (Set.range s) := by rw [hs]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      have : A • s i = (∏ j ∈ ({i}ᶜ : Finset (Fin k)), a j) • a i • s i := by
        rw [← mul_smul, ← Fintype.prod_eq_prod_compl_mul i]
      rw [this]
      exact N.smul_mem _ (ha' i)
    | zero => simp
    | add y z _ _ hy hz => rw [smul_add]; exact N.add_mem hy hz
    | smul r y _ hy => rw [smul_comm]; exact N.smul_mem r hy
  let φ : M →ₗ[R] N := LinearMap.codRestrict N (A • LinearMap.id) (fun x => by simpa using hAM x)
  have hφ : Function.Injective φ := by
    intro x y hxy
    have : A • x = A • y := by simpa [φ] using congrArg Subtype.val hxy
    exact smul_right_injective M hA this
  have : Finite I := Set.toFinite I
  let b' := b.reindex (Finite.equivFin I)
  exact ⟨Nat.card I, b'.equivFun.toLinearMap.comp φ, b'.equivFun.injective.comp hφ⟩
end GroundTheory.PAdicHodge
