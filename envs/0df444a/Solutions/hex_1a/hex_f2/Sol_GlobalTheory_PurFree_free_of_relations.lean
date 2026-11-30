-- Prove2me | solution 1 for GlobalTheory.PurFree.free_of_relations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:31:26.160806+00:00
-- url     : https://prove2.me/submissions/e4f65a8f-b04e-4a67-83d1-192224ed7d90

import Mathlib
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfIsIntegrallyClosed
import Theorems.hex_5a.hex_5f.Thm_GlobalTheory_PurFree_exists_span_fin_pred

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PurFree
namespace GlobalTheory.PurFree
theorem _root_.solution {R M : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (x y : R)
    (hx : x ∈ maximalIdeal R) (hy : y ∈ maximalIdeal R)
    (hrel : ∀ (n : ℕ) (e : Fin n → M), Submodule.span R (Set.range e) = ⊤ →
      ∀ a : Fin n → R, ∑ i, a i • e i = 0 → (∀ i, a i ∈ maximalIdeal R) →
      ∃ b c : Fin n → R, ∑ i, b i • e i = 0 ∧ ∑ i, c i • e i = 0 ∧ a = x • b + y • c) :
    Module.Free R M := by
  classical
  have hex : ∃ n, ∃ e : Fin n → M, Submodule.span R (Set.range e) = ⊤ := Module.Finite.exists_fin
  obtain ⟨e, he⟩ := Nat.find_spec hex
  have hmin : ∀ a : Fin (Nat.find hex) → R, ∑ i, a i • e i = 0 → ∀ i, a i ∈ maximalIdeal R := by
    intro a ha j
    by_contra hj
    have hu : IsUnit (a j) := by
      by_contra h'
      exact hj ((IsLocalRing.mem_maximalIdeal _).mpr h')
    have hle := Nat.find_min' hex (exists_span_fin_pred _ e he a ha j hu)
    have := j.pos
    omega
  let f := Fintype.linearCombination R e
  have hK : LinearMap.ker f ≤ maximalIdeal R • LinearMap.ker f := by
    intro a ha
    have ha' : ∑ i, a i • e i = 0 := by
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at ha; exact ha
    obtain ⟨b, c, hb, hc, rfl⟩ := hrel _ e he a ha' (hmin a ha')
    refine Submodule.add_mem _ (Submodule.smul_mem_smul hx ?_) (Submodule.smul_mem_smul hy ?_)
    · rw [LinearMap.mem_ker, Fintype.linearCombination_apply]; exact hb
    · rw [LinearMap.mem_ker, Fintype.linearCombination_apply]; exact hc
  have hbot : LinearMap.ker f = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) _
      (IsNoetherian.noetherian _) hK
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, he]
  exact Module.Free.of_equiv (LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hbot, hsurj⟩)
end GlobalTheory.PurFree
