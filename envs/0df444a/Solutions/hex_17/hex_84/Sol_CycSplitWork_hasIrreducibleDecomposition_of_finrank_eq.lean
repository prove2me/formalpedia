-- Prove2me | solution 1 for CycSplitWork.hasIrreducibleDecomposition_of_finrank_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:34:29.241847+00:00
-- url     : https://prove2.me/submissions/f9237c40-96c0-4a57-a788-1cb3cb4bd879

import Mathlib
import Definitions.hex_70.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CyclicSplitting_IrrDecomp
import Theorems.hex_30.hex_19.Thm_CycSplitWork_transportRep_character
import Theorems.hex_50.hex_29.Thm_CycSplitWork_transportRep_irreducible
import Theorems.hex_ee.hex_f7.Thm_CycSplitWork_character_eq_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
namespace CycSplitWork
open scoped BigOperators
section
variable {G : Type} [Group G] [Fintype G] {L : Type} [Field L] [CharZero L]
private theorem representation_mul_apply {V : Type} [AddCommGroup V] [Module L V]
    (σ : Representation L G V) (g h : G) (x : V) : σ (g * h) x = σ g (σ h x) := by
  rw [map_mul]
  rfl
private theorem representation_apply_inv_apply {V : Type} [AddCommGroup V] [Module L V]
    (σ : Representation L G V) (g : G) (x : V) : σ g (σ g⁻¹ x) = x := by
  rw [← representation_mul_apply, mul_inv_cancel, map_one]
  rfl
private theorem representation_inv_apply_apply {V : Type} [AddCommGroup V] [Module L V]
    (σ : Representation L G V) (g : G) (x : V) : σ g⁻¹ (σ g x) = x := by
  rw [← representation_mul_apply, inv_mul_cancel, map_one]
  rfl
private theorem subrepresentation_exists_equivariant_projection {V : Type} [AddCommGroup V] [Module L V]
    (σ : Representation L G V) (W : Subrepresentation σ) :
    ∃ P : V →ₗ[L] W.toSubmodule, (∀ w : W.toSubmodule, P w = w) ∧
      ∀ (g : G) (v : V), (P (σ g v) : V) = σ g (P v) := by
  classical
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl W.toSubmodule
  let π : V →ₗ[L] V := W.toSubmodule.subtype ∘ₗ W.toSubmodule.projectionOnto q hq
  have hπW : ∀ v, π v ∈ W.toSubmodule := fun v => (W.toSubmodule.projectionOnto q hq v).2
  have hπfix : ∀ w ∈ W.toSubmodule, π w = w := fun w hw => by
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hq ⟨w, hw⟩)
  let A : V →ₗ[L] V := ((Fintype.card G : L)⁻¹) • ∑ g : G, σ g⁻¹ ∘ₗ π ∘ₗ σ g
  have hA : ∀ v, A v = ((Fintype.card G : L)⁻¹) • ∑ g : G, σ g⁻¹ (π (σ g v)) := fun v => by
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    rfl
  have hAW : ∀ v, A v ∈ W.toSubmodule := fun v => by
    rw [hA]
    exact W.toSubmodule.smul_mem _
      (W.toSubmodule.sum_mem fun g _ => W.apply_mem_toSubmodule g⁻¹ (hπW _))
  have hfix : ∀ w ∈ W.toSubmodule, A w = w := fun w hw => by
    rw [hA]
    have h1 : ∀ g : G, σ g⁻¹ (π (σ g w)) = w := fun g => by
      rw [hπfix _ (W.apply_mem_toSubmodule g hw), representation_inv_apply_apply]
    simp only [h1, Finset.sum_const, Finset.card_univ]
    have hne : (Fintype.card G : L) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← Nat.cast_smul_eq_nsmul L, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hequiv : ∀ (h : G) (v : V), A (σ h v) = σ h (A v) := fun h v => by
    rw [hA, hA, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => ?_)
    simp only [Equiv.coe_mulRight]
    rw [mul_inv_rev, representation_mul_apply σ h⁻¹ g⁻¹, representation_mul_apply σ g h, representation_apply_inv_apply]
  exact ⟨LinearMap.codRestrict W.toSubmodule A hAW, fun w => Subtype.ext (hfix w w.2),
    fun g v => hequiv g v⟩
private theorem subrepresentation_exists_isCompl_subrepresentation {V : Type} [AddCommGroup V] [Module L V]
    (σ : Representation L G V) (W : Subrepresentation σ) :
    ∃ C : Subrepresentation σ, IsCompl W.toSubmodule C.toSubmodule := by
  obtain ⟨P, hP, hPeq⟩ := subrepresentation_exists_equivariant_projection σ W
  refine ⟨⟨LinearMap.ker P, ?_⟩, LinearMap.isCompl_of_proj hP⟩
  intro g v hv
  rw [LinearMap.mem_ker] at hv ⊢
  apply Subtype.ext
  rw [hPeq, hv]
  simp
end
end CycSplitWork
end

set_option autoImplicit false
set_option autoImplicit false
open CycSplitWork
open scoped BigOperators
variable {G : Type} [Group G] [Fintype G] {L : Type} [Field L] [CharZero L]
namespace CycSplitWork
theorem _root_.solution : ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (σ : Representation L G V), Module.finrank L V = n → ListDecomp σ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ σ hn
  by_cases h0 : n = 0
  · subst h0
    haveI : Subsingleton V := Module.finrank_zero_iff.mp hn
    refine ⟨[], by simp, fun g => ?_⟩
    have hz : σ g = 0 := LinearMap.ext fun v => Subsingleton.elim _ _
    show LinearMap.trace L V (σ g) = _
    rw [hz, map_zero]
    simp
  by_cases hirr : σ.IsIrreducible
  · let e : V ≃ₗ[L] (Fin n → L) :=
      LinearEquiv.ofFinrankEq V (Fin n → L) (by rw [hn, Module.finrank_fin_fun])
    refine ⟨[⟨n, transportRep e σ⟩], ?_, fun g => ?_⟩
    · intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact transportRep_irreducible e σ hirr
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact (transportRep_character e σ g).symm
  haveI hV : Nontrivial V := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    have := (Module.finrank_zero_iff (R := L)).mpr hnt
    omega
  have hbt : (⊥ : Subrepresentation σ) ≠ ⊤ := fun h => by
    have h2 : (⊥ : Submodule L V) = ⊤ := congrArg Subrepresentation.toSubmodule h
    exact bot_ne_top h2
  obtain ⟨W, hW0, hWT⟩ : ∃ W : Subrepresentation σ, W ≠ ⊥ ∧ W ≠ ⊤ := by
    by_contra hcon
    push_neg at hcon
    exact hirr (show IsSimpleOrder (Subrepresentation σ) from
      { toNontrivial := ⟨⟨⊥, ⊤, hbt⟩⟩
        eq_bot_or_eq_top := fun W => by
          by_cases hW : W = ⊥
          · exact Or.inl hW
          · exact Or.inr (hcon W hW) })
  obtain ⟨C, hc⟩ := subrepresentation_exists_isCompl_subrepresentation σ W
  have hsum := Submodule.finrank_add_eq_of_isCompl hc
  have hW0' : W.toSubmodule ≠ ⊥ := fun h => hW0 (Subrepresentation.ext h)
  have hC0' : C.toSubmodule ≠ ⊥ := fun h => hWT (Subrepresentation.ext (by
    have := hc.sup_eq_top
    rw [h, sup_bot_eq] at this
    exact this))
  have hWpos : Module.finrank L W.toSubmodule ≠ 0 := fun h => hW0' (Submodule.finrank_eq_zero.mp h)
  have hCpos : Module.finrank L C.toSubmodule ≠ 0 := fun h => hC0' (Submodule.finrank_eq_zero.mp h)
  obtain ⟨lW, hlW, hchW⟩ :=
    ih (Module.finrank L W.toSubmodule) (by omega) W.toSubmodule W.toRepresentation rfl
  obtain ⟨lC, hlC, hchC⟩ :=
    ih (Module.finrank L C.toSubmodule) (by omega) C.toSubmodule C.toRepresentation rfl
  refine ⟨lW ++ lC, fun x hx => ?_, fun g => ?_⟩
  · rcases List.mem_append.mp hx with h | h
    · exact hlW x h
    · exact hlC x h
  · rw [character_eq_add σ W C hc g, hchW g, hchC g, List.map_append, List.sum_append]
end CycSplitWork
