-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_heterogeneous_tolls_system_optimum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:17:55.414631+00:00
-- url     : https://prove2.me/submissions/c2fa8740-459f-4917-b75a-e1271b7824ac

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_2c.hex_a2.Thm_CarbonPricingTraffic_section_1_2_heterogeneous_tolls_characterization

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (α : N.I → ℝ)
    (hα : ∀ i, 0 < α i) (t : E → ℝ → ℝ)
    (ht : ∀ e, StrictMonoOn (fun z => z * t e z) (Set.Ici 0))
    (xs : N.Flow) (hxs : xs ∈ N.feasible)
    (hSO : ∀ x ∈ N.feasible,
      ∑ e, (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), xs ip) *
          t e (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), xs ip) ≤
        ∑ e, (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip) *
          t e (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip)) :
    ∃ u ∈ N.feasible,
      (∀ e, ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), u ip =
        ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), xs ip) ∧
      ∃ θ : E → ℝ, (∀ e, 0 ≤ θ e) ∧
        N.IsWardrop (fun x ip =>
          ∑ e ∈ Finset.univ.filter (uses ip),
              t e (∑ jq ∈ Finset.univ.filter (fun jq => uses jq e), x jq) +
            α ip.1 * ∑ e ∈ Finset.univ.filter (uses ip), θ e) u := by
  classical
  set L : E → N.Flow → ℝ := fun e x => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    with hL
  set τ : N.Flow → N.Flow := fun x ip =>
    ∑ e ∈ Finset.univ.filter (uses ip), t e (L e x) with hτ
  have hLnn : ∀ x ∈ N.feasible, ∀ e, 0 ≤ L e x := fun x hx e =>
    Finset.sum_nonneg fun ip _ => hx.1 ip
  -- Step 1: a feasible flow with loads ≤ the optimum has exactly the optimal loads
  have hK : ∀ x ∈ N.feasible, (∀ e, L e x ≤ L e xs) → ∀ e, L e x = L e xs := by
    intro x hx hle
    have hterm : ∀ e ∈ (Finset.univ : Finset E), L e x * t e (L e x) ≤ L e xs * t e (L e xs) :=
      fun e _ => (ht e).monotoneOn (hLnn x hx e) (hLnn xs hxs e) (hle e)
    have hsum := hSO x hx
    have heq : ∑ e, L e x * t e (L e x) = ∑ e, L e xs * t e (L e xs) :=
      le_antisymm (Finset.sum_le_sum hterm) hsum
    have := (Finset.sum_eq_sum_iff_of_le hterm).1 heq
    intro e
    exact (ht e).injOn (hLnn x hx e) (hLnn xs hxs e) (this e (Finset.mem_univ _))
  -- Step 2: minimize a linear function over the compact set K
  set K : Set N.Flow := {x | x ∈ N.feasible ∧ ∀ e, L e x ≤ L e xs} with hKdef
  have hLcont : ∀ e, Continuous (L e) := fun e =>
    continuous_finsetSum _ fun ip _ => continuous_apply ip
  have hKclosed : IsClosed K := by
    have h1 : IsClosed {x : N.Flow | ∀ ip, 0 ≤ x ip} := by
      rw [Set.setOf_forall]; exact isClosed_iInter fun ip => isClosed_le continuous_const (continuous_apply ip)
    have h2 : IsClosed {x : N.Flow | ∀ i, ∑ p : N.P i, x ⟨i, p⟩ = N.d i} := by
      rw [Set.setOf_forall]; exact isClosed_iInter fun i => isClosed_eq
        (continuous_finsetSum _ fun p _ => continuous_apply _) continuous_const
    have h3 : IsClosed {x : N.Flow | ∀ e, L e x ≤ L e xs} := by
      rw [Set.setOf_forall]; exact isClosed_iInter fun e => isClosed_le (hLcont e) continuous_const
    have : K = ({x : N.Flow | ∀ ip, 0 ≤ x ip} ∩ {x | ∀ i, ∑ p : N.P i, x ⟨i, p⟩ = N.d i}) ∩
        {x | ∀ e, L e x ≤ L e xs} := by
      ext x; simp [hKdef, Inst.feasible, and_assoc]
    rw [this]; exact (h1.inter h2).inter h3
  have hKsub : K ⊆ Set.Icc (0 : N.Flow) (fun ip => N.d ip.1) := by
    rintro x ⟨⟨h0, hd⟩, _⟩
    refine ⟨fun ip => h0 ip, fun ip => ?_⟩
    obtain ⟨i, p⟩ := ip
    show x ⟨i, p⟩ ≤ N.d i
    rw [← hd i]
    exact Finset.single_le_sum (f := fun q : N.P i => x ⟨i, q⟩) (fun q _ => h0 ⟨i, q⟩)
      (Finset.mem_univ p)
  have hKc : IsCompact K := (isCompact_Icc).of_isClosed_subset hKclosed hKsub
  have hxsK : xs ∈ K := ⟨hxs, fun e => le_rfl⟩
  set f : N.Flow → ℝ := fun x => ∑ ip, τ xs ip / α ip.1 * x ip with hf
  have hfc : Continuous f :=
    continuous_finsetSum _ fun ip _ => continuous_const.mul (continuous_apply ip)
  obtain ⟨u, huK, humin⟩ := hKc.exists_isMinOn ⟨xs, hxsK⟩ hfc.continuousOn
  have huL : ∀ e, L e u = L e xs := hK u huK.1 huK.2
  have hτu : τ u = τ xs := by
    funext ip
    simp only [hτ, huL]
  refine ⟨u, huK.1, huL, ?_⟩
  -- Step 3: the characterization
  have C := section_1_2_heterogeneous_tolls_characterization N uses α hα τ u huK.1
  obtain ⟨θ, hθ, hW⟩ := C.2 fun x hx hle => by
    have hxK : x ∈ K := ⟨hx, fun e => by have := hle e; rw [← huL e]; exact this⟩
    have := humin hxK
    simp only [Set.mem_setOf_eq, hf] at this
    rw [hτu]; exact this
  exact ⟨θ, hθ, hW⟩
