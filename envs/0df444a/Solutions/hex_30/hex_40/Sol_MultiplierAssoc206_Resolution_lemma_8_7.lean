-- Prove2me | solution 1 for MultiplierAssoc206.Resolution.lemma_8_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:15:38.781836+00:00
-- url     : https://prove2.me/submissions/3657fe9c-1868-469e-908e-e766158363c7

import Mathlib
import Definitions.hex_03.hex_50.Def_MultiplierAssoc206_Resolution_Graph
import Definitions.hex_86.hex_23.Def_MultiplierAssoc206_Resolution_Rho
import Theorems.hex_2d.hex_2b.Thm_MultiplierAssoc206_Resolution_lemma_2_2
import Theorems.hex_de.hex_81.Thm_MultiplierAssoc206_Resolution_lemma_8_4
import Theorems.hex_f4.hex_3b.Thm_MultiplierAssoc206_Resolution_lemma_8_6
import Theorems.hex_81.hex_b5.Thm_MultiplierAssoc206_Resolution_Infra_implicational_completeness

set_option linter.unusedSectionVars false

namespace R87


open MultiplierAssoc206.Resolution
open Classical

section Generic

variable {α : Type}

theorem deriv_append {Φ : CNF α} {τ σ : List (Clause α)} (hτ : IsDerivation Φ τ)
    (hσ : IsDerivation Φ σ) : IsDerivation Φ (τ ++ σ) := by
  intro k hk
  by_cases hkt : k < τ.length
  · rw [List.getElem_append_left hkt]
    rcases hτ k hkt with h | ⟨i, j, hi, hj, h⟩
    · exact Or.inl h
    · right; refine ⟨i, j, hi, hj, ?_⟩
      rw [List.getElem_append_left (lt_trans hi hkt), List.getElem_append_left (lt_trans hj hkt)]
      exact h
  · have hkt' : τ.length ≤ k := not_lt.mp hkt
    have hk' : k - τ.length < σ.length := by simp at hk; omega
    rw [List.getElem_append_right hkt']
    rcases hσ (k - τ.length) hk' with h | ⟨i, j, hi, hj, h⟩
    · exact Or.inl h
    · right
      refine ⟨τ.length + i, τ.length + j, by omega, by omega, ?_⟩
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      convert h using 2 <;> simp

theorem deriv_append_res {Φ : CNF α} {τ : List (Clause α)} {C₁ C₂ R : Clause α}
    (hτ : IsDerivation Φ τ) (h1 : C₁ ∈ τ) (h2 : C₂ ∈ τ) (hR : IsResolvent C₁ C₂ R) :
    IsDerivation Φ (τ ++ [R]) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h1
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h2
  intro k hk
  by_cases hkt : k < τ.length
  · rw [List.getElem_append_left hkt]
    rcases hτ k hkt with h | ⟨i, j, hi, hj, h⟩
    · exact Or.inl h
    · right; refine ⟨i, j, hi, hj, ?_⟩
      rw [List.getElem_append_left (lt_trans hi hkt), List.getElem_append_left (lt_trans hj hkt)]
      exact h
  · have hk' : k = τ.length := by simp at hk; omega
    subst hk'
    right
    refine ⟨i, j, hi, hj, ?_⟩
    rw [List.getElem_append_left hi, List.getElem_append_left hj]
    simpa using hR

theorem deriv_take {Φ : CNF α} {τ : List (Clause α)} (hτ : IsDerivation Φ τ) (N : ℕ) :
    IsDerivation Φ (τ.take N) := by
  intro k hk
  have hk' : k < τ.length := by simp at hk; omega
  rcases hτ k hk' with h | ⟨i, j, hi, hj, h⟩
  · left; simpa using h
  · right; refine ⟨i, j, hi, hj, ?_⟩
    simpa using h

theorem deriv_mono {Φ Φ' : CNF α} (hs : Φ ⊆ Φ') {τ : List (Clause α)}
    (hτ : IsDerivation Φ τ) : IsDerivation Φ' τ := by
  intro k hk
  rcases hτ k hk with h | h
  · exact Or.inl (hs h)
  · exact Or.inr h

theorem refutation_of_mem_empty {Φ : CNF α} {τ : List (Clause α)} (hτ : IsDerivation Φ τ)
    (h : (∅ : Clause α) ∈ τ) : ∃ π, IsRefutation Φ π ∧ π.length ≤ τ.length := by
  obtain ⟨i, hi, hiE⟩ := List.mem_iff_getElem.mp h
  refine ⟨τ.take (i + 1), ⟨deriv_take hτ _, ?_⟩, by simp⟩
  rw [List.getLast?_eq_getElem?]
  have : (τ.take (i + 1)).length = i + 1 := by simp; omega
  rw [this]
  simp
  rw [List.getElem?_eq_getElem hi, hiE]

/-- Simulation: refutation of `Ψ` + short derivations of subclauses of `Ψ`'s clauses from `Φ`. -/
theorem refute_of_subclause_derivs {Φ Ψ : CNF α} {π : List (Clause α)} (hπ : IsRefutation Ψ π)
    (L : ℕ) (hax : ∀ C ∈ Ψ, ∃ σ, IsDerivation Φ σ ∧ σ.length ≤ L ∧ ∃ D ∈ σ, D ⊆ C) :
    ∃ π', IsRefutation Φ π' ∧ π'.length ≤ π.length * (L + 1) := by
  have key : ∀ k ≤ π.length, ∃ τ, IsDerivation Φ τ ∧ τ.length ≤ k * (L + 1) ∧
      ∀ k' (hk' : k' < π.length), k' < k → ∃ D ∈ τ, D ⊆ π[k'] := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨[], fun k hk => absurd hk (by simp), by simp, fun k' _ h => absurd h (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨τ, hτ, hlen, hmem⟩ := ih (by omega)
      have hkπ : k < π.length := by omega
      rcases hπ.1 k hkπ with hax' | ⟨i, j, hi, hj, hres⟩
      · obtain ⟨σ, hσ, hσl, D, hD, hDs⟩ := hax _ hax'
        refine ⟨τ ++ σ, deriv_append hτ hσ, ?_, ?_⟩
        · simp; nlinarith
        · intro k' hk' hlt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · obtain ⟨D', hD', hs⟩ := hmem k' hk' h
            exact ⟨D', List.mem_append_left _ hD', hs⟩
          · subst h; exact ⟨D, List.mem_append_right _ hD, hDs⟩
      · obtain ⟨Di, hDi, hsi⟩ := hmem i (lt_trans hi hkπ) hi
        obtain ⟨Dj, hDj, hsj⟩ := hmem j (lt_trans hj hkπ) hj
        obtain ⟨x, hx1, hx2, heq⟩ := hres
        have old : ∀ τ' : List (Clause α), (∀ D ∈ τ, D ∈ τ') → ∀ D ∈ τ', D ⊆ π[k] →
            ∀ k' (hk' : k' < π.length), k' < k + 1 → ∃ D ∈ τ', D ⊆ π[k'] := by
          intro τ' hτ' D hD hDk k' hk' hlt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · obtain ⟨D', hD', hs⟩ := hmem k' hk' h
            exact ⟨D', hτ' _ hD', hs⟩
          · subst h; exact ⟨D, hD, hDk⟩
        by_cases hxi : (x, true) ∈ Di
        · by_cases hxj : (x, false) ∈ Dj
          · refine ⟨τ ++ [Di.erase (x, true) ∪ Dj.erase (x, false)],
              deriv_append_res hτ hDi hDj ⟨x, hxi, hxj, rfl⟩, ?_, ?_⟩
            · simp; nlinarith
            · refine old _ (fun D hD => List.mem_append_left _ hD) (Di.erase (x, true) ∪ Dj.erase (x, false)) (by simp) ?_
              rw [heq]
              exact Finset.union_subset_union (Finset.erase_subset_erase _ hsi)
                (Finset.erase_subset_erase _ hsj)
          · refine ⟨τ, hτ, by nlinarith, old τ (fun D hD => hD) Dj hDj ?_⟩
            rw [heq]
            intro l hl
            apply Finset.mem_union_right
            rw [Finset.mem_erase]
            exact ⟨fun h => hxj (h ▸ hl), hsj hl⟩
        · refine ⟨τ, hτ, by nlinarith, old τ (fun D hD => hD) Di hDi ?_⟩
          rw [heq]
          intro l hl
          apply Finset.mem_union_left
          rw [Finset.mem_erase]
          exact ⟨fun h => hxi (h ▸ hl), hsi hl⟩
  obtain ⟨τ, hτ, hlen, hmem⟩ := key π.length le_rfl
  have hne : π ≠ [] := by
    intro h; have := hπ.2; simp [h] at this
  have hpos : 0 < π.length := List.length_pos_iff.mpr hne
  obtain ⟨D, hD, hDs⟩ := hmem (π.length - 1) (by omega) (by omega)
  have hlast : π[π.length - 1] = ∅ := by
    have := hπ.2
    rw [List.getLast?_eq_getElem?] at this
    simpa [List.getElem?_eq_getElem (by omega : π.length - 1 < π.length)] using this
  rw [hlast, Finset.subset_empty] at hDs
  subst hDs
  obtain ⟨π', h1, h2⟩ := refutation_of_mem_empty hτ hD
  exact ⟨π', h1, le_trans h2 hlen⟩

end Generic

section Sem

variable {U V : Type} [Fintype U] [Fintype V] {E : Finset (U × V)} {γ : Type}

noncomputable def extOf (w : U ⊕ V) (β : {e // e ∈ star E w} → Bool) : Edge E → Bool :=
  fun e => if h : e ∈ star E w then β ⟨e, h⟩ else false

noncomputable def sig (G : γ → (Edge E → Bool) → Bool) : Substitution γ (ExtVar E) := fun q =>
  if IsConstFn (G q) then Sum.inl (G q (fun _ => false))
  else if h : ∃ w, FunOf (G q) (star E w) then
    Sum.inr (Sum.inr ⟨Classical.choose h, fun β => G q (extOf (Classical.choose h) β)⟩, true)
  else Sum.inl false

theorem defZ_sat {w : U ⊕ V} {f : ({e // e ∈ star E w} → Bool) → Bool} {a : ExtVar E → Bool}
    (h : CNFSat a (defZ E w f)) : a (Sum.inr ⟨w, f⟩) = f (fun e => a (Sum.inl e.1)) := by
  have hc := h (defClause E w f (fun e => a (Sum.inl e.1)))
    (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
  obtain ⟨l, hl, hsat⟩ := hc
  unfold defClause at hl
  rw [Finset.mem_insert] at hl
  rcases hl with rfl | hl
  · exact hsat
  · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hl
    unfold LitSat at hsat
    simp at hsat

theorem exactOne_sat {w : U ⊕ V} {α : Edge E → Bool} (h : CNFSat α (exactOne E w)) :
    ExactlyOneAt α w := by
  unfold ExactlyOneAt
  have h1 := h _ (Finset.mem_insert_self _ _)
  obtain ⟨l, hl, hsat⟩ := h1
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hl
  apply le_antisymm
  · rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    rw [Finset.mem_filter] at ha hb
    have h2 := h ({(a, false), (b, false)} : Clause (Edge E)) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(a, b), by simp [ha.1, hb.1, hab], rfl⟩))
    obtain ⟨l, hl, hsat⟩ := h2
    simp at hl
    rcases hl with rfl | rfl <;> simp [LitSat, ha.2, hb.2] at hsat
  · exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hsat⟩⟩

theorem rename_sat {Φ : CNF (Edge E)} {a : ExtVar E → Bool}
    (h : CNFSat a (Φ.rename (Sum.inl : Edge E → ExtVar E))) :
    CNFSat (fun e => a (Sum.inl e)) Φ := by
  intro C hC
  obtain ⟨l, hl, hsat⟩ := h _ (Finset.mem_image.mpr ⟨C, hC, rfl⟩)
  obtain ⟨l0, hl0, rfl⟩ := Finset.mem_image.mp hl
  exact ⟨l0, hl0, hsat⟩

theorem const_not_depends {F : (Edge E → Bool) → Bool} (hc : IsConstFn F) (e : Edge E) :
    ¬ DependsOnEdge F e := by
  rintro ⟨α, hα⟩; exact hα (hc _ _)

theorem mem_of_depends {F : (Edge E → Bool) → Bool} {S : Finset (Edge E)} (hF : FunOf F S)
    {e : Edge E} (hd : DependsOnEdge F e) : e ∈ S := by
  by_contra he
  obtain ⟨α, hα⟩ := hd
  apply hα
  apply hF
  intro e' he'
  have : e' ≠ e := fun h => he (h ▸ he')
  simp [Function.update, this]

theorem exists_depends {F : (Edge E → Bool) → Bool} {S : Finset (Edge E)} (hF : FunOf F S)
    (hc : ¬ IsConstFn F) : ∃ e ∈ S, DependsOnEdge F e := by
  by_contra hno
  push Not at hno
  apply hc
  have key : ∀ T : Finset (Edge E), T ⊆ S → ∀ α α' : Edge E → Bool,
      (∀ e ∉ T, α e = α' e) → F α = F α' := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ α α' h
      have : α = α' := funext fun e => h e (Finset.notMem_empty e)
      rw [this]
    | insert e T heT ih =>
      intro hTS α α' h
      have hT : T ⊆ S := fun x hx => hTS (Finset.mem_insert_of_mem hx)
      have h1 : F (Function.update α e (α' e)) = F α' := by
        apply ih hT
        intro x hx
        by_cases hxe : x = e
        · subst hxe; simp
        · simp [Function.update, hxe]
          exact h x (by simp [hxe, hx])
      rw [← h1]
      by_cases hae : α e = α' e
      · rw [← hae]; simp
      · have hnd := hno e (hTS (Finset.mem_insert_self _ _))
        unfold DependsOnEdge at hnd
        push Not at hnd
        have : α' e = !α e := by
          revert hae; cases α e <;> cases α' e <;> simp
        rw [this]; exact hnd α
  intro α α'
  -- go through β agreeing with α on S and α' off S
  let β : Edge E → Bool := fun e => if e ∈ S then α e else α' e
  have h1 : F α = F β := hF α β (fun e he => by show α e = (if e ∈ S then α e else α' e); rw [if_pos he])
  have h2 : F β = F α' := key S le_rfl β α' (fun e he => by show (if e ∈ S then α e else α' e) = α' e; rw [if_neg he])
  rw [h1, h2]

theorem sem_sub (G : γ → (Edge E → Bool) → Bool) (C : Clause γ) (Sx : Finset (U ⊕ V))
    (hcls : ∀ l ∈ C, IsConstFn (G l.1) ∨ ∃ w, FunOf (G l.1) (star E w))
    (hS : ∀ l ∈ C, ∀ w, ∀ e ∈ star E w, DependsOnEdge (G l.1) e → w ∈ Sx)
    (hnt : ¬ C.TriviallyTrue (sig G))
    (a : ExtVar E → Bool)
    (hdef : ∀ w ∈ Sx, ∀ f, CNFSat a (defZ E w f))
    (hC : ClauseSat (fun q => G q (fun e => a (Sum.inl e))) C) :
    ClauseSat a (C.substLits (sig G)) := by
  obtain ⟨l, hl, hsat⟩ := hC
  unfold LitSat at hsat
  beta_reduce at hsat
  by_cases hc : IsConstFn (G l.1)
  · exfalso; apply hnt; left
    refine ⟨l, hl, ?_⟩
    have hs : sig G l.1 = Sum.inl (G l.1 (fun _ => false)) := by unfold sig; rw [if_pos hc]
    unfold Literal.subst; rw [hs]
    simp only [Sum.inl.injEq, decide_eq_true_eq]
    rw [hc _ (fun e => a (Sum.inl e)), hsat]
  · have hex : ∃ w, FunOf (G l.1) (star E w) := (hcls l hl).resolve_left hc
    set w0 := Classical.choose hex with hw0
    have hF : FunOf (G l.1) (star E w0) := Classical.choose_spec hex
    set f : ({e // e ∈ star E w0} → Bool) → Bool := fun β => G l.1 (extOf w0 β) with hf
    have hs : sig G l.1 = Sum.inr (Sum.inr ⟨w0, f⟩, true) := by
      unfold sig; rw [if_neg hc, dif_pos hex]
    have hls : l.subst (sig G) = Sum.inr (Sum.inr ⟨w0, f⟩, l.2) := by
      unfold Literal.subst; rw [hs]; cases l.2 <;> rfl
    refine ⟨(Sum.inr ⟨w0, f⟩, l.2), ?_, ?_⟩
    · unfold Clause.substLits
      refine Finset.mem_biUnion.mpr ⟨l, hl, ?_⟩
      rw [hls]; exact Finset.mem_singleton_self _
    · obtain ⟨e, he, hd⟩ := exists_depends hF hc
      have hw : w0 ∈ Sx := hS l hl w0 e he hd
      have := defZ_sat (hdef w0 hw f)
      unfold LitSat
      show a (Sum.inr ⟨w0, f⟩) = l.2
      rw [this, ← hsat]
      apply hF
      intro e' he'
      simp [extOf, he']

end Sem



section Counting

variable {U V : Type} [Fintype U] [Fintype V] {E : Finset (U × V)} {γ : Type}

theorem substLits_card {β : Type} (σ : Substitution γ β) (C : Clause γ) :
    (C.substLits σ).card ≤ C.card := by
  unfold Clause.substLits
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ l ∈ C, _ ≤ ∑ l ∈ C, 1 := Finset.sum_le_sum (fun l _ => by split <;> simp)
    _ = C.card := by simp

theorem mem_star_cases {w : U ⊕ V} {e : Edge E} (he : e ∈ star E w) :
    w = Sum.inl e.1.1 ∨ w = Sum.inr e.1.2 := by
  unfold MultiplierAssoc206.Resolution.star at he
  rw [Finset.mem_filter] at he
  rcases w with u | v
  · left; have := he.2; simp [Incident] at this; rw [this]
  · right; have := he.2; simp [Incident] at this; rw [this]

theorem mem_star_inl (e : Edge E) : e ∈ star E (Sum.inl e.1.1) := by
  unfold MultiplierAssoc206.Resolution.star; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

theorem suppSet_card (G : γ → (Edge E → Bool) → Bool) (C : Clause γ) (Δ : ℕ)
    (hdeg : MaxDegLE E Δ)
    (hcls : ∀ l ∈ C, IsConstFn (G l.1) ∨ ∃ w, FunOf (G l.1) (star E w)) (Sx : Finset (U ⊕ V))
    (hSx : ∀ w ∈ Sx, ∃ l ∈ C, ∃ e ∈ star E w, DependsOnEdge (G l.1) e) :
    Sx.card ≤ C.card * (2 * Δ) := by
  let T : Literal γ → Finset (U ⊕ V) := fun l =>
    if h : ∃ w, FunOf (G l.1) (star E w) then
      (star E (Classical.choose h)).biUnion
        (fun e => ({Sum.inl e.1.1, Sum.inr e.1.2} : Finset (U ⊕ V)))
    else ∅
  have hsub : Sx ⊆ C.biUnion T := by
    intro w hw
    obtain ⟨l, hl, e, he, hd⟩ := hSx w hw
    refine Finset.mem_biUnion.mpr ⟨l, hl, ?_⟩
    by_cases h : ∃ w, FunOf (G l.1) (star E w)
    · have he' : e ∈ star E (Classical.choose h) := mem_of_depends (Classical.choose_spec h) hd
      simp only [T, dif_pos h]
      refine Finset.mem_biUnion.mpr ⟨e, he', ?_⟩
      rcases mem_star_cases he with rfl | rfl <;> simp
    · exfalso
      exact const_not_depends ((hcls l hl).resolve_right h) e hd
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  calc ∑ l ∈ C, (T l).card ≤ ∑ l ∈ C, (2 * Δ) := by
        apply Finset.sum_le_sum
        intro l _
        simp only [T]
        split
        · next h =>
          refine (Finset.card_biUnion_le).trans ?_
          calc ∑ e ∈ star E (Classical.choose h), _ ≤ ∑ e ∈ star E (Classical.choose h), 2 :=
                Finset.sum_le_sum (fun e _ => Finset.card_le_two)
            _ = 2 * (star E (Classical.choose h)).card := by rw [Finset.sum_const]; ring
            _ ≤ 2 * Δ := Nat.mul_le_mul_left _ (hdeg _)
        · simp
    _ = C.card * (2 * Δ) := by rw [Finset.sum_const]; rfl

noncomputable def FC (E : Finset (U × V)) (Sx : Finset (U ⊕ V)) : CNF (ExtVar E) :=
  Sx.biUnion fun w => (exactOne E w).rename Sum.inl ∪ Finset.univ.biUnion fun f => defZ E w f

theorem FC_sub_SPM (Sx : Finset (U ⊕ V)) : FC E Sx ⊆ SPM E :=
  Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _)

theorem numVars_FC (Δ : ℕ) (hdeg : MaxDegLE E Δ) (Sx : Finset (U ⊕ V)) :
    numVars (FC E Sx) ≤ Sx.card * (Δ + 2 ^ (2 ^ Δ)) := by
  let VW : U ⊕ V → Finset (ExtVar E) := fun w =>
    (star E w).image (fun e => (Sum.inl e : ExtVar E)) ∪
      Finset.univ.image (fun f => (Sum.inr ⟨w, f⟩ : ExtVar E))
  have hsub : cnfVars (FC E Sx) ⊆ Sx.biUnion VW := by
    intro x hx
    unfold cnfVars at hx
    obtain ⟨C, hC, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
    unfold FC at hC
    obtain ⟨w, hw, hC⟩ := Finset.mem_biUnion.mp hC
    refine Finset.mem_biUnion.mpr ⟨w, hw, ?_⟩
    rcases Finset.mem_union.mp hC with hC | hC
    · unfold CNF.rename at hC
      obtain ⟨C0, hC0, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨l0, hl0, rfl⟩ := Finset.mem_image.mp hl
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨l0.1, ?_, rfl⟩
      unfold exactOne at hC0
      rcases Finset.mem_insert.mp hC0 with rfl | hC0
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hl0; exact he
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hC0
        rw [Finset.mem_filter, Finset.mem_product] at hp
        simp at hl0
        rcases hl0 with rfl | rfl
        · exact hp.1.1
        · exact hp.1.2
    · obtain ⟨f, _, hC⟩ := Finset.mem_biUnion.mp hC
      unfold defZ at hC
      obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp hC
      unfold defClause at hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩
      · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hl
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩
  unfold numVars
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  calc ∑ w ∈ Sx, (VW w).card ≤ ∑ w ∈ Sx, (Δ + 2 ^ (2 ^ Δ)) := by
        apply Finset.sum_le_sum
        intro w _
        refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
        · exact Finset.card_image_le.trans (hdeg w)
        · refine Finset.card_image_le.trans ?_
          rw [Finset.card_univ]
          simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
          exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (hdeg w))
    _ = Sx.card * (Δ + 2 ^ (2 ^ Δ)) := by rw [Finset.sum_const]; rfl

end Counting

section AssocPart

theorem restrict_var_none {β : Type} {ρ : Restriction β} {Φ : CNF β} {C : Clause β}
    (hC : C ∈ Φ.restrict ρ) {l : Literal β} (hl : l ∈ C) : ρ l.1 = none := by
  unfold CNF.restrict CNF.subst at hC
  obtain ⟨C0, _, rfl⟩ := Finset.mem_image.mp hC
  unfold Clause.substLits at hl
  obtain ⟨l0, _, hl0⟩ := Finset.mem_biUnion.mp hl
  cases h : ρ l0.1 with
  | some b => simp [Literal.subst, Restriction.toSubst, h] at hl0
  | none =>
    simp [Literal.subst, Restriction.toSubst, h] at hl0
    rw [hl0]; exact h

variable (Mul : (n : ℕ) → MulEncoding n)

theorem classify (hMul : StripLocal Mul) (m : ℕ) {U V : Type} [Fintype U] [Fintype V]
    (hU : Fintype.card U = m + 1) (hV : Fintype.card V = m) (E : Finset (U × V))
    (hE : NoIsolated E) {n₀ : ℕ} (M : IndexMaps E (stripWidth m) n₀) (n : ℕ) (hn : n₀ ≤ n)
    (C : Clause (AVar Mul n)) (hC : C ∈ (Assoc Mul n).restrict (rho Mul n M)) :
    ∀ l ∈ C, IsConstFn (varFun Mul n M l.1) ∨ ∃ w, FunOf (varFun Mul n M l.1) (star E w) := by
  have h84 := (lemma_8_4 Mul hMul m hU hV E hE M n hn).1
  have helper : ∀ F : (Edge E → Bool) → Bool, (IsConstFn F ∨ IsEdgeLocal F ∨
      ∃ w, IsStarLocalAt F w) → IsConstFn F ∨ ∃ w, FunOf F (star E w) := by
    intro F h
    rcases h with h | ⟨_, e, he⟩ | ⟨w, _, _, hw⟩
    · exact Or.inl h
    · right; refine ⟨Sum.inl e.1.1, ?_⟩
      intro α α' hag; apply he; intro e' he'
      rw [Finset.mem_singleton] at he'; subst he'; exact hag _ (mem_star_inl _)
    · exact Or.inr ⟨w, hw⟩
  intro l hl
  have hnone := restrict_var_none hC hl
  obtain ⟨q, b⟩ := l
  simp only at hnone ⊢
  cases q with
  | x i => simp [rho] at hnone
  | z i => simp [rho] at hnone
  | y i =>
    have h : ∃ e, M.j e = (i : ℕ) := by
      by_contra h; simp [rho, h] at hnone
    right; refine ⟨Sum.inl (Classical.choose h).1.1, ?_⟩
    intro α α' hag
    show propY n M α i = propY n M α' i
    unfold propY; rw [dif_pos h, dif_pos h]
    exact hag _ (mem_star_inl _)
  | xy w => exact helper _ (h84 _ trivial)
  | yz w => exact helper _ (h84 _ trivial)
  | xy_z w => exact helper _ (h84 _ trivial)
  | x_yz w => exact helper _ (h84 _ trivial)
  | e i => exact helper _ (h84 _ trivial)

theorem restrict_width (n : ℕ) {U V : Type} [Fintype U] [Fintype V] {E : Finset (U × V)}
    {g n₀ : ℕ} (M : IndexMaps E g n₀) (w₀ : ℕ) (hw₀ : ∀ n, cnfWidth (Mul n).cnf ≤ w₀)
    (hK : M.K < 4 * n) (C : Clause (AVar Mul n))
    (hC : C ∈ (Assoc Mul n).restrict (rho Mul n M)) : C.card ≤ max w₀ 3 := by
  unfold CNF.restrict CNF.subst at hC
  obtain ⟨C0, hC0, rfl⟩ := Finset.mem_image.mp hC
  rw [Finset.mem_filter] at hC0
  obtain ⟨h, hnt⟩ := hC0
  refine (substLits_card _ _).trans ?_
  unfold Assoc at h
  simp only [Finset.mem_union, Finset.mem_singleton] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · unfold innerXY CNF.rename at h
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h
    exact Finset.card_image_le.trans ((Finset.le_sup (f := Finset.card) hD).trans
      ((hw₀ n).trans (le_max_left _ _)))
  · unfold innerYZ CNF.rename at h
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h
    exact Finset.card_image_le.trans ((Finset.le_sup (f := Finset.card) hD).trans
      ((hw₀ n).trans (le_max_left _ _)))
  · unfold outerXYZ CNF.subst at h
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h
    exact (substLits_card _ _).trans ((Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mp hD).1).trans ((hw₀ (2 * n)).trans (le_max_left _ _)))
  · unfold outerXYZ' CNF.subst at h
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h
    exact (substLits_card _ _).trans ((Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mp hD).1).trans ((hw₀ (2 * n)).trans (le_max_left _ _)))
  · obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp h
    unfold miterClauses at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact le_max_of_le_right Finset.card_le_three
  · exfalso; apply hnt; left
    subst h
    refine ⟨(AssocVar.e ⟨M.K, hK⟩, true), ?_, ?_⟩
    · unfold longMiterClause; exact Finset.mem_image.mpr ⟨⟨M.K, hK⟩, Finset.mem_univ _, rfl⟩
    · simp [Literal.subst, Restriction.toSubst, rho]

end AssocPart

end R87

open MultiplierAssoc206.Resolution in
theorem solution (Mul : (n : ℕ) → MulEncoding n) (hMul : StripLocal Mul) (Δ : ℕ) :
    ∃ Cst : ℕ, ∀ (m : ℕ) (U V : Type) [Fintype U] [Fintype V],
      Fintype.card U = m + 1 → Fintype.card V = m →
      ∀ E : Finset (U × V), MaxDegLE E Δ → NoIsolated E →
      ∀ (n₀ : ℕ) (_M : IndexMaps E (stripWidth m) n₀) (n : ℕ), n₀ ≤ n →
      ∀ π : List (Clause (AVar Mul n)), IsRefutation (Assoc Mul n) π →
        ∃ π' : List (Clause (ExtVar E)), IsRefutation (SPM E) π' ∧
          π'.length ≤ Cst * π.length := by
  classical
  obtain ⟨w₀, hw₀⟩ := hMul.2.1
  refine ⟨4 ^ (max w₀ 3 * (2 * Δ) * (Δ + 2 ^ (2 ^ Δ))) + 1, ?_⟩
  intro m U V _ _ hU hV E hdeg hE n₀ M n hn π hπ
  set k := max w₀ 3 * (2 * Δ) * (Δ + 2 ^ (2 ^ Δ)) with hk
  have hK : M.K < 4 * n := by
    obtain ⟨u⟩ : Nonempty U := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨e, _⟩ := hE (Sum.inl u)
    have h1 := M.K_spec e
    have h2 := M.lt_n₀ e.1.1 e e.1.2
    omega
  obtain ⟨π1, hπ1, hl1⟩ := lemma_2_2 (rho Mul n M).toSubst (Assoc Mul n) π hπ
  obtain ⟨π2, hπ2, hl2⟩ :=
    lemma_2_2 (R87.sig (varFun Mul n M)) ((Assoc Mul n).restrict (rho Mul n M)) π1 hπ1
  have hax : ∀ D ∈ ((Assoc Mul n).restrict (rho Mul n M)).subst (R87.sig (varFun Mul n M)),
      ∃ τ, IsDerivation (SPM E) τ ∧ τ.length ≤ 4 ^ k ∧ ∃ D' ∈ τ, D' ⊆ D := by
    intro D hD
    obtain ⟨C, hCf, rfl⟩ := Finset.mem_image.mp hD
    rw [Finset.mem_filter] at hCf
    obtain ⟨hC, hnt⟩ := hCf
    have hcls := R87.classify Mul hMul m hU hV E hE M n hn C hC
    have hSx : ∀ w ∈ supp Mul n M C, ∃ l ∈ C, ∃ e ∈ star E w,
        DependsOnEdge (varFun Mul n M l.1) e := fun w hw => (Finset.mem_filter.mp hw).2
    have hScard := R87.suppSet_card (varFun Mul n M) C Δ hdeg hcls _ hSx
    have hCw := R87.restrict_width Mul n M w₀ hw₀ hK C hC
    have hnv : numVars (R87.FC E (supp Mul n M C)) ≤ k := by
      refine (R87.numVars_FC Δ hdeg _).trans ?_
      rw [hk]
      exact Nat.mul_le_mul_right _ (hScard.trans (Nat.mul_le_mul_right _ hCw))
    have hmemFC : ∀ w ∈ supp Mul n M C, ∀ D,
        (D ∈ (exactOne E w).rename Sum.inl ∨ ∃ f, D ∈ defZ E w f) → D ∈ R87.FC E (supp Mul n M C) := by
      intro w hw D hD
      unfold R87.FC
      refine Finset.mem_biUnion.mpr ⟨w, hw, ?_⟩
      rcases hD with hD | ⟨f, hD⟩
      · exact Finset.mem_union_left _ hD
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, hD⟩)
    obtain ⟨τ, hτ, ⟨C', hC'sub, hlast⟩, hlen⟩ :=
      Infra.implicational_completeness (R87.FC E (supp Mul n M C))
        (C.substLits (R87.sig (varFun Mul n M))) (fun h => hnt (Or.inr h)) (by
          intro a ha
          apply R87.sem_sub (varFun Mul n M) C (supp Mul n M C) hcls
            (fun l hl w e he hd => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl, e, he, hd⟩)
            hnt a
          · intro w hw f D hD
            exact ha D (hmemFC w hw D (Or.inr ⟨f, hD⟩))
          · exact lemma_8_6 Mul hMul m hU hV E hE M n hn C hC (fun e => a (Sum.inl e))
              (fun w hw => R87.exactOne_sat (R87.rename_sat
                (fun D hD => ha D (hmemFC w hw D (Or.inl hD))))))
    exact ⟨τ, R87.deriv_mono (R87.FC_sub_SPM _) hτ,
      hlen.trans (Nat.pow_le_pow_right (by norm_num) hnv), C', List.mem_of_getLast? hlast,
      hC'sub⟩
  obtain ⟨π', h1, h2⟩ := R87.refute_of_subclause_derivs hπ2 (4 ^ k) hax
  refine ⟨π', h1, ?_⟩
  calc π'.length ≤ π2.length * (4 ^ k + 1) := h2
    _ ≤ π.length * (4 ^ k + 1) := Nat.mul_le_mul_right _ (hl2.trans hl1)
    _ = (4 ^ k + 1) * π.length := Nat.mul_comm _ _
