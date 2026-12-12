-- Prove2me | solution 1 for RandAKR.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T09:12:53.382243+00:00
-- url     : https://prove2.me/submissions/ea38ca79-77cf-4965-b733-861ace83eb86

import Definitions.hex_3a.hex_05.Def_RandAKR_BlockChain
import Theorems.hex_b1.hex_be.Thm_RandAKR_section_6_chain
import Theorems.hex_9e.hex_9f.Thm_RandAKR_lemma_14
import Theorems.hex_d3.hex_40.Thm_RandAKR_lemma_15
import Mathlib
import Definitions.hex_ea.hex_55.Def_RandAKR_Bipartite
import Definitions.hex_67.hex_22.Def_RandAKR_Query
import Definitions.hex_69.hex_c8.Def_RandAKR_Restriction
import Theorems.hex_20.hex_c8.Thm_RandAKR_equation_1

namespace RandAKR.Aux
open RandAKR

/-! ### Boolean-algebra layer: signs, restrictions, symmetries -/
section BA
variable {B : Type} [BooleanAlgebra B]

theorem bool_ne_true {b : Bool} : b ≠ true ↔ b = false := by cases b <;> simp

theorem dual_mono {h : B → Bool} (hm : Monotone h) : Monotone (dual h) := by
  intro X Y hXY
  have := hm (compl_le_compl hXY)
  unfold dual
  revert this
  cases h Xᶜ <;> cases h Yᶜ <;> simp

theorem signed_mono {h : B → Bool} (hm : Monotone h) (s : Bool) : Monotone (signed h s) := by
  cases s
  · exact dual_mono hm
  · exact hm

theorem signed_not (h : B → Bool) (s : Bool) (X : B) : signed h (!s) X = !signed h s Xᶜ := by
  cases s <;> simp [signed, dual]

theorem disj_bg (ρ : Restriction B) (s : Bool) : Disjoint ρ.free (ρ.background s) := by
  cases s
  · exact disjoint_compl_right.mono_left le_sup_left
  · exact ρ.disjoint

theorem bg_not (ρ : Restriction B) (s : Bool) : ρ.background (!s) = (ρ.free ⊔ ρ.background s)ᶜ := by
  cases s
  · have : ρ.free ⊔ (ρ.free ⊔ ρ.fixed)ᶜ = ρ.fixedᶜ := by
      rw [compl_sup, sup_inf_left, sup_compl_eq_top, top_inf_eq]
      exact sup_eq_right.mpr ρ.disjoint.le_compl_right
    simp only [Bool.not_false, Restriction.background]
    rw [this, compl_compl]
  · rfl

/-- The key duality: in a restriction, exactly one of `X` on `s`, `free \ X` on `!s` is accepted. -/
theorem accepts_not {h : B → Bool} {ρ : Restriction B} {s : Bool} {X : B} (hX : X ≤ ρ.free) :
    ρ.Accepts h (!s) (ρ.free \ X) ↔ ¬ ρ.Accepts h s X := by
  have key : (ρ.background (!s) ⊔ ρ.free \ X)ᶜ = ρ.background s ⊔ X := by
    rw [bg_not, compl_sup, compl_compl, sdiff_eq, compl_inf, compl_compl]
    have h1 : ρ.background s ≤ ρ.freeᶜ := (disj_bg ρ s).symm.le_compl_right
    rw [inf_sup_left, inf_sup_right, inf_compl_eq_bot, bot_sup_eq, inf_eq_left.mpr h1, inf_comm,
      inf_sup_left, inf_eq_left.mpr hX]
    exact le_antisymm (sup_le le_sup_left (sup_le le_sup_right (inf_le_right.trans le_sup_left)))
      (sup_le le_sup_left (le_sup_left.trans le_sup_right))
  unfold Restriction.Accepts
  rw [signed_not, key]
  simp [hX]

theorem accepts_mono {h : B → Bool} (hm : Monotone h) {ρ : Restriction B} {s : Bool} {X Y : B}
    (hX : ρ.Accepts h s X) (hXY : X ≤ Y) (hY : Y ≤ ρ.free) : ρ.Accepts h s Y :=
  ⟨hY, le_antisymm (Bool.le_true _)
    (hX.2 ▸ signed_mono hm s (sup_le_sup_left hXY _))⟩

/-- Nonpacking inside a restriction. -/
theorem nonpacking {h : B → Bool} (hm : Monotone h) {ρ : Restriction B} {s : Bool} {X Y : B}
    (hX : ρ.Accepts h s X) (hY : ρ.Accepts h (!s) Y) : ¬ Disjoint X Y := by
  intro hd
  refine (accepts_not hX.1).1 (accepts_mono hm hY ?_ sdiff_le) hX
  exact le_sdiff.mpr ⟨hY.1, hd.symm⟩

theorem nonconstant_iff {h : B → Bool} (hm : Monotone h) {ρ : Restriction B} (s : Bool) :
    ρ.Nonconstant h ↔ ρ.Accepts h s ρ.free ∧ ¬ ρ.Accepts h s ⊥ := by
  have key : ρ.Nonconstant h ↔ ρ.Accepts h true ρ.free ∧ ¬ ρ.Accepts h true ⊥ := by
    constructor
    · rintro ⟨⟨X, hX, h1⟩, ⟨Y, hY, h2⟩⟩
      refine ⟨accepts_mono hm (X := X) ⟨hX, h1⟩ hX le_rfl, fun h3 => ?_⟩
      have := (accepts_mono hm h3 bot_le hY).2
      simp only [signed, Restriction.background] at this
      rw [this] at h2; exact absurd h2 (by decide)
    · rintro ⟨h1, h2⟩
      refine ⟨⟨_, le_rfl, h1.2⟩, ⊥, bot_le, ?_⟩
      by_contra h3
      exact h2 ⟨bot_le, by simpa [signed, Restriction.background] using h3⟩
  rw [key]
  cases s
  · have a := accepts_not (h := h) (ρ := ρ) (s := true) (X := ⊥) bot_le
    have b := accepts_not (h := h) (ρ := ρ) (s := true) (X := ρ.free) le_rfl
    rw [sdiff_bot] at a
    rw [sdiff_self] at b
    simp only [Bool.not_true] at a b
    rw [a, b, not_not, and_comm]
  · rfl

/-! #### Narrowing -/

theorem narrow_bg_fill (ρ : Restriction B) (Λ : B) (s : Bool) :
    (ρ.narrow Λ s).background s = ρ.background s ⊔ ρ.free \ Λ := by
  cases s
  · simp only [Restriction.background, Restriction.narrow, Bool.false_eq_true, if_false]
    have h1 := ρ.disjoint.le_compl_right
    apply compl_injective
    rw [compl_compl, compl_sup, compl_compl, sdiff_eq, compl_inf, compl_compl, inf_sup_left,
      inf_sup_right, inf_compl_eq_bot, bot_sup_eq, inf_comm (a := ρ.fixed),
      inf_eq_right.mpr ρ.disjoint.symm.le_compl_right]
    rw [inf_sup_right]
    refine le_antisymm (sup_le (le_sup_of_le_right le_sup_left) le_sup_left)
      (sup_le le_sup_right (sup_le le_sup_left (inf_le_left.trans le_sup_right)))
  · simp [Restriction.background, Restriction.narrow]

theorem narrow_bg_empty (ρ : Restriction B) (Λ : B) (s : Bool) :
    (ρ.narrow Λ (!s)).background s = ρ.background s := by
  cases s
  · simp only [Restriction.background, Restriction.narrow, Bool.not_false, if_true]
    congr 1
    rw [sup_left_comm, sup_inf_sdiff, sup_comm]
  · simp [Restriction.background, Restriction.narrow]

theorem narrow_free (ρ : Restriction B) (Λ : B) (b : Bool) : (ρ.narrow Λ b).free = ρ.free ⊓ Λ := rfl

/-- Outside `Λ` filled on the sign `s`. -/
theorem narrow_accepts_fill {h : B → Bool} {ρ : Restriction B} {Λ X : B} {s : Bool}
    (hX : X ≤ ρ.free ⊓ Λ) :
    (ρ.narrow Λ s).Accepts h s X ↔ ρ.Accepts h s (X ⊔ ρ.free \ Λ) := by
  unfold Restriction.Accepts
  rw [narrow_bg_fill, sup_assoc, sup_comm (a := ρ.free \ Λ)]
  simp [narrow_free, hX, hX.trans inf_le_left]

/-- Outside `Λ` empty on the sign `s`. -/
theorem narrow_accepts_empty {h : B → Bool} {ρ : Restriction B} {Λ X : B} {s : Bool}
    (hX : X ≤ ρ.free ⊓ Λ) :
    (ρ.narrow Λ (!s)).Accepts h s X ↔ ρ.Accepts h s X := by
  unfold Restriction.Accepts
  rw [narrow_bg_empty]
  simp only [narrow_free, hX, hX.trans inf_le_left]

/-! #### Releasing fixed coordinates -/

/-- Make all coordinates of `Λ` free, keeping the other fixed values. -/
def release (ρ : Restriction B) (Λ : B) : Restriction B where
  free := Λ
  fixed := ρ.fixed \ Λ
  disjoint := disjoint_sdiff_self_right

theorem release_bg {ρ : Restriction B} {Λ : B} (hΛ : ρ.free ≤ Λ) (s : Bool) :
    (release ρ Λ).background s = ρ.background s \ Λ := by
  cases s
  · simp only [Restriction.background, release]
    rw [sup_sdiff_self_right, sdiff_eq, ← compl_sup]
    congr 1
    rw [sup_comm (a := ρ.free), sup_assoc, sup_eq_right.mpr hΛ, sup_comm]
  · rfl

/-! #### Symmetries -/

/-- The order automorphism `θ` of the inputs preserves the restriction `ρ` of `h`. -/
def Pres (h : B → Bool) (ρ : Restriction B) (θ : B ≃o B) : Prop :=
  θ ρ.free = ρ.free ∧ ∀ X ≤ ρ.free, h (ρ.fixed ⊔ θ X) = h (ρ.fixed ⊔ X)

theorem Pres.le {h : B → Bool} {ρ : Restriction B} {θ : B ≃o B} (hθ : Pres h ρ θ) {X : B}
    (hX : X ≤ ρ.free) : θ X ≤ ρ.free := hθ.1 ▸ θ.monotone hX

theorem Pres.accepts {h : B → Bool} {ρ : Restriction B} {θ : B ≃o B} (hθ : Pres h ρ θ) {s : Bool}
    {X : B} (hX : ρ.Accepts h s X) : ρ.Accepts h s (θ X) := by
  cases s
  · have e : ∀ Y ≤ ρ.free, ρ.Accepts h false Y ↔ ¬ ρ.Accepts h true (ρ.free \ Y) := by
      intro Y hY
      have := accepts_not (h := h) (ρ := ρ) (s := true) (X := ρ.free \ Y) sdiff_le
      rwa [sdiff_sdiff_eq_self hY] at this
    rw [e _ (hθ.le hX.1)]
    have h1 := (e _ hX.1).1 hX
    intro h2
    apply h1
    have h3 : ρ.free \ θ X = θ (ρ.free \ X) := by
      conv_lhs => rw [← hθ.1]
      simp [map_sdiff]
    rw [h3] at h2
    refine ⟨sdiff_le, ?_⟩
    have := h2.2
    simp only [signed, Restriction.background] at this ⊢
    rwa [hθ.2 _ sdiff_le] at this
  · refine ⟨hθ.le hX.1, ?_⟩
    have := hX.2
    simp only [signed, Restriction.background] at this ⊢
    rwa [hθ.2 _ hX.1]

/-- A symmetry of `ρ` that fixes `Λ` is a symmetry of `ρ.narrow Λ b`. -/
theorem Pres.narrow {h : B → Bool} {ρ : Restriction B} {θ : B ≃o B} (hθ : Pres h ρ θ) {Λ : B}
    (hΛ : θ Λ = Λ) (b : Bool) : Pres h (ρ.narrow Λ b) θ := by
  refine ⟨by rw [narrow_free, map_inf, hθ.1, hΛ], fun X hX => ?_⟩
  have hX' : X ≤ ρ.free := hX.trans inf_le_left
  cases b
  · simpa [Restriction.narrow] using hθ.2 X hX'
  · simp only [Restriction.narrow, if_true]
    have h1 : θ (ρ.free \ Λ) = ρ.free \ Λ := by rw [map_sdiff, hθ.1, hΛ]
    have := hθ.2 (ρ.free \ Λ ⊔ X) (sup_le sdiff_le hX')
    rw [map_sup, h1] at this
    simpa [sup_assoc] using this

/-- If `h` itself is invariant under `θ` and `θ` fixes the background, `θ` preserves `ρ`. -/
theorem Pres.of_fixed {h : B → Bool} {ρ : Restriction B} {θ : B ≃o B} (hh : ∀ X, h (θ X) = h X)
    (h1 : θ ρ.free = ρ.free) (h2 : θ ρ.fixed = ρ.fixed) : Pres h ρ θ :=
  ⟨h1, fun X _ => by conv_lhs => rw [← h2, ← map_sup, hh]⟩

/-! #### Minimal and maximal witnesses -/

theorem exists_minterm [Finite B] {h : B → Bool} {ρ : Restriction B} {s : Bool} {X : B}
    (hX : ρ.Accepts h s X) : ∃ P ≤ X, ρ.IsMinterm h s P := by
  obtain ⟨P, hP, hm⟩ := (Set.toFinite {Y | ρ.Accepts h s Y}).exists_le_minimal hX
  exact ⟨P, hP, hm⟩

theorem exists_max_neg [Finite B] {h : B → Bool} {ρ : Restriction B} {s : Bool} {X : B}
    (hX : X ≤ ρ.free) (hn : ¬ ρ.Accepts h s X) :
    ∃ N, X ≤ N ∧ N ≤ ρ.free ∧ ¬ ρ.Accepts h s N ∧ ρ.IsMinterm h (!s) (ρ.free \ N) := by
  obtain ⟨P, hP, hm⟩ := exists_minterm ((accepts_not hX).2 hn)
  have hPf : P ≤ ρ.free := hm.prop.1
  refine ⟨ρ.free \ P, ?_, sdiff_le, ?_, ?_⟩
  · exact le_sdiff.mpr ⟨hX, (disjoint_sdiff_self_left.mono_left hP).symm⟩
  · rw [← accepts_not (s := s) (X := ρ.free \ P) sdiff_le, sdiff_sdiff_eq_self hPf]
    exact hm.prop
  · rwa [sdiff_sdiff_eq_self hPf]

end BA
end RandAKR.Aux

namespace RandAKR.Aux
open RandAKR
section BA2
variable {B : Type} [BooleanAlgebra B]

theorem Pres.symm {h : B → Bool} {ρ : Restriction B} {θ : B ≃o B} (hθ : Pres h ρ θ) :
    Pres h ρ θ.symm := by
  have h1 : θ.symm ρ.free = ρ.free := by rw [OrderIso.symm_apply_eq, hθ.1]
  refine ⟨h1, fun X hX => ?_⟩
  have hX' : θ.symm X ≤ ρ.free := h1 ▸ θ.symm.monotone hX
  have := hθ.2 _ hX'
  rw [OrderIso.apply_symm_apply] at this
  exact this.symm

theorem Pres.trans {h : B → Bool} {ρ : Restriction B} {θ₁ θ₂ : B ≃o B} (h₁ : Pres h ρ θ₁)
    (h₂ : Pres h ρ θ₂) : Pres h ρ (θ₁.trans θ₂) := by
  refine ⟨by rw [OrderIso.trans_apply, h₁.1, h₂.1], fun X hX => ?_⟩
  rw [OrderIso.trans_apply, h₂.2 _ (h₁.le hX), h₁.2 _ hX]

theorem Pres.accepts_iff {h : B → Bool} {ρ : Restriction B} {θ : B ≃o B} (hθ : Pres h ρ θ)
    {s : Bool} {X : B} : ρ.Accepts h s (θ X) ↔ ρ.Accepts h s X :=
  ⟨fun h => by simpa using hθ.symm.accepts h, fun h => hθ.accepts h⟩

theorem Pres.minterm {h : B → Bool} {ρ : Restriction B} {θ : B ≃o B} (hθ : Pres h ρ θ) {s : Bool}
    {P : B} (hP : ρ.IsMinterm h s P) : ρ.IsMinterm h s (θ P) := by
  refine ⟨hθ.accepts hP.1, fun Y hY hle => ?_⟩
  have h1 : θ.symm Y ≤ P := by rw [← θ.symm_apply_apply P]; exact θ.symm.monotone hle
  have := hP.2 (hθ.symm.accepts hY) h1
  rw [← θ.apply_symm_apply Y]; exact θ.monotone this

/-- Coordinates for a restriction: transfer between sets of free coordinates and `B`. -/
theorem coord {Ω : Type} {h : B → Bool} {ρ : Restriction B} (em : Set Ω → B)
    (hle : ∀ X, em X ≤ ρ.free) (hiff : ∀ X Y, em X ≤ em Y ↔ X ≤ Y)
    (hsurj : ∀ Y ≤ ρ.free, ∃ X, em X = Y) (hc : ∀ X, em Xᶜ = ρ.free \ em X)
    (F : Set Ω → Bool) (hF : ∀ X, F X = h (ρ.fixed ⊔ em X)) (s : Bool) :
    (∀ X, signed F s X = true ↔ ρ.Accepts h s (em X)) ∧
      ∀ P, ρ.IsMinterm h s (em P) ↔ Minimal (fun X => signed F s X = true) P := by
  have h1 : ∀ X, signed F s X = true ↔ ρ.Accepts h s (em X) := by
    have ht : ∀ X, F X = true ↔ ρ.Accepts h true (em X) := fun X => by
      simp [Restriction.Accepts, hF, hle, signed, Restriction.background]
    intro X
    cases s
    · have h2 := accepts_not (h := h) (s := true) (hle Xᶜ)
      rw [← hc, compl_compl] at h2
      simp only [Bool.not_true] at h2
      rw [h2, ← ht, signed, dual]; simp
    · exact ht X
  refine ⟨h1, fun P => ⟨fun hP => ⟨(h1 _).2 hP.1, fun Y hY hYP => ?_⟩,
    fun hP => ⟨(h1 _).1 hP.1, fun Y hY hYP => ?_⟩⟩⟩
  · exact (hiff _ _).1 (hP.2 ((h1 _).1 hY) ((hiff _ _).2 hYP))
  · obtain ⟨Y, rfl⟩ := hsurj Y hY.1
    exact (hiff _ _).2 (hP.2 ((h1 _).2 hY) ((hiff _ _).1 hYP))

end BA2

section Perm
variable {V : Type} [DecidableEq V]

/-- Extend a partial injection inside a finite set `S` to a permutation moving only `S`. -/
theorem exists_perm {S A : Finset V} (hA : A ⊆ S) (g : V → V) (hg : ∀ a ∈ A, g a ∈ S)
    (hinj : Set.InjOn g A) : ∃ σ : Equiv.Perm V, (∀ v, v ∉ S → σ v = v) ∧ ∀ a ∈ A, σ a = g a := by
  classical
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq (α := S) (t := S)
    (by simp) (s := A.subtype (· ∈ S)) (f := fun x => g x)
    (by intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact hg _ (by simpa using hx))
    (by intro x hx y hy hxy
        exact Subtype.ext (hinj (by simpa using hx) (by simpa using hy) hxy))
  refine ⟨Equiv.Perm.ofSubtype e, fun v hv => Equiv.Perm.ofSubtype_apply_of_not_mem _ hv, ?_⟩
  intro a ha
  rw [Equiv.Perm.ofSubtype_apply_of_mem _ (hA ha)]
  exact he ⟨a, hA ha⟩ (by simpa using ha)

/-- Move a set `A ⊆ S` into a set `T ⊆ S` that is at least as large. -/
theorem exists_perm_into {S A T : Finset V} (hA : A ⊆ S) (hT : T ⊆ S) (h : A.card ≤ T.card) :
    ∃ σ : Equiv.Perm V, (∀ v, v ∉ S → σ v = v) ∧ ∀ a ∈ A, σ a ∈ T := by
  classical
  obtain ⟨T', hT', hc⟩ := Finset.exists_subset_card_eq h
  let e := Finset.equivOfCardEq hc.symm
  obtain ⟨σ, h1, h2⟩ := exists_perm hA (fun v => if hv : v ∈ A then (e ⟨v, hv⟩ : V) else v)
    (fun a ha => by simp only [ha, dif_pos]; exact hT (hT' (e ⟨a, ha⟩).2))
    (fun a ha b hb hab => by
      have ha' : a ∈ A := ha
      have hb' : b ∈ A := hb
      simp only [ha', hb', dif_pos] at hab
      simpa using e.injective (Subtype.ext hab))
  exact ⟨σ, h1, fun a ha => by rw [h2 a ha]; simp only [ha, dif_pos]; exact hT' (e ⟨a, ha⟩).2⟩

end Perm
end RandAKR.Aux

namespace RandAKR.Aux
open RandAKR QAlgorithms
open scoped ENNReal

section Trees
variable {Ω Ω' : Type}

/-- Simulate a tree: coordinate `e` is either a constant or read off one coordinate of the new
input, possibly negated; the output is post-composed with `o`. -/
def simTree (q : Ω → Bool ⊕ (Ω' × Bool)) (o : Bool → Bool) :
    DecisionTree Ω Bool Bool → DecisionTree Ω' Bool Bool
  | .leaf a => .leaf (o a)
  | .node i next => match q i with
    | .inl c => simTree q o (next c)
    | .inr (j, b) => .node j fun x => simTree q o (next (xor b x))

theorem simTree_eval (q : Ω → Bool ⊕ (Ω' × Bool)) (o : Bool → Bool) (x : Ω → Bool) (y : Ω' → Bool)
    (hxy : ∀ e, x e = Sum.elim id (fun jb => xor jb.2 (y jb.1)) (q e))
    (t : DecisionTree Ω Bool Bool) : (simTree q o t).eval y = o (t.eval x) := by
  induction t with
  | leaf a => rfl
  | node i next ih =>
    have h := hxy i
    unfold simTree
    cases hq : q i with
    | inl c => rw [hq] at h; simp only [Sum.elim_inl, id] at h; simp [DecisionTree.eval, ih, h]
    | inr jb => rw [hq] at h; simp only [Sum.elim_inr] at h; simp [DecisionTree.eval, ih, h]

theorem simTree_queries (q : Ω → Bool ⊕ (Ω' × Bool)) (o : Bool → Bool) (x : Ω → Bool)
    (y : Ω' → Bool) (hxy : ∀ e, x e = Sum.elim id (fun jb => xor jb.2 (y jb.1)) (q e))
    (t : DecisionTree Ω Bool Bool) : (simTree q o t).queries y ≤ t.queries x := by
  induction t with
  | leaf a => simp [simTree, DecisionTree.queries]
  | node i next ih =>
    have h := hxy i
    unfold simTree
    cases hq : q i with
    | inl c =>
      rw [hq] at h; simp only [Sum.elim_inl, id] at h
      simp only [DecisionTree.queries, h]; exact (ih c).trans (Nat.le_add_left _ _)
    | inr jb =>
      rw [hq] at h; simp only [Sum.elim_inr] at h
      simp only [DecisionTree.queries, h]; exact Nat.add_le_add_left (ih _) 1

/-- A tree querying a whole finite set of coordinates and then answering `F`. -/
theorem exists_full_tree [Finite Ω] (h : Set Ω → Bool) :
    ∃ t : DecisionTree Ω Bool Bool, (∀ X, t.eval (bits X) = h X) ∧ ∃ N, t.MakesAtMost N := by
  classical
  have := Fintype.ofFinite Ω
  have key : ∀ A : Finset Ω, ∀ F : (Ω → Bool) → Bool,
      (∀ x y, (∀ e ∈ A, x e = y e) → F x = F y) →
      ∃ t : DecisionTree Ω Bool Bool, (∀ x, t.eval x = F x) ∧ t.MakesAtMost A.card := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro F hF
      exact ⟨.leaf (F fun _ => false), fun x => hF _ _ (by simp), fun x => by
        simp [DecisionTree.queries]⟩
    | insert a A ha ih =>
      intro F hF
      have h1 : ∀ b : Bool, ∃ t : DecisionTree Ω Bool Bool,
          (∀ x, t.eval x = F (Function.update x a b)) ∧ t.MakesAtMost A.card := by
        intro b
        apply ih
        intro x y hxy
        apply hF
        intro e he
        by_cases hea : e = a
        · subst hea; simp
        · rw [Function.update_of_ne hea, Function.update_of_ne hea]
          exact hxy e ((Finset.mem_insert.mp he).resolve_left hea)
      choose t ht hq using h1
      refine ⟨.node a t, fun x => ?_, fun x => ?_⟩
      · simp [DecisionTree.eval, ht]
      · rw [Finset.card_insert_of_notMem ha, DecisionTree.queries]
        have := hq (x a) x; omega
  obtain ⟨t, h1, h2⟩ := key Finset.univ (fun x => h {e | x e = true}) (by
    intro x y hxy
    congr 1; ext e; simp [hxy e (Finset.mem_univ e)])
  refine ⟨t, fun X => ?_, _, h2⟩
  rw [h1]; congr 1; ext e; simp [bits]

end Trees

section Prob
variable {Ω Ω' : Type}

/-- Real-valued probability of a set of trees. -/
noncomputable def pr (A : RandDecisionTree Ω Bool Bool) (E : Set (DecisionTree Ω Bool Bool)) : ℝ :=
  (A.toOuterMeasure E).toReal

theorem pr_ne_top (A : RandDecisionTree Ω Bool Bool) (E) : A.toOuterMeasure E ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (by
    calc A.toOuterMeasure E ≤ A.toOuterMeasure Set.univ := A.toOuterMeasure.mono (Set.subset_univ _)
      _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff A _).2 (Set.subset_univ _))

theorem pr_mono {A : RandDecisionTree Ω Bool Bool} {E F : Set _} (h : E ∩ A.support ⊆ F) :
    pr A E ≤ pr A F :=
  ENNReal.toReal_mono (pr_ne_top _ _) (PMF.toOuterMeasure_mono A h)

theorem pr_nonneg (A : RandDecisionTree Ω Bool Bool) (E) : 0 ≤ pr A E := ENNReal.toReal_nonneg

theorem pr_union_le (A : RandDecisionTree Ω Bool Bool) (E F) : pr A (E ∪ F) ≤ pr A E + pr A F := by
  unfold pr
  rw [← ENNReal.toReal_add (pr_ne_top _ _) (pr_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨pr_ne_top _ _, pr_ne_top _ _⟩)
    (MeasureTheory.measure_union_le _ _)

theorem pr_univ (A : RandDecisionTree Ω Bool Bool) : pr A Set.univ = 1 := by
  unfold pr
  rw [(PMF.toOuterMeasure_apply_eq_one_iff A _).2 (Set.subset_univ _)]; rfl

theorem pr_le_one (A : RandDecisionTree Ω Bool Bool) (E) : pr A E ≤ 1 :=
  (pr_mono (Set.subset_univ _)).trans (pr_univ A).le

theorem successProb_eq (A : RandDecisionTree Ω Bool Bool) (x : Ω → Bool) (a : Bool) :
    successProb A x a = pr A {t | t.eval x = a} := by
  unfold successProb pr
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

theorem queryProb_eq (A : RandDecisionTree Ω Bool Bool) (X : Set Ω) (e : Ω) :
    queryProb A X e = pr A {t | e ∈ queriedSet t (bits X)} := rfl

/-- Expected counts: if every tree in the support lies in at most `N` of the sets `E i`, the
probabilities sum to at most `N`. -/
theorem sum_pr_le {ι : Type*} (A : RandDecisionTree Ω Bool Bool) (I : Finset ι)
    (E : ι → Set (DecisionTree Ω Bool Bool)) (N : ℝ) (hN : 0 ≤ N)
    (h : ∀ t ∈ A.support, (({i ∈ (I : Set ι) | t ∈ E i}.ncard : ℕ) : ℝ) ≤ N) :
    ∑ i ∈ I, pr A (E i) ≤ N := by
  classical
  have h1 : ∑ i ∈ I, A.toOuterMeasure (E i) ≤ ENNReal.ofReal N := by
    simp only [PMF.toOuterMeasure_apply]
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    calc ∑' t, ∑ i ∈ I, (E i).indicator A t ≤ ∑' t, A t * ENNReal.ofReal N := by
          refine ENNReal.tsum_le_tsum fun t => ?_
          by_cases ht : t ∈ A.support
          · have e : ∑ i ∈ I, (E i).indicator A t = A t * (({i ∈ (I : Set ι) | t ∈ E i}.ncard : ℕ) : ℝ≥0∞) := by
              have : {i ∈ (I : Set ι) | t ∈ E i} = ((I.filter fun i => t ∈ E i : Finset ι) : Set ι) := by
                ext; simp
              rw [this, Set.ncard_coe_finset, Finset.card_filter]
              push_cast
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : t ∈ E i <;> simp [hi]
            rw [e]
            refine mul_le_mul_right ?_ _
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (h t ht)
          · have h0 : A t = 0 := by simpa using ht
            simp [Set.indicator, h0]
      _ = ENNReal.ofReal N := by rw [ENNReal.tsum_mul_right, A.tsum_coe, one_mul]
  unfold pr
  rw [← ENNReal.toReal_sum (fun i _ => pr_ne_top _ _)]
  exact ENNReal.toReal_le_of_le_ofReal hN h1

theorem queried_ncard (t : DecisionTree Ω Bool Bool) (x : Ω → Bool) :
    (queriedSet t x).Finite ∧ (queriedSet t x).ncard ≤ t.queries x := by
  induction t with
  | leaf a => simp [queriedSet]
  | node i next ih =>
    refine ⟨(ih (x i)).1.insert _, ?_⟩
    simp only [queriedSet, DecisionTree.queries]
    have := Set.ncard_insert_le i (queriedSet (next (x i)) x)
    have := (ih (x i)).2
    omega

/-- If two inputs agree on the coordinates queried on the first, the runs agree. -/
theorem eval_congr (t : DecisionTree Ω Bool Bool) (x y : Ω → Bool)
    (h : ∀ e ∈ queriedSet t x, x e = y e) : t.eval x = t.eval y := by
  induction t with
  | leaf a => rfl
  | node i next ih =>
    have h1 : x i = y i := h i (Set.mem_insert _ _)
    simp only [DecisionTree.eval]
    rw [← h1]
    exact ih _ fun e he => h e (Set.mem_insert_of_mem _ he)

/-- If the run on `x` meets a coordinate where `x`, `y` differ, then one of the two runs meets a
coordinate that is `0` on its own input and `1` on the other. -/
theorem first_diff (t : DecisionTree Ω Bool Bool) (x y : Ω → Bool)
    (h : ∃ e ∈ queriedSet t x, x e ≠ y e) :
    (∃ e ∈ queriedSet t x, x e = false ∧ y e = true) ∨
      ∃ e ∈ queriedSet t y, y e = false ∧ x e = true := by
  induction t with
  | leaf a => simp [queriedSet] at h
  | node i next ih =>
    by_cases h1 : x i = y i
    · obtain ⟨e, he, hne⟩ := h
      rcases he with rfl | he
      · exact absurd h1 hne
      rcases ih (x i) ⟨e, he, hne⟩ with ⟨e', h2, h3⟩ | ⟨e', h2, h3⟩
      · exact Or.inl ⟨e', Set.mem_insert_of_mem _ h2, h3⟩
      · exact Or.inr ⟨e', Set.mem_insert_of_mem _ (h1 ▸ h2), h3⟩
    · cases hx : x i <;> cases hy : y i
      · exact absurd (hx.trans hy.symm) h1
      · exact Or.inl ⟨i, Set.mem_insert _ _, hx, hy⟩
      · exact Or.inr ⟨i, Set.mem_insert _ _, hy, hx⟩
      · exact absurd (hx.trans hy.symm) h1

theorem bits_eq_true {X : Set Ω} {e : Ω} : bits X e = true ↔ e ∈ X := by simp [bits]
theorem bits_eq_false {X : Set Ω} {e : Ω} : bits X e = false ↔ e ∉ X := by simp [bits]

/-- `R` is attained. -/
theorem exists_alg [Finite Ω] (h : Set Ω → Bool) : ∃ A, ComputesWithin A h (R h) := by
  have hne : {t : ℕ | ∃ A : RandDecisionTree Ω Bool Bool, ComputesWithin A h t}.Nonempty := by
    obtain ⟨t, h1, N, h2⟩ := exists_full_tree h
    refine ⟨N, PMF.pure t, ?_, fun X => ?_⟩
    · intro t' ht'
      rw [PMF.support_pure, Set.mem_singleton_iff] at ht'
      exact ht' ▸ h2
    · rw [successProb, PMF.pure_map, h1, PMF.pure_apply_self]; norm_num
  exact Nat.sInf_mem hne

theorem exists_alg_le [Finite Ω] (h : Set Ω → Bool) {t : ℕ} (ht : R h ≤ t) :
    ∃ A, ComputesWithin A h t := by
  obtain ⟨A, h1, h2⟩ := exists_alg h
  exact ⟨A, fun T hT x => (h1 T hT x).trans ht, h2⟩

theorem R_le {h : Set Ω → Bool} {t : ℕ} {A} (hA : ComputesWithin A h t) : R h ≤ t :=
  Nat.sInf_le ⟨A, hA⟩

/-- General simulation inequality. -/
theorem R_sim [Finite Ω] (h : Set Ω → Bool) (h' : Set Ω' → Bool) (φ : Set Ω' → Set Ω)
    (q : Ω → Bool ⊕ (Ω' × Bool)) (o : Bool → Bool)
    (hq : ∀ Y e, bits (φ Y) e = Sum.elim id (fun jb => xor jb.2 (bits Y jb.1)) (q e))
    (ho : Function.Injective o) (hh : ∀ Y, h' Y = o (h (φ Y))) : R h' ≤ R h := by
  obtain ⟨A, h1, h2⟩ := exists_alg h
  refine R_le (A := A.map (simTree q o)) ⟨?_, fun Y => ?_⟩
  · intro t ht y
    rw [PMF.support_map] at ht
    obtain ⟨t, ht, rfl⟩ := ht
    refine (simTree_queries q o (bits (φ {e | y e = true})) y ?_ t).trans (h1 t ht _)
    intro e; rw [hq]
    congr 1; funext jb; congr 1
    simp [bits]
  · refine (h2 (φ Y)).trans ?_
    rw [successProb_eq, successProb]
    rw [PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    refine pr_mono fun t ht => ?_
    have := ht.1
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp, Set.mem_singleton_iff] at this ⊢
    rw [simTree_eval q o _ _ (hq Y), this, hh]

theorem R_restrict [Finite Ω] (h : Set Ω → Bool) (Λ Γ : Set Ω) (hd : Disjoint Λ Γ) :
    R (restrictFn h Λ Γ) ≤ R h := by
  classical
  refine R_sim h _ (fun Y => Γ ∪ Subtype.val '' Y)
    (fun e => if he : e ∈ Λ then .inr (⟨e, he⟩, false) else .inl (decide (e ∈ Γ))) id ?_
    Function.injective_id fun Y => rfl
  intro Y e
  by_cases he : e ∈ Λ
  · have hg : e ∉ Γ := fun hg => Set.disjoint_left.mp hd he hg
    simp [he, bits, hg]
  · simp [he, bits]

theorem R_compl_out [Finite Ω] (h : Set Ω → Bool) : R (fun X => !h X) ≤ R h :=
  R_sim h _ id (fun e => .inr (e, false)) not (by simp) Bool.not_injective fun _ => rfl

theorem R_dual_le [Finite Ω] (h : Set Ω → Bool) : R (dual h) ≤ R h :=
  R_sim h _ compl (fun e => .inr (e, true)) not (by intro Y e; by_cases he : e ∈ Y <;> simp [bits, he])
    Bool.not_injective fun _ => rfl

theorem dual_dual {B : Type} [BooleanAlgebra B] (h : B → Bool) : dual (dual h) = h := by
  funext X; simp [dual]

theorem R_dual [Finite Ω] (h : Set Ω → Bool) : R (dual h) = R h :=
  le_antisymm (R_dual_le h) (by simpa [dual_dual] using R_dual_le (dual h))

theorem R_relabel_le [Finite Ω] (h : Set Ω → Bool) (e : Ω ≃ Ω') :
    R (fun X : Set Ω' => h (e ⁻¹' X)) ≤ R h :=
  R_sim h _ (fun Y => e ⁻¹' Y) (fun x => .inr (e x, false)) id
    (by intro Y x; by_cases he : e x ∈ Y <;> simp [bits, he]) Function.injective_id fun _ => rfl

theorem R_relabel [Finite Ω] (h : Set Ω → Bool) (e : Ω ≃ Ω') :
    R (fun X : Set Ω' => h (e ⁻¹' X)) = R h := by
  refine le_antisymm (R_relabel_le h e) ?_
  have : Finite Ω' := Finite.of_equiv Ω e
  have := R_relabel_le (fun X : Set Ω' => h (e ⁻¹' X)) e.symm
  refine le_of_eq_of_le ?_ this
  congr 1; funext X; congr 1; ext x; simp

/-- A nonconstant function needs at least one query. -/
theorem one_le_R [Finite Ω] (h : Set Ω → Bool) (hn : IsNontrivial h) : 1 ≤ R h := by
  by_contra h0
  have h0 : R h = 0 := by omega
  obtain ⟨A, h1, h2⟩ := exists_alg h
  rw [h0] at h1
  obtain ⟨⟨X, hX⟩, Y, hY⟩ := hn
  have a := h2 X
  have b := h2 Y
  rw [successProb_eq, hX] at a
  rw [successProb_eq, hY] at b
  have hle : pr A {t | t.eval (bits X) = true} + pr A {t | t.eval (bits Y) = false} ≤ 1 := by
    have e : ∀ t ∈ A.support, t.eval (bits X) = t.eval (bits Y) := by
      intro t ht
      apply eval_congr
      have hq := queried_ncard t (bits X)
      have := (hq.2.trans (h1 t ht (bits X)))
      rw [Nat.le_zero, Set.ncard_eq_zero hq.1] at this
      simp [this]
    have := sum_pr_le A (Finset.univ : Finset Bool) (fun b => {t | t.eval (bits X) = b}) 1 zero_le_one ?_
    · rw [Fintype.sum_bool] at this
      refine le_trans ?_ this
      gcongr
      refine pr_mono fun t ht => ?_
      simp only [Set.mem_ofPred_eq]; rw [e t ht.2]; exact ht.1
    · intro t _
      have : {i ∈ ((Finset.univ : Finset Bool) : Set Bool) | t ∈ {t | t.eval (bits X) = i}} = {t.eval (bits X)} := by
        ext i; simp [eq_comm]
      rw [this]; simp
  linarith

/-- Lemma 5, first part. -/
theorem queryProb_ge {h : Set Ω → Bool} {t : ℕ} {P : Set Ω}
    (hP : Minimal (fun X => h X = true) P) {A : RandDecisionTree Ω Bool Bool}
    (hA : ComputesWithin A h t) {e : Ω} (he : e ∈ P) : 1 / 3 ≤ queryProb A P e := by
  have h1 := hA.2 P
  have h2 := hA.2 (P \ {e})
  have h3 : h (P \ {e}) = false := by
    by_contra hc
    have := hP.le_of_le (y := P \ {e}) (by simpa using hc) Set.sdiff_subset he
    exact this.2 rfl
  rw [successProb_eq, hP.prop] at h1
  rw [successProb_eq, h3] at h2
  rw [queryProb_eq]
  have h4 : 1 ≤ pr A {t | e ∈ queriedSet t (bits P)} + pr A {t | t.eval (bits P) = t.eval (bits (P \ {e}))} := by
    rw [← pr_univ A]
    refine le_trans (pr_mono ?_) (pr_union_le _ _ _)
    rintro t -
    by_cases hq : e ∈ queriedSet t (bits P)
    · exact Or.inl hq
    · right
      apply eval_congr
      intro e' he'
      have hne : e' ≠ e := fun h => hq (h ▸ he')
      by_cases hm : e' ∈ P <;> simp [bits, hm, hne]
  have h5 := sum_pr_le A (Finset.univ : Finset (Fin 3)) ![{t | t.eval (bits P) = true},
    {t | t.eval (bits (P \ {e})) = false}, {t | t.eval (bits P) = t.eval (bits (P \ {e}))}] 2
    (by norm_num) ?_
  · simp [Fin.sum_univ_three] at h5
    linarith
  · intro t _
    have : {i ∈ ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) | t ∈ (![{t | t.eval (bits P) = true},
      {t | t.eval (bits (P \ {e})) = false}, {t | t.eval (bits P) = t.eval (bits (P \ {e}))}] :
      Fin 3 → Set (DecisionTree Ω Bool Bool)) i} ≠ Set.univ := by
      intro hu
      have a0 : (0 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := trivial
      have a1 : (1 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := trivial
      have a2 : (2 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := trivial
      rw [← hu] at a0 a1 a2
      have b0 := a0.2; have b1 := a1.2; have b2 := a2.2
      change t.eval (bits P) = true at b0
      change t.eval (bits (P \ {e})) = false at b1
      change t.eval (bits P) = t.eval (bits (P \ {e})) at b2
      rw [b0, b1] at b2; exact absurd b2 (by decide)
    have h6 := Set.ncard_lt_card this
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h6
    exact_mod_cast Nat.lt_succ_iff.mp h6

theorem minterm_card [Finite Ω] {h : Set Ω → Bool} {t : ℕ} (ht : R h ≤ t) {P : Set Ω}
    (hP : Minimal (fun X => h X = true) P) : P.ncard ≤ 3 * t := by
  classical
  have := Fintype.ofFinite Ω
  obtain ⟨A, hA⟩ := exists_alg_le h ht
  have h1 := sum_pr_le A P.toFinset (fun e => {t | e ∈ queriedSet t (bits P)}) t (by positivity) ?_
  · have h2 : ∑ e ∈ P.toFinset, (1 / 3 : ℝ) ≤ t :=
      (Finset.sum_le_sum fun e he => queryProb_ge hP hA (by simpa using he)).trans h1
    rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card'] at h2
    have : (P.ncard : ℝ) ≤ 3 * t := by linarith
    exact_mod_cast this
  · intro T hT
    have hq := queried_ncard T (bits P)
    exact_mod_cast ((Set.ncard_le_ncard (s := {i | i ∈ (↑P.toFinset : Set Ω) ∧ T ∈ {t | i ∈ queriedSet t (bits P)}}) (fun e he => he.2) hq.1).trans hq.2).trans (hA.1 T hT _)

/-- **Abstract swap bound.** `Q i`, `i ∈ ι`, are minterms of `h`; for every pair `j ∈ J`,
`act j` permutes the indices. If for every `i` at least `m` pairs `j` come with a coordinate of
`Q i` that is missing from `Q (act j i)`, and every coordinate missing from `Q i` belongs to
`Q (act j i)` for at most `D` pairs `j`, then `m ≤ 6 D t`. -/
theorem swap_abstract [Finite Ω] {h : Set Ω → Bool} {t : ℕ} (ht : R h ≤ t)
    {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J] (Q : ι → Set Ω)
    (hQ : ∀ i, Minimal (fun X => h X = true) (Q i)) (act : J → ι → ι)
    (hact : ∀ j i, act j (act j i) = i) (m D : ℝ)
    (hD : 0 ≤ D) (hlow : ∀ i, ∃ T : Finset J, m ≤ T.card ∧ ∀ j ∈ T, ∃ e ∈ Q i, e ∉ Q (act j i))
    (hup : ∀ i, ∀ e ∉ Q i, (({j | e ∈ Q (act j i)}.ncard : ℕ) : ℝ) ≤ D) :
    m ≤ 6 * D * t := by
  classical
  obtain ⟨A, hA⟩ := exists_alg_le h ht
  let Z : ι → ι → Set (DecisionTree Ω Bool Bool) := fun i i' =>
    {T | ∃ e ∈ queriedSet T (bits (Q i)), bits (Q i) e = false ∧ bits (Q i') e = true}
  let Y : ι → ι → Set (DecisionTree Ω Bool Bool) := fun i i' =>
    {T | ∃ e ∈ queriedSet T (bits (Q i)), bits (Q i) e ≠ bits (Q i') e}
  have hYZ : ∀ i i', pr A (Y i i') ≤ pr A (Z i i') + pr A (Z i' i) := fun i i' =>
    (pr_mono fun T hT => by
      rcases first_diff T _ _ hT.1 with h | h
      · exact Or.inl h
      · exact Or.inr h).trans (pr_union_le _ _ _)
  have lower : ∀ i, m / 3 ≤ ∑ j, pr A (Y i (act j i)) := by
    intro i
    obtain ⟨T, hT, hj⟩ := hlow i
    calc m / 3 ≤ ∑ j ∈ T, (1 / 3 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; linarith
      _ ≤ ∑ j ∈ T, pr A (Y i (act j i)) := by
          refine Finset.sum_le_sum fun j hjT => ?_
          obtain ⟨e, he, he'⟩ := hj j hjT
          refine (queryProb_ge (hQ i) hA he).trans (pr_mono fun T hT => ⟨e, hT.1, ?_⟩)
          rw [bits_eq_true.2 he, bits_eq_false.2 he']; decide
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun j => pr_nonneg _ _
  have upper : ∀ i, ∑ j, pr A (Z i (act j i)) ≤ D * t := by
    intro i
    refine sum_pr_le A Finset.univ (fun j => Z i (act j i)) (D * t) (by positivity) fun T hT => ?_
    have hq := queried_ncard T (bits (Q i))
    have hqt := hq.2.trans (hA.1 T hT _)
    let q : Finset Ω := (hq.1.subset (t := queriedSet T (bits (Q i)) \ Q i) Set.sdiff_subset).toFinset
    have hsub : {j ∈ ((Finset.univ : Finset J) : Set J) | T ∈ Z i (act j i)} ⊆
        ((q.biUnion fun e => Finset.univ.filter fun j => e ∈ Q (act j i) : Finset J) : Set J) := by
      rintro j ⟨-, e, he, h1, h2⟩
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_filter, Finset.mem_univ, true_and]
      exact ⟨e, by simpa [q] using ⟨he, bits_eq_false.1 h1⟩, bits_eq_true.1 h2⟩
    have h1 := (Set.ncard_le_ncard hsub (Finset.finite_toSet _))
    rw [Set.ncard_coe_finset] at h1
    have h2 : ((q.biUnion fun e => Finset.univ.filter fun j => e ∈ Q (act j i)).card : ℝ) ≤ q.card * D := by
      refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
      push_cast
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun e he => ?_
      have he' : e ∉ Q i := by
        have : e ∈ queriedSet T (bits (Q i)) \ Q i := by simpa [q] using he
        exact this.2
      have := hup i e he'
      rwa [show {j | e ∈ Q (act j i)} = ((Finset.univ.filter fun j => e ∈ Q (act j i) : Finset J) : Set J) by
        ext; simp, Set.ncard_coe_finset] at this
    have h3 : (q.card : ℝ) ≤ t := by
      have : q.card ≤ (queriedSet T (bits (Q i))).ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (by simp [q]) hq.1
      exact_mod_cast this.trans hqt
    calc _ ≤ (((q.biUnion fun e => Finset.univ.filter fun j => e ∈ Q (act j i)).card : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ ≤ q.card * D := h2
      _ ≤ D * t := by rw [mul_comm]; gcongr
  have flip : ∑ i, ∑ j, pr A (Z (act j i) i) = ∑ i, ∑ j, pr A (Z i (act j i)) := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => pr A (Z i (act j i)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Fintype.sum_equiv (⟨act j, act j, hact j, hact j⟩ : ι ≃ ι) _ _ fun i => ?_
    simp only [Equiv.coe_fn_mk, hact]
  have tot : ∑ _i : ι, m / 3 ≤ ∑ _i : ι, 2 * (D * t) := by
    calc _ ≤ ∑ i, ∑ j, pr A (Y i (act j i)) := Finset.sum_le_sum fun i _ => lower i
      _ ≤ ∑ i, ∑ j, (pr A (Z i (act j i)) + pr A (Z (act j i) i)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hYZ _ _
      _ = 2 * ∑ i, ∑ j, pr A (Z i (act j i)) := by
          simp only [Finset.sum_add_distrib]; rw [flip]; ring
      _ ≤ _ := by rw [← Finset.mul_sum]; gcongr with i _; exact upper i
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at tot
  have hc : (0 : ℝ) < (Finset.univ : Finset ι).card := by
    exact_mod_cast Finset.card_pos.2 Finset.univ_nonempty
  have := le_of_mul_le_mul_left tot hc
  linarith

/-- Stop after `k` queries, answering `false`. -/
def trunc : ℕ → DecisionTree Ω Bool Bool → DecisionTree Ω Bool Bool
  | _, .leaf a => .leaf a
  | 0, .node _ _ => .leaf false
  | k + 1, .node i next => .node i fun b => trunc k (next b)

theorem trunc_queries (t : DecisionTree Ω Bool Bool) (k : ℕ) (x : Ω → Bool) :
    (trunc k t).queries x ≤ k := by
  induction t generalizing k with
  | leaf a => cases k <;> simp [trunc, DecisionTree.queries]
  | node i next ih =>
    cases k with
    | zero => simp [trunc, DecisionTree.queries]
    | succ k => simp only [trunc, DecisionTree.queries]; have := ih (x i) k; omega

theorem trunc_eval (t : DecisionTree Ω Bool Bool) (k : ℕ) (x : Ω → Bool) (h : t.queries x ≤ k) :
    (trunc k t).eval x = t.eval x := by
  induction t generalizing k with
  | leaf a => cases k <;> simp [trunc]
  | node i next ih =>
    cases k with
    | zero => simp [DecisionTree.queries] at h
    | succ k =>
      simp only [trunc, DecisionTree.eval]
      simp only [DecisionTree.queries] at h
      exact ih _ _ (by omega)

theorem R_le_of_zeroError (h : Set Ω → Bool) (A : RandDecisionTree Ω Bool Bool)
    (hA : IsZeroError A h) : (R h : ℝ≥0∞) ≤ 3 * ⨆ X : Set Ω, expectedQueries A X := by
  set T := ⨆ X : Set Ω, expectedQueries A X with hT
  by_cases htop : T = ∞
  · rw [htop, ENNReal.mul_top (by norm_num)]; exact le_top
  have h3 : 3 * T ≠ ∞ := ENNReal.mul_ne_top (by norm_num) htop
  set K := ⌊(3 * T).toReal⌋₊ with hK
  have hKle : (K : ℝ≥0∞) ≤ 3 * T := by
    rw [← ENNReal.ofReal_toReal h3, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le ENNReal.toReal_nonneg)
  have hlt : T.toReal * 3 < K + 1 := by
    have := Nat.lt_floor_add_one (3 * T).toReal
    rw [ENNReal.toReal_mul] at this
    simp only [ENNReal.toReal_ofNat] at this
    rw [ENNReal.toReal_mul] at hK
    simp only [ENNReal.toReal_ofNat] at hK
    rw [hK]; linarith
  refine le_trans ?_ hKle
  rw [Nat.cast_le]
  refine R_le (A := A.map (trunc K)) ⟨?_, fun X => ?_⟩
  · intro t ht x
    rw [PMF.support_map] at ht
    obtain ⟨t, -, rfl⟩ := ht
    exact trunc_queries t K x
  · rw [successProb, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply]
    change 2 / 3 ≤ pr A _
    have h1 : 1 ≤ pr A (((fun t => t.eval (bits X)) ∘ trunc K) ⁻¹' {h X}) +
        pr A {t | K + 1 ≤ t.queries (bits X)} := by
      rw [← pr_univ A]
      refine le_trans (pr_mono fun t ht => ?_) (pr_union_le _ _ _)
      by_cases hq : K + 1 ≤ t.queries (bits X)
      · exact Or.inr hq
      · left
        simp only [Set.mem_preimage, Function.comp, Set.mem_singleton_iff]
        rw [trunc_eval _ _ _ (by omega)]
        exact hA t ht.2 X
    have h2 : ((K + 1 : ℕ) : ℝ≥0∞) * A.toOuterMeasure {t | K + 1 ≤ t.queries (bits X)} ≤ T := by
      refine le_trans ?_ (le_iSup (fun X => expectedQueries A X) X)
      rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left, expectedQueries]
      refine ENNReal.tsum_le_tsum fun t => ?_
      by_cases ht : K + 1 ≤ t.queries (bits X)
      · rw [Set.indicator_of_mem (by exact ht), mul_comm]
        gcongr
      · rw [Set.indicator_of_notMem (by exact ht)]; simp
    have h4 : ((K : ℝ) + 1) * pr A {t | K + 1 ≤ t.queries (bits X)} ≤ T.toReal := by
      have := ENNReal.toReal_mono htop h2
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
      push_cast at this
      exact this
    have hp := pr_nonneg A {t | K + 1 ≤ t.queries (bits X)}
    have h5 : pr A {t | K + 1 ≤ t.queries (bits X)} ≤ 1 / 3 := by
      by_contra hc
      push Not at hc
      have : ((K : ℝ) + 1) * (1 / 3) < ((K : ℝ) + 1) * pr A {t | K + 1 ≤ t.queries (bits X)} := by
        gcongr
      linarith
    linarith

/-- `R_{1/3} ≤ 3 R_0`. -/
theorem R_le_three_R0 (h : Set Ω → Bool) : (R h : ℝ≥0∞) ≤ 3 * R0 h := by
  by_contra hc
  push Not at hc
  rw [mul_comm, ← ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))] at hc
  simp only [R0, iInf_lt_iff] at hc
  obtain ⟨A, hA, hlt⟩ := hc
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm] at hlt
  exact absurd (R_le_of_zeroError h A hA) (not_le.mpr hlt)

end Prob
end RandAKR.Aux

namespace RandAKR.Aux
open RandAKR QAlgorithms

section
variable {U V : Type}

/-- Relabelling rows and columns, as an order automorphism. -/
def bmap (σ : Equiv.Perm U) (τ : Equiv.Perm V) : Set (U × V) ≃o Set (U × V) where
  toFun X := Prod.map σ τ '' X
  invFun X := Prod.map σ.symm τ.symm '' X
  left_inv X := by ext ⟨u, v⟩; simp [Set.mem_image]
  right_inv X := by ext ⟨u, v⟩; simp [Set.mem_image]
  map_rel_iff' := by
    intro X Y
    exact Set.image_subset_image_iff (σ.injective.prodMap τ.injective)

theorem bmap_apply (σ : Equiv.Perm U) (τ : Equiv.Perm V) (X : Set (U × V)) :
    bmap σ τ X = Prod.map σ τ '' X := rfl

theorem mem_bmap (σ : Equiv.Perm U) (τ : Equiv.Perm V) (X : Set (U × V)) (u : U) (v : V) :
    (u, v) ∈ bmap σ τ X ↔ (σ.symm u, τ.symm v) ∈ X := by
  rw [bmap_apply]
  constructor
  · rintro ⟨⟨a, b⟩, h, h'⟩
    simp only [Prod.map_apply, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    simpa using h
  · intro h; exact ⟨_, h, by simp⟩

theorem bmap_mul (σ σ' : Equiv.Perm U) (τ τ' : Equiv.Perm V) (X : Set (U × V)) :
    bmap σ' τ' (bmap σ τ X) = bmap (σ' * σ) (τ' * τ) X := by
  ext ⟨u, v⟩; simp only [mem_bmap]; rfl

theorem rows_iff {g : Set (U × V) → Bool} {ρ : Restriction (Set (U × V))} {S : Finset U} :
    RowsInterchangeable g ρ S ↔
      ∀ σ : Equiv.Perm U, (∀ u, u ∉ S → σ u = u) → Pres g ρ (bmap σ 1) := Iff.rfl

theorem cols_iff {g : Set (U × V) → Bool} {ρ : Restriction (Set (U × V))} {S : Finset V} :
    ColsInterchangeable g ρ S ↔
      ∀ τ : Equiv.Perm V, (∀ u, u ∉ S → τ u = u) → Pres g ρ (bmap 1 τ) := Iff.rfl

theorem RowsInterchangeable.mono' {g : Set (U × V) → Bool} {ρ : Restriction (Set (U × V))}
    {S T : Finset U} (h : RowsInterchangeable g ρ S) (hT : T ⊆ S) : RowsInterchangeable g ρ T :=
  fun σ hσ => h σ fun v hv => hσ v fun hv' => hv (hT hv')

theorem ColsInterchangeable.mono' {g : Set (U × V) → Bool} {ρ : Restriction (Set (U × V))}
    {S T : Finset V} (h : ColsInterchangeable g ρ S) (hT : T ⊆ S) : ColsInterchangeable g ρ T :=
  fun σ hσ => h σ fun v hv => hσ v fun hv' => hv (hT hv')

/-- Permuting interchangeable rows and columns simultaneously. -/
theorem pres_both {g : Set (U × V) → Bool} {ρ : Restriction (Set (U × V))} {S : Finset U}
    {T : Finset V} (h₁ : RowsInterchangeable g ρ S) (h₂ : ColsInterchangeable g ρ T)
    {σ : Equiv.Perm U} {τ : Equiv.Perm V} (hσ : ∀ u, u ∉ S → σ u = u) (hτ : ∀ v, v ∉ T → τ v = v) :
    Pres g ρ (bmap σ τ) := by
  have := (rows_iff.1 h₁ σ hσ).trans (cols_iff.1 h₂ τ hτ)
  have e : (bmap σ 1).trans (bmap 1 τ) = (bmap σ τ : Set (U × V) ≃o Set (U × V)) := by
    refine DFunLike.ext _ _ fun X => ?_
    rw [OrderIso.trans_apply, bmap_mul, one_mul, mul_one]
  rwa [e] at this

theorem bcoord {g : Set (U × V) → Bool} {ρ : Restriction (Set (U × V))} (s : Bool) :
    (∀ X, signed (restrictFn g ρ.free ρ.fixed) s X = true ↔
        ρ.Accepts g s ((Subtype.val '' X : Set (U × V)))) ∧
      ∀ P, ρ.IsMinterm g s ((Subtype.val '' P : Set (U × V))) ↔
        Minimal (fun X => signed (restrictFn g ρ.free ρ.fixed) s X = true) P := by
  refine coord (fun X : Set ρ.free => (Subtype.val '' X : Set (U × V))) ?_ ?_ ?_ ?_
    (restrictFn g ρ.free ρ.fixed) (fun X => rfl) s
  · rintro X _ ⟨x, -, rfl⟩; exact x.2
  · intro X Y; exact Set.image_subset_image_iff Subtype.val_injective
  · intro Y hY; exact ⟨Subtype.val ⁻¹' Y, by
      change Subtype.val '' _ = _
      rw [Subtype.image_preimage_coe]; exact Set.inter_eq_right.2 hY⟩
  · intro X; change Subtype.val '' _ = ρ.free \ Subtype.val '' X
    rw [Set.image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe]

theorem val_surj {Λ Y : Set (U × V)} (hY : Y ⊆ Λ) :
    (Subtype.val '' (Subtype.val ⁻¹' Y : Set Λ) : Set (U × V)) = Y := by
  rw [Subtype.image_preimage_coe]; exact Set.inter_eq_right.2 hY

theorem R_signed' {Ω : Type} [Finite Ω] (h : Set Ω → Bool) (s : Bool) : R (signed h s) = R h := by
  cases s
  · exact R_dual h
  · rfl

/-- Lemma 5 for bipartite graphs. -/
theorem bminterm_card [Finite U] [Finite V] {g : Set (U × V) → Bool}
    {ρ : Restriction (Set (U × V))} {s : Bool} {P : Set (U × V)} (hP : ρ.IsMinterm g s P) :
    P.ncard ≤ 3 * R g := by
  have h1 := hP
  rw [← val_surj hP.1.1] at h1
  have h2 := minterm_card (t := R g)
    ((R_signed' _ s).trans_le (R_restrict g ρ.free ρ.fixed ρ.disjoint)) (((bcoord s).2 _).1 h1)
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, val_surj hP.1.1] at h2
  exact h2

end

section Swap

open Classical in
/-- The swap bound for lines of one kind: coordinates are embedded in `L × O` by `i`. -/
theorem swap_lines {Ω L O : Type} [Finite Ω] [Fintype L] [Fintype O] (i : Ω → L × O)
    (h : Set Ω → Bool) (t : ℕ) (ht : R h ≤ t) (S : Finset L) (P : Set (L × O))
    (hmin : ∀ σ : Equiv.Perm L, (∀ v, v ∉ S → σ v = v) →
      Minimal (fun X => h X = true) {ω | (σ.symm (i ω).1, (i ω).2) ∈ P} ∧
        ∀ x : L × O, (σ.symm x.1, x.2) ∈ P → x ∈ Set.range i)
    (d : ℕ) (hd : ∀ v : O, {u | u ∈ S ∧ (u, v) ∈ P}.ncard ≤ d) :
    ({u | u ∈ S ∧ ∃ v, (u, v) ∈ P}.ncard : ℝ) * ((S.card : ℝ) - d - 1) ≤ 24 * t * d := by
  rcases isEmpty_or_nonempty O with hO | hO
  · have : {u | u ∈ S ∧ ∃ v, (u, v) ∈ P} = ∅ := by
      ext u; simp
    rw [this]; simp; positivity
  let ι := {σ : Equiv.Perm L // ∀ v, v ∉ S → σ v = v}
  let J := {j : L × L // j.1 ∈ S ∧ j.2 ∈ S}
  let act : J → ι → ι := fun j σ => ⟨Equiv.swap j.1.1 j.1.2 * σ.1, fun v hv => by
    rw [Equiv.Perm.mul_apply, σ.2 v hv]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hv (h ▸ j.2.1)) (fun h => hv (h ▸ j.2.2))⟩
  let Q : ι → Set Ω := fun σ => {ω | (σ.1.symm (i ω).1, (i ω).2) ∈ P}
  have hQ : ∀ σ, Minimal (fun X => h X = true) (Q σ) := fun σ => (hmin σ.1 σ.2).1
  have : Nonempty ι := ⟨⟨1, fun _ _ => rfl⟩⟩
  have hmem : ∀ σ : ι, ∀ v, σ.1.symm v ∈ S ↔ v ∈ S := by
    intro σ v
    constructor
    · intro h; by_contra hv
      have := σ.2 v hv
      rw [← this, Equiv.symm_apply_apply] at h; exact hv h
    · intro h; by_contra hv
      have := σ.2 _ hv
      rw [Equiv.apply_symm_apply] at this; exact hv (this ▸ h)
  have hdeg : ∀ σ : ι, ∀ v, (S.filter fun u => (σ.1.symm u, v) ∈ P).card ≤ d := by
    intro σ v
    refine le_trans ?_ (hd v)
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ σ.1.symm.injective]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨u, hu, rfl⟩
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hu
    exact ⟨(hmem σ u).2 hu.1, hu.2⟩
  have hk : ∀ σ : ι, (S.filter fun u => ∃ w, (σ.1.symm u, w) ∈ P).card =
      {u | u ∈ S ∧ ∃ v, (u, v) ∈ P}.ncard := by
    intro σ
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ σ.1.symm.injective]
    congr 1; ext v
    simp only [Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, ⟨hu, w, hw⟩, rfl⟩
      exact ⟨(hmem σ u).2 hu, _, hw⟩
    · rintro ⟨hv, u, hu⟩
      refine ⟨σ.1 v, ⟨?_, u, by simpa using hu⟩, by simp⟩
      rw [← hmem σ]; simpa using hv
  have hsw : ∀ (j : J) (σ : ι) (a : L), (act j σ).1.symm a =
      σ.1.symm (Equiv.swap j.1.1 j.1.2 a) := by
    intro j σ a
    rw [Equiv.symm_apply_eq]
    change a = Equiv.swap _ _ (σ.1 _)
    simp
  have key := swap_abstract (t := t) ht Q hQ act
    (by intro j σ; apply Subtype.ext
        change Equiv.swap _ _ * (Equiv.swap _ _ * σ.1) = σ.1
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul])
    ({u | u ∈ S ∧ ∃ v, (u, v) ∈ P}.ncard * ((S.card : ℝ) - d - 1)) (4 * d) (by positivity) ?_ ?_
  · linarith
  · intro σ
    set N := S.filter fun u => ∃ w, (σ.1.symm u, w) ∈ P with hN
    have hx : ∀ u : L, ∃ x, u ∈ N → (σ.1.symm u, x) ∈ P := fun u => by
      by_cases hu : u ∈ N
      · exact (Finset.mem_filter.1 hu).2.imp fun x hx _ => hx
      · exact ⟨Classical.arbitrary O, fun h => absurd h hu⟩
    choose x hx using hx
    let T₀ : Finset (L × L) := N.biUnion fun u =>
      (S.filter fun v => (σ.1.symm v, x u) ∉ P).image fun v => (u, v)
    have hT₀ : ∀ j ∈ T₀, j.1 ∈ N ∧ j.2 ∈ S ∧ (σ.1.symm j.2, x j.1) ∉ P := by
      intro j hj
      simp only [T₀, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hj
      obtain ⟨u, hu, v, hv, rfl⟩ := hj
      exact ⟨hN ▸ by simpa [hN] using hu, hv⟩
    refine ⟨T₀.subtype fun j => j.1 ∈ S ∧ j.2 ∈ S, ?_, ?_⟩
    · have h1 : (T₀.subtype fun j => j.1 ∈ S ∧ j.2 ∈ S).card = T₀.card := by
        rw [Finset.card_subtype, Finset.filter_true_of_mem]
        intro j hj
        exact ⟨(Finset.mem_filter.1 (hT₀ j hj).1).1, (hT₀ j hj).2.1⟩
      rw [h1, Finset.card_biUnion]
      · push_cast
        rw [← hk σ, ← nsmul_eq_mul]
        refine Finset.card_nsmul_le_sum _ _ _ fun u hu => ?_
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).2)]
        have h2 : S.card ≤ (S.filter fun v => (σ.1.symm v, x u) ∉ P).card + d := by
          have := Finset.card_filter_add_card_filter_not (s := S) fun v => (σ.1.symm v, x u) ∈ P
          have := hdeg σ (x u)
          omega
        have h3 : (S.card : ℝ) ≤ (S.filter fun v => (σ.1.symm v, x u) ∉ P).card + d := by
          exact_mod_cast h2
        linarith
      · intro u _ u' _ huu'
        rw [Function.onFun, Finset.disjoint_left]
        intro j hj hj'
        simp only [Finset.mem_image] at hj hj'
        obtain ⟨v, -, rfl⟩ := hj
        obtain ⟨v', -, h⟩ := hj'
        exact huu' (Prod.ext_iff.1 h).1.symm
    · rintro ⟨⟨u, v⟩, hj⟩ hjT
      have h1 := hT₀ (u, v) (Finset.mem_subtype.1 hjT)
      have hux := hx u h1.1
      simp only at h1
      obtain ⟨ω, hω⟩ := (hmin σ.1 σ.2).2 (u, x u) hux
      refine ⟨ω, ?_, ?_⟩
      · change (σ.1.symm (i ω).1, (i ω).2) ∈ P
        rw [hω]; exact hux
      · change ((act _ σ).1.symm (i ω).1, (i ω).2) ∉ P
        rw [hω, hsw]
        simp only [Equiv.swap_apply_left]
        exact h1.2.2
  · rintro σ e heQ
    obtain ⟨y, z⟩ : L × O := i e
    set y := (i e).1 with hy
    set z := (i e).2 with hz
    have hyz : (σ.1.symm y, z) ∉ P := heQ
    let Ay := (S.filter fun w => (σ.1.symm w, z) ∈ P)
    let B : Finset (L × L) := (Ay.image (fun w => (y, w)) ∪ Ay.image (fun w => (w, y)))
    have hB : B.card ≤ 4 * d := by
      have a1 : Ay.card ≤ d := hdeg σ z
      have : B.card ≤ _ := Finset.card_union_le (Ay.image (fun w => (y, w))) (Ay.image (fun w => (w, y)))
      have := Finset.card_image_le (s := Ay) (f := fun w => (y, w))
      have := Finset.card_image_le (s := Ay) (f := fun w => (w, y))
      omega
    have : ({j : J | e ∈ Q (act j σ)}.ncard : ℕ) ≤ B.card := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
      refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
      rintro _ ⟨⟨⟨u, v⟩, hu, hv⟩, hj, rfl⟩
      have h1 : ((act ⟨(u, v), hu, hv⟩ σ).1.symm y, z) ∈ P := hj
      rw [hsw] at h1
      simp only at h1 hu hv
      simp only [B, Ay, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.coe_filter, Set.mem_ofPred_eq, Prod.mk.injEq]
      rw [Equiv.swap_apply_def] at h1
      split_ifs at h1 with a b
      · exact Or.inl ⟨v, ⟨hv, h1⟩, a, rfl⟩
      · exact Or.inr ⟨u, ⟨hu, h1⟩, rfl, b⟩
      · exact absurd h1 hyz
    exact_mod_cast this.trans hB

variable {U V : Type} [Fintype U] [Fintype V]

/-- Lemma 6 for rows. -/
theorem swap_rows (g : Set (U × V) → Bool) (ρ : Restriction (Set (U × V))) (t : ℕ)
    (ht : R (restrictFn g ρ.free ρ.fixed) ≤ t) (S : Finset U) (hinter : RowsInterchangeable g ρ S)
    (s : Bool) (P : Set (U × V)) (hP : ρ.IsMinterm g s P)
    (d : ℕ) (hd : ∀ v : V, {u | u ∈ S ∧ (u, v) ∈ P}.ncard ≤ d) :
    ({u | u ∈ S ∧ ∃ v, (u, v) ∈ P}.ncard : ℝ) * ((S.card : ℝ) - d - 1) ≤ 24 * t * d := by
  classical
  refine swap_lines (Ω := ρ.free) (fun ω => ω.1) _ t ((R_signed' _ s).trans_le ht) S P ?_ d hd
  intro σ hσ
  have h1 := (rows_iff.1 hinter σ hσ).minterm hP
  have h2 : ∀ x : U × V, (σ.symm x.1, x.2) ∈ P ↔ x ∈ bmap σ 1 P := fun x =>
    (mem_bmap σ 1 P x.1 x.2).symm
  constructor
  · have := h1
    rw [← val_surj h1.1.1] at this
    convert ((bcoord s).2 _).1 this using 1
    ext ω; exact h2 _
  · intro x hx
    rw [Subtype.range_coe]
    exact h1.1.1 ((h2 x).1 hx)

/-- Lemma 6 for columns. -/
theorem swap_cols (g : Set (U × V) → Bool) (ρ : Restriction (Set (U × V))) (t : ℕ)
    (ht : R (restrictFn g ρ.free ρ.fixed) ≤ t) (S : Finset V) (hinter : ColsInterchangeable g ρ S)
    (s : Bool) (P : Set (U × V)) (hP : ρ.IsMinterm g s P)
    (d : ℕ) (hd : ∀ u : U, {v | v ∈ S ∧ (u, v) ∈ P}.ncard ≤ d) :
    ({v | v ∈ S ∧ ∃ u, (u, v) ∈ P}.ncard : ℝ) * ((S.card : ℝ) - d - 1) ≤ 24 * t * d := by
  classical
  refine swap_lines (Ω := ρ.free) (fun ω => (ω.1.2, ω.1.1)) _ t ((R_signed' _ s).trans_le ht) S
    {x | (x.2, x.1) ∈ P} ?_ d hd
  intro τ hτ
  have h1 := (cols_iff.1 hinter τ hτ).minterm hP
  have h2 : ∀ x : V × U, (x.2, τ.symm x.1) ∈ P ↔ (x.2, x.1) ∈ bmap 1 τ P := fun x =>
    (mem_bmap 1 τ P x.2 x.1).symm
  constructor
  · have := h1
    rw [← val_surj h1.1.1] at this
    convert ((bcoord s).2 _).1 this using 1
    ext ω; exact h2 (ω.1.2, ω.1.1)
  · intro x hx
    exact ⟨⟨(x.2, x.1), h1.1.1 ((h2 x).1 hx)⟩, rfl⟩

end Swap
end RandAKR.Aux

namespace RandAKR.Aux
open RandAKR

section Gen
variable {U V : Type}

theorem b2_restriction_eq {B : Type} [BooleanAlgebra B] {ρ ρ' : Restriction B}
    (h1 : ρ.free = ρ'.free) (h2 : ρ.fixed = ρ'.fixed) : ρ = ρ' := by
  cases ρ; cases ρ'; simp only at h1 h2; subst h1; subst h2; rfl

/-- Anything covered by background plus `X` and accepted by the sign gives acceptance of `X`. -/
theorem b2_accepts_of {B : Type} [BooleanAlgebra B] {h : B → Bool} (hm : Monotone h)
    {ρ : Restriction B} {s : Bool} {Z X : B} (hZ : signed h s Z = true)
    (hle : Z ≤ ρ.background s ⊔ X) (hX : X ≤ ρ.free) : ρ.Accepts h s X :=
  ⟨hX, le_antisymm (Bool.le_true _) (hZ ▸ signed_mono hm s hle)⟩

theorem b2_fix_rows [DecidableEq U] {A : Finset U} {σ : Equiv.Perm U} (hσ : ∀ u, u ∉ A → σ u = u) (u : U) :
    (σ.symm u ∈ A ↔ u ∈ A) ∧ (u ∉ A → σ.symm u = u) := by
  have h2 : ∀ u, u ∉ A → σ.symm u = u := fun u hu => by
    rw [Equiv.symm_apply_eq, hσ u hu]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, h2 u⟩
  · by_contra hu; rw [h2 u hu] at h; exact hu h
  · by_contra hu
    have := hσ _ hu
    rw [Equiv.apply_symm_apply] at this; rw [← this] at hu; exact hu h

/-- A restriction with a rectangular free part whose fixed lines are constant towards the free
lines of the other kind is symmetric. -/
theorem b2_symmetric_of_const [DecidableEq U] [DecidableEq V] {g : Set (U × V) → Bool}
    (hg : IsBipartiteProperty g)
    {ρ : Restriction (Set (U × V))} {A : Finset U} {B : Finset V} (hf : ρ.free = rect A B)
    (h1 : ∀ v ∉ B, ∀ u ∈ A, ∀ u' ∈ A, (u, v) ∈ ρ.fixed → (u', v) ∈ ρ.fixed)
    (h2 : ∀ u ∉ A, ∀ v ∈ B, ∀ v' ∈ B, (u, v) ∈ ρ.fixed → (u, v') ∈ ρ.fixed) :
    IsSymmetric g ρ A B := by
  have hd : ∀ u ∈ A, ∀ v ∈ B, (u, v) ∉ ρ.fixed := fun u hu v hv h =>
    Set.disjoint_left.mp ρ.disjoint (hf ▸ (⟨hu, hv⟩ : (u, v) ∈ rect A B)) h
  refine ⟨hf, rows_iff.2 fun σ hσ => ?_, cols_iff.2 fun τ hτ => ?_⟩
  · refine Pres.of_fixed (fun X => hg σ 1 X) ?_ ?_
    · rw [hf]; ext ⟨u, v⟩
      rw [mem_bmap]
      change (_ ∧ _) ↔ (_ ∧ _)
      simp only [(b2_fix_rows hσ u).1]; rfl
    · ext ⟨u, v⟩
      rw [mem_bmap]
      change (σ.symm u, v) ∈ _ ↔ _
      by_cases hu : u ∈ A
      · have hu' := (b2_fix_rows hσ u).1.2 hu
        by_cases hv : v ∈ B
        · exact ⟨fun h => absurd h (hd _ hu' _ hv), fun h => absurd h (hd _ hu _ hv)⟩
        · exact ⟨h1 v hv _ hu' _ hu, h1 v hv _ hu _ hu'⟩
      · rw [(b2_fix_rows hσ u).2 hu]
  · refine Pres.of_fixed (fun X => hg 1 τ X) ?_ ?_
    · rw [hf]; ext ⟨u, v⟩
      rw [mem_bmap]
      change (_ ∧ _) ↔ (_ ∧ _)
      simp only [(b2_fix_rows hτ v).1]; rfl
    · ext ⟨u, v⟩
      rw [mem_bmap]
      change (u, τ.symm v) ∈ _ ↔ _
      by_cases hv : v ∈ B
      · have hv' := (b2_fix_rows hτ v).1.2 hv
        by_cases hu : u ∈ A
        · exact ⟨fun h => absurd h (hd _ hu _ hv'), fun h => absurd h (hd _ hu _ hv)⟩
        · exact ⟨h2 u hu _ hv' _ hv, h2 u hu _ hv _ hv'⟩
      · rw [(b2_fix_rows hτ v).2 hv]

end Gen

section Chain
variable {p q : ℕ}

/-- Blocks are taken from the remaining lines. -/
structure B2Wf (C : BlockSeq p q) : Prop where
  r : ∀ i : Fin C.m, C.rows i ⊆ C.remRows i
  c : ∀ i : Fin C.m, C.cols i ⊆ C.remCols i

variable {C : BlockSeq p q}

theorem b2_mR {k : ℕ} {u : Fin p} : u ∈ C.remRows k ↔ ∀ j : Fin C.m, (j : ℕ) < k → u ∉ C.rows j := by
  simp [BlockSeq.remRows]
theorem b2_mC {k : ℕ} {v : Fin q} : v ∈ C.remCols k ↔ ∀ j : Fin C.m, (j : ℕ) < k → v ∉ C.cols j := by
  simp [BlockSeq.remCols]

theorem b2_remRows_anti {k l : ℕ} (h : k ≤ l) : C.remRows l ⊆ C.remRows k := fun _ hu =>
  b2_mR.2 fun j hj => b2_mR.1 hu j (hj.trans_le h)
theorem b2_remCols_anti {k l : ℕ} (h : k ≤ l) : C.remCols l ⊆ C.remCols k := fun _ hu =>
  b2_mC.2 fun j hj => b2_mC.1 hu j (hj.trans_le h)

theorem b2_remRows_succ (i : Fin C.m) : C.remRows (i + 1) = C.remRows i \ C.rows i := by
  ext u
  rw [Finset.mem_sdiff, b2_mR, b2_mR]
  constructor
  · intro h; exact ⟨fun j hj => h j (by omega), h i (by omega)⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact h1 j h
    · rw [Fin.ext h]; exact h2
theorem b2_remCols_succ (i : Fin C.m) : C.remCols (i + 1) = C.remCols i \ C.cols i := by
  ext u
  rw [Finset.mem_sdiff, b2_mC, b2_mC]
  constructor
  · intro h; exact ⟨fun j hj => h j (by omega), h i (by omega)⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact h1 j h
    · rw [Fin.ext h]; exact h2

theorem b2_notMem_rem_r {j : Fin C.m} {u} (h : u ∈ C.rows j) {k : ℕ} (hk : (j : ℕ) < k) :
    u ∉ C.remRows k := fun h' => b2_mR.1 h' j hk h
theorem b2_notMem_rem_c {j : Fin C.m} {u} (h : u ∈ C.cols j) {k : ℕ} (hk : (j : ℕ) < k) :
    u ∉ C.remCols k := fun h' => b2_mC.1 h' j hk h

/-- A row not remaining at stage `i` lies in an earlier block. -/
theorem b2_row_block {i : ℕ} {u : Fin p} (h : u ∉ C.remRows i) :
    ∃ j : Fin C.m, (j : ℕ) < i ∧ u ∈ C.rows j := by
  rw [b2_mR] at h; push Not at h; exact h
theorem b2_col_block {i : ℕ} {u : Fin q} (h : u ∉ C.remCols i) :
    ∃ j : Fin C.m, (j : ℕ) < i ∧ u ∈ C.cols j := by
  rw [b2_mC] at h; push Not at h; exact h

/-- flipped signs -/
def b2flip (C : BlockSeq p q) : BlockSeq p q := ⟨C.m, C.rows, C.cols, fun i => !C.sign i⟩

namespace B2Wf
variable (hC : B2Wf C)
include hC

theorem r_lt {j k : Fin C.m} (h : j < k) : C.rows k ⊆ C.remRows (j + 1) :=
  (hC.r k).trans (b2_remRows_anti h)
theorem c_lt {j k : Fin C.m} (h : j < k) : C.cols k ⊆ C.remCols (j + 1) :=
  (hC.c k).trans (b2_remCols_anti h)

theorem r_uniq {j k : Fin C.m} {u} (hj : u ∈ C.rows j) (hk : u ∈ C.rows k) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact absurd (hC.r_lt h hk) (b2_notMem_rem_r hj (Nat.lt_succ_self _))
  · exact h
  · exact absurd (hC.r_lt h hj) (b2_notMem_rem_r hk (Nat.lt_succ_self _))
theorem c_uniq {j k : Fin C.m} {u} (hj : u ∈ C.cols j) (hk : u ∈ C.cols k) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact absurd (hC.c_lt h hk) (b2_notMem_rem_c hj (Nat.lt_succ_self _))
  · exact h
  · exact absurd (hC.c_lt h hj) (b2_notMem_rem_c hk (Nat.lt_succ_self _))

/-- The three kinds of fixed cells determined by the block `j`, and the value on the sign `s`. -/
theorem at_uniq {u : Fin p} {v : Fin q} {j k : Fin C.m}
    (hj : (u ∈ C.rows j ∧ v ∈ C.cols j) ∨ (u ∈ C.rows j ∧ v ∈ C.remCols (j + 1)) ∨
      (u ∈ C.remRows (j + 1) ∧ v ∈ C.cols j))
    (hk : (u ∈ C.rows k ∧ v ∈ C.cols k) ∨ (u ∈ C.rows k ∧ v ∈ C.remCols (k + 1)) ∨
      (u ∈ C.remRows (k + 1) ∧ v ∈ C.cols k)) : j = k := by
  have key : ∀ {j k : Fin C.m},
      ((u ∈ C.rows j ∧ v ∈ C.cols j) ∨ (u ∈ C.rows j ∧ v ∈ C.remCols (j + 1)) ∨
      (u ∈ C.remRows (j + 1) ∧ v ∈ C.cols j)) →
      ((u ∈ C.rows k ∧ v ∈ C.cols k) ∨ (u ∈ C.rows k ∧ v ∈ C.remCols (k + 1)) ∨
      (u ∈ C.remRows (k + 1) ∧ v ∈ C.cols k)) → ¬ j < k := by
    intro j k hj hk h
    have hu : u ∈ C.remRows (j + 1) := by
      rcases hk with h' | h' | h'
      · exact hC.r_lt h h'.1
      · exact hC.r_lt h h'.1
      · exact b2_remRows_anti (Nat.succ_le_succ (le_of_lt h)) h'.1
    have hv : v ∈ C.remCols (j + 1) := by
      rcases hk with h' | h' | h'
      · exact hC.c_lt h h'.2
      · exact b2_remCols_anti (Nat.succ_le_succ (le_of_lt h)) h'.2
      · exact hC.c_lt h h'.2
    rcases hj with h' | h' | h'
    · exact b2_notMem_rem_r h'.1 (Nat.lt_succ_self _) hu
    · exact b2_notMem_rem_r h'.1 (Nat.lt_succ_self _) hu
    · exact b2_notMem_rem_c h'.2 (Nat.lt_succ_self _) hv
  exact le_antisymm (not_lt.1 (key hk hj)) (not_lt.1 (key hj hk))

/-- first block meeting a cell -/
theorem first {i : ℕ} {u : Fin p} {v : Fin q} (h : ¬ (u ∈ C.remRows i ∧ v ∈ C.remCols i)) :
    ∃ j : Fin C.m, (j : ℕ) < i ∧ ((u ∈ C.rows j ∧ v ∈ C.cols j) ∨
      (u ∈ C.rows j ∧ v ∈ C.remCols (j + 1)) ∨ (u ∈ C.remRows (j + 1) ∧ v ∈ C.cols j)) := by
  by_cases hu : u ∈ C.remRows i
  · obtain ⟨j, hj, hv⟩ := b2_col_block (fun hv => h ⟨hu, hv⟩)
    exact ⟨j, hj, Or.inr (Or.inr ⟨b2_remRows_anti hj hu, hv⟩)⟩
  obtain ⟨j, hj, hu⟩ := b2_row_block hu
  by_cases hv : v ∈ C.remCols (j + 1)
  · exact ⟨j, hj, Or.inr (Or.inl ⟨hu, hv⟩)⟩
  obtain ⟨k, hk, hv⟩ := b2_col_block hv
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
  · exact ⟨k, h.trans hj, Or.inr (Or.inr ⟨hC.r_lt h hu, hv⟩)⟩
  · rw [Fin.ext h] at hv; exact ⟨j, hj, Or.inl ⟨hu, hv⟩⟩

theorem not_free {i : ℕ} {j : Fin C.m} (hj : (j : ℕ) < i) {u : Fin p} {v : Fin q}
    (h : (u ∈ C.rows j ∧ v ∈ C.cols j) ∨ (u ∈ C.rows j ∧ v ∈ C.remCols (j + 1)) ∨
      (u ∈ C.remRows (j + 1) ∧ v ∈ C.cols j)) : (u, v) ∉ (C.restriction i).free := by
  rintro ⟨h1, h2⟩
  rcases h with h | h | h
  · exact b2_notMem_rem_r h.1 hj h1
  · exact b2_notMem_rem_r h.1 hj h1
  · exact b2_notMem_rem_c h.2 hj h2

theorem bg_diag {i : ℕ} {j : Fin C.m} (hj : (j : ℕ) < i) {u : Fin p} {v : Fin q}
    (hu : u ∈ C.rows j) (hv : v ∈ C.cols j) (s : Bool) :
    (u, v) ∈ (C.restriction i).background s ↔ C.sign j = s := by
  have h1 : (u, v) ∈ C.fixedCells i ↔ C.sign j = true := by
    constructor
    · rintro ⟨k, hk, ⟨hs, h1, h2⟩ | ⟨hs, h⟩⟩
      · rwa [hC.r_uniq hu h1]
      · have := hC.at_uniq (Or.inl ⟨hu, hv⟩) (Or.inr h)
        subst this
        rcases h with h | h
        · exact absurd h.2 (b2_notMem_rem_c hv (Nat.lt_succ_self _))
        · exact absurd h.1 (b2_notMem_rem_r hu (Nat.lt_succ_self _))
    · intro hs; exact ⟨j, hj, Or.inl ⟨hs, hu, hv⟩⟩
  cases s
  · have h2 := hC.not_free hj (Or.inl ⟨hu, hv⟩)
    change ¬ ((u, v) ∈ _ ∨ (u, v) ∈ C.fixedCells i) ↔ _
    rw [h1]; simp [h2]
  · exact h1

theorem bg_cross {i : ℕ} {j : Fin C.m} (hj : (j : ℕ) < i) {u : Fin p} {v : Fin q}
    (h : (u ∈ C.rows j ∧ v ∈ C.remCols (j + 1)) ∨ (u ∈ C.remRows (j + 1) ∧ v ∈ C.cols j))
    (s : Bool) : (u, v) ∈ (C.restriction i).background s ↔ C.sign j ≠ s := by
  have h1 : (u, v) ∈ C.fixedCells i ↔ C.sign j = false := by
    constructor
    · rintro ⟨k, hk, ⟨hs, h1, h2⟩ | ⟨hs, h'⟩⟩
      · have := hC.at_uniq (Or.inr h) (Or.inl ⟨h1, h2⟩)
        subst this
        rcases h with h | h
        · exact absurd h.2 (b2_notMem_rem_c h2 (Nat.lt_succ_self _))
        · exact absurd h.1 (b2_notMem_rem_r h1 (Nat.lt_succ_self _))
      · rwa [hC.at_uniq (Or.inr h) (Or.inr h')]
    · intro hs; exact ⟨j, hj, Or.inr ⟨hs, h⟩⟩
  cases s
  · have h2 := hC.not_free hj (Or.inr h)
    change ¬ ((u, v) ∈ _ ∨ (u, v) ∈ C.fixedCells i) ↔ _
    rw [h1]; simp [h2]
  · change (u, v) ∈ C.fixedCells i ↔ _
    rw [h1]; simp

/-- The completion on the sign `s`: the terminal rectangle filled. -/
theorem bg_compl {i : ℕ} (hi : i ≤ C.m) {c : Fin p × Fin q} (hc : c ∉ (C.restriction i).free)
    (s : Bool) : c ∈ (C.restriction i).background s ↔
      c ∈ (C.restriction C.m).background s ∪ rect (C.remRows C.m) (C.remCols C.m) := by
  obtain ⟨u, v⟩ := c
  obtain ⟨j, hj, h⟩ := hC.first hc
  have hn : (u, v) ∉ rect (C.remRows C.m) (C.remCols C.m) := hC.not_free (i := C.m) j.2 h
  rw [Set.mem_union, or_iff_left hn]
  rcases h with h | h
  · rw [hC.bg_diag hj h.1 h.2, hC.bg_diag j.2 h.1 h.2]
  · rw [hC.bg_cross hj h, hC.bg_cross j.2 h]

/-- values of the completion -/
theorem compl_cross {j : Fin C.m} {u : Fin p} {v : Fin q}
    (h : (u ∈ C.rows j ∧ v ∈ C.remCols (j + 1)) ∨ (u ∈ C.remRows (j + 1) ∧ v ∈ C.cols j))
    (s : Bool) : (u, v) ∈ (C.restriction C.m).background s ∪ rect (C.remRows C.m) (C.remCols C.m) ↔
      C.sign j ≠ s := by
  have hn : (u, v) ∉ rect (C.remRows C.m) (C.remCols C.m) := hC.not_free (i := C.m) j.2 (Or.inr h)
  rw [Set.mem_union, or_iff_left hn, hC.bg_cross j.2 h]

theorem symmetric {g : Set (Fin p × Fin q) → Bool} (hg : IsBipartiteProperty g) (i : ℕ) :
    IsSymmetric g (C.restriction i) (C.remRows i) (C.remCols i) := by
  refine b2_symmetric_of_const hg rfl ?_ ?_
  · intro v hv u hu u' hu' h
    obtain ⟨j, hj, hv⟩ := b2_col_block hv
    have a := (hC.bg_cross hj (Or.inr ⟨b2_remRows_anti hj hu, hv⟩) true).1 h
    exact (hC.bg_cross hj (Or.inr ⟨b2_remRows_anti hj hu', hv⟩) true).2 a
  · intro u hu v hv v' hv' h
    obtain ⟨j, hj, hu⟩ := b2_row_block hu
    have a := (hC.bg_cross hj (Or.inl ⟨hu, b2_remCols_anti hj hv⟩) true).1 h
    exact (hC.bg_cross hj (Or.inl ⟨hu, b2_remCols_anti hj hv'⟩) true).2 a

end B2Wf

theorem b2_split_le {i : ℕ} {A : Finset (Fin p)} {B : Finset (Fin q)} (hA : A ⊆ C.remRows i)
    (hB : B ⊆ C.remCols i) : C.split i A B ≤ (C.restriction i).free := by
  rintro ⟨u, v⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact ⟨hA h1, hB h2⟩
  · exact ⟨(Finset.mem_sdiff.1 h1).1, (Finset.mem_sdiff.1 h2).1⟩

theorem b2_split_compl {i : ℕ} {A : Finset (Fin p)} {B : Finset (Fin q)} :
    (C.restriction i).free \ C.split i A B = C.split i A (C.remCols i \ B) ∩ (C.restriction i).free := by
  ext ⟨u, v⟩
  simp only [BlockSeq.restriction, BlockSeq.split, rect, Set.mem_sdiff, Set.mem_union,
    Set.mem_ofPred_eq, Finset.mem_sdiff, Set.mem_inter_iff]
  tauto

/-- Complementing a split exchanges the two column parts. -/
theorem b2_split_dual {g : Set (Fin p × Fin q) → Bool} {i : ℕ} {A : Finset (Fin p)}
    {B : Finset (Fin q)} (hA : A ⊆ C.remRows i) (hB : B ⊆ C.remCols i) {s : Bool}
    (h : ¬ (C.restriction i).Accepts g s (C.split i A B)) :
    (C.restriction i).Accepts g (!s) (C.split i A (C.remCols i \ B)) := by
  have := (accepts_not (h := g) (b2_split_le hA hB)).2 h
  rwa [b2_split_compl, Set.inter_eq_left.2 (b2_split_le hA Finset.sdiff_subset)] at this

/-- The chain conditions without the stopping rule. -/
structure B2Part (C : BlockSeq p q) (g : Set (Fin p × Fin q) → Bool) : Prop extends B2Wf C where
  height : ∀ i : Fin C.m, (C.rows i).card = blockHeight p q
  le_width : ∀ i : Fin C.m, blockWidth q ≤ (C.cols i).card
  accepts : ∀ i : Fin C.m, (C.restriction i).Accepts g (C.sign i) (C.split i (C.rows i) (C.cols i))
  least : ∀ i : Fin C.m, ∀ s : Bool, ∀ A ⊆ C.remRows i, ∀ B ⊆ C.remCols i,
    A.card = blockHeight p q → blockWidth q ≤ B.card → B.card < (C.cols i).card →
      ¬ (C.restriction i).Accepts g s (C.split i A B)
  continues : ∀ i : Fin C.m, 2 * (q - (C.remCols i).card) < q

theorem b2_part_of_chain {g : Set (Fin p × Fin q) → Bool} (h : C.IsChain g) : B2Part C g :=
  ⟨⟨h.rows_subset, h.cols_subset⟩, h.height, h.le_width, h.accepts, h.least, h.continues⟩

theorem b2_card_rows {g} (h : B2Part C g) (i : ℕ) (hi : i ≤ C.m) :
    (C.remRows i).card + blockHeight p q * i = p := by
  induction i with
  | zero => simp [BlockSeq.remRows]
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := b2_remRows_succ (C := C) ⟨i, hi⟩
    simp only at h2
    have h3 := Finset.card_sdiff_add_card_eq_card (h.r ⟨i, hi⟩)
    rw [h2]
    rw [h.height] at h3
    simp only at h3
    rw [Nat.mul_succ]; omega

theorem b2_card_cols_succ (h : B2Wf C) (i : Fin C.m) :
    (C.remCols (i + 1)).card + (C.cols i).card = (C.remCols i).card := by
  rw [b2_remCols_succ]; exact Finset.card_sdiff_add_card_eq_card (h.c i)

theorem b2_card_cols {g} (h : B2Part C g) (i : ℕ) (hi : i ≤ C.m) :
    (C.remCols i).card + blockWidth q * i ≤ q := by
  induction i with
  | zero => simp [BlockSeq.remCols]
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := b2_card_cols_succ h.toB2Wf ⟨i, hi⟩
    have h3 := h.le_width ⟨i, hi⟩
    simp only at h2
    rw [Nat.mul_succ]; omega

/-- The sum of all widths. -/
theorem b2_sum_cols (h : B2Wf C) (i : ℕ) (hi : i ≤ C.m) :
    (C.remCols i).card + ∑ j ∈ Finset.univ.filter (fun j : Fin C.m => (j : ℕ) < i), (C.cols j).card = q := by
  induction i with
  | zero => simp [BlockSeq.remCols]
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := b2_card_cols_succ h ⟨i, hi⟩
    simp only at h2
    have h3 : (Finset.univ.filter fun j : Fin C.m => (j : ℕ) < i + 1) =
        insert ⟨i, hi⟩ (Finset.univ.filter fun j : Fin C.m => (j : ℕ) < i) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [h3, Finset.sum_insert (by simp)]
    omega

/-- The trace of a set accepted inside the completion is accepted in every restriction whose fixed
cells carry the completion values. -/
theorem b2_trace {g : Set (Fin p × Fin q) → Bool} (hm : Monotone g) {s : Bool}
    {M G : Set (Fin p × Fin q)} (hM : signed g s M = true) (hMG : M ⊆ G)
    {ρ : Restriction (Set (Fin p × Fin q))} (h : ∀ c ∉ ρ.free, c ∈ G → c ∈ ρ.background s) :
    ρ.Accepts g s (M ∩ ρ.free) := by
  refine b2_accepts_of hm hM ?_ Set.inter_subset_right
  intro c hc
  by_cases hf : c ∈ ρ.free
  · exact Or.inr ⟨hc, hf⟩
  · exact Or.inl (h c hf (hMG hc))

theorem b2_exists_fixed {g : Set (Fin p × Fin q) → Bool} (hm : Monotone g)
    (hn : (C.restriction C.m).Nonconstant g) : ∃ M : Bool → Set (Fin p × Fin q),
      ∀ s, C.IsFixedMinterm g s (M s) := by
  have : ∀ s, ∃ M, C.IsFixedMinterm g s M := by
    intro s
    have h1 := ((nonconstant_iff hm s).1 hn).1.2
    obtain ⟨M, hM, hmin⟩ := (Set.toFinite {X | signed g s X = true}).exists_le_minimal h1
    exact ⟨M, hmin, hM⟩
  choose M hM using this
  exact ⟨M, hM⟩

theorem b2_fixed_card {g : Set (Fin p × Fin q) → Bool} {s} {M : Set (Fin p × Fin q)}
    (h : C.IsFixedMinterm g s M) : M.ncard ≤ 3 * R g :=
  minterm_card (R_signed' g s).le h.1

end Chain
end RandAKR.Aux

namespace RandAKR.Aux
open RandAKR

theorem b2_q_le {p q : ℕ} (hpq : p ≤ q) (g : Set (Fin p × Fin q) → Bool)
    (hprop : IsBipartiteProperty g) (hmono : Monotone g) (hnt : IsNontrivial g) :
    (q : ℝ) + 1 ≤ 6 * R g := by
  classical
  have hne : ∃ k, ∃ J : Finset (Fin q), J.card = k ∧ g {c | c.2 ∈ J} = true := by
    refine ⟨_, Finset.univ, rfl, ?_⟩
    obtain ⟨⟨X, hX⟩, -⟩ := hnt
    exact le_antisymm (Bool.le_true _) (hX ▸ hmono (fun c _ => by simp))
  have h := equation_1 hpq g hprop hmono hnt (Nat.find hne)
    ⟨Nat.find_spec hne, fun k hk => Nat.find_min' hne hk⟩
  have h1 : ((max (Nat.find hne) (q - Nat.find hne + 1) : ℕ) : ℝ) ≤ 3 * R g := by exact_mod_cast h.1
  linarith [h.2]

/-- Standing numerical facts. -/
structure B2Num (p q : ℕ) (δ T r a b : ℝ) : Prop where
  p0 : 0 < (p : ℝ)
  q0 : 0 < (q : ℝ)
  pq : (p : ℝ) ≤ q
  r0 : 0 < r
  rr : r * r = q
  T0 : 0 ≤ T
  T1 : T ≤ δ * (p * r)
  r1 : r ≤ 6 * δ * p
  r2 : 1 ≤ 6 * δ * r
  a1 : p ≤ a * r
  a2 : a * r ≤ p + r
  a3 : a ≤ 12 * δ * p
  a4 : a * r ≤ 2 * p
  a0 : 1 ≤ a
  b1 : r ≤ b
  b2 : b ≤ r + 1
  b3 : b ≤ 2 * r
  b4 : b ≤ 12 * δ * p
  b5 : b ≤ 12 * δ * q

theorem b2_num {p q : ℕ} {δ : ℝ} {g : Set (Fin p × Fin q) → Bool} (h : IsLowCostBip δ g)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 12) :
    B2Num p q δ (R g) (Real.sqrt q) (blockHeight p q) (blockWidth q) := by
  have h1 := b2_q_le h.le g h.property h.monotone h.nontrivial
  have h2 := h.cost
  have hT : (0 : ℝ) ≤ R g := Nat.cast_nonneg _
  have hp' : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hq' : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hpq : (p : ℝ) ≤ q := by exact_mod_cast h.le
  have hrr := Real.mul_self_sqrt hq'
  set r := Real.sqrt q with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hp : (0 : ℝ) < p := by
    rcases hp'.lt_or_eq with h | h
    · exact h
    · rw [← h] at h2; simp at h2; rw [h2] at h1; simp at h1; linarith
  have hq : (0 : ℝ) < q := hp.trans_le hpq
  have hr0' : 0 < r := Real.sqrt_pos.2 hq
  have r1 : r ≤ 6 * δ * p := by
    have : r * r ≤ (6 * δ * p) * r := by rw [hrr]; nlinarith
    exact le_of_mul_le_mul_right this hr0'
  have r2 : 1 ≤ 6 * δ * r := by
    have h3 : r * r ≤ 6 * δ * r * (r * r) := by
      calc r * r ≤ (6 * δ * p) * r := by gcongr
        _ ≤ (6 * δ * q) * r := by gcongr
        _ = _ := by rw [← hrr]; ring
    have h4 : 1 * (r * r) ≤ 6 * δ * r * (r * r) := by linarith
    exact le_of_mul_le_mul_right h4 (by positivity)
  have ha := Nat.le_ceil ((p : ℝ) / r)
  have ha' := (Nat.ceil_lt_add_one (a := (p : ℝ) / r) (by positivity)).le
  have hb := Nat.le_ceil r
  have hb' := (Nat.ceil_lt_add_one hr0).le
  change _ ≤ ((blockWidth q : ℕ) : ℝ) at hb
  change ((blockWidth q : ℕ) : ℝ) ≤ _ at hb'
  change _ ≤ ((blockHeight p q : ℕ) : ℝ) at ha
  change ((blockHeight p q : ℕ) : ℝ) ≤ _ at ha'
  have a1 : (p : ℝ) ≤ blockHeight p q * r := by rwa [div_le_iff₀ hr0'] at ha
  have a2 : (blockHeight p q : ℝ) * r ≤ p + r := by
    have := mul_le_mul_of_nonneg_right ha' hr0
    rwa [add_mul, div_mul_cancel₀ _ hr0'.ne', one_mul] at this
  have hrp : r ≤ p := r1.trans (by nlinarith)
  have hr1 : 1 ≤ r := r2.trans (by nlinarith)
  have a4 : (blockHeight p q : ℝ) * r ≤ 2 * p := by linarith
  have a3 : (blockHeight p q : ℝ) ≤ 12 * δ * p := by
    calc (blockHeight p q : ℝ) ≤ blockHeight p q * (6 * δ * r) := le_mul_of_one_le_right (Nat.cast_nonneg _) r2
      _ = 6 * δ * (blockHeight p q * r) := by ring
      _ ≤ 6 * δ * (2 * p) := by gcongr
      _ = _ := by ring
  have b3 : (blockWidth q : ℝ) ≤ 2 * r := by linarith
  have b4 : (blockWidth q : ℝ) ≤ 12 * δ * p := by linarith
  refine ⟨hp, hq, hpq, hr0', hrr, hT, h2, r1, r2, a1, a2, a3, a4, ?_, hb, hb', b3, b4, ?_⟩
  · have : 0 < blockHeight p q := Nat.ceil_pos.2 (by positivity)
    exact_mod_cast this
  · exact b4.trans (by gcongr)

end RandAKR.Aux

namespace RandAKR.Aux
open RandAKR

variable {p q : ℕ} {C : BlockSeq p q} {g : Set (Fin p × Fin q) → Bool} {δ T r : ℝ}

theorem b2_half (N : B2Num p q δ T r (blockHeight p q) (blockWidth q)) (hδ : δ ≤ 1 / 1000)
    {c : ℕ} (hc : 2 * (q - c) < q) : blockWidth q ≤ c / 2 ∧ (q : ℝ) / 5 ≤ (c / 2 : ℕ) := by
  have hr : 160 ≤ r := by have := N.r2; have := N.r0; nlinarith
  have hq : 160 * r ≤ q := by rw [← N.rr]; have := N.r0; gcongr
  have h1 : q < 2 * c := by omega
  have h2 : 2 * (c / 2) + 1 ≥ c := by omega
  have h1' : (q : ℝ) < 2 * c := by exact_mod_cast h1
  have h2' : (2 * ((c / 2 : ℕ) : ℝ) + 1 ≥ c) := by exact_mod_cast h2
  have hb := N.b3
  refine ⟨?_, by linarith⟩
  have : (blockWidth q : ℝ) ≤ (c / 2 : ℕ) := by linarith
  exact_mod_cast this

theorem b2_width_le (h : B2Part C g) (N : B2Num p q δ T r (blockHeight p q) (blockWidth q))
    (hδ : δ ≤ 1 / 1000) (i : Fin C.m) :
    (C.cols i).card ≤ (C.remCols i).card - (C.remCols i).card / 2 := by
  by_contra hc
  have h1 := (b2_half N hδ (h.continues i)).1
  obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq (Nat.div_le_self (C.remCols i).card 2)
  have hs := Finset.card_sdiff_add_card_eq_card hB
  have h2 := h.least i true _ (h.r i) B hB (h.height i) (by omega) (by omega)
  exact h.least i false _ (h.r i) _ Finset.sdiff_subset (h.height i) (by omega) (by omega)
    (b2_split_dual (h.r i) hB h2)

theorem b2_sizes (h : B2Part C g) (N : B2Num p q δ T r (blockHeight p q) (blockWidth q))
    (hδ : δ ≤ 1 / 1000) (i : ℕ) (hi : i ≤ C.m) :
    (p : ℝ) / 3 ≤ (C.remRows i).card ∧ (q : ℝ) / 5 ≤ (C.remCols i).card := by
  have hp := N.p0
  cases i with
  | zero =>
    have h1 := b2_card_rows h 0 hi
    have h2 : (C.remCols 0).card = q := by simp [BlockSeq.remCols]
    simp only [mul_zero, add_zero] at h1
    rw [h1, h2]; have := N.q0; constructor <;> linarith
  | succ k =>
    have hk := h.continues ⟨k, hi⟩
    simp only at hk
    constructor
    · have h1 := b2_card_rows h (k + 1) hi
      have h2 := b2_card_cols h k (by omega)
      have h3 : 2 * (blockWidth q * k) < q := by omega
      have h1' : ((C.remRows (k + 1)).card : ℝ) + blockHeight p q * (k + 1) = p := by exact_mod_cast h1
      have h3' : 2 * ((blockWidth q : ℝ) * k) < q := by exact_mod_cast h3
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have h4 : (k : ℝ) ≤ r / 2 := by
        have : r * (2 * k) ≤ r * r := by rw [N.rr]; nlinarith [N.b1]
        have := le_of_mul_le_mul_left this N.r0
        linarith
      have h5 : (blockHeight p q : ℝ) * k ≤ (p + r) / 2 := by
        have := mul_le_mul_of_nonneg_left h4 (zero_le_one.trans N.a0)
        linarith [N.a2]
      have := N.a3; have := N.r1
      nlinarith
    · have h1 := b2_card_cols_succ h.toB2Wf ⟨k, hi⟩
      have h2 := b2_width_le h N hδ ⟨k, hi⟩
      simp only at h1 h2
      have h3 := (b2_half N hδ hk).2
      refine h3.trans ?_
      exact_mod_cast (by omega)

theorem b2_empty_rejects (hm : Monotone g) {s : Bool} {i : Fin C.m} (hC : B2Wf C)
    (h13 : ∀ P, (C.restriction i).Accepts g s P →
      ¬ (blockHeight p q ≤ {u | u ∈ C.remRows i ∧ ∀ v, (u, v) ∉ P}.ncard ∧
        blockWidth q ≤ {v | v ∈ C.remCols i ∧ ∀ u, (u, v) ∉ P}.ncard))
    (hr : blockHeight p q ≤ (C.remRows (i + 1)).card) (hc : blockWidth q ≤ (C.remCols (i + 1)).card)
    (hs : C.sign i = s) : ¬ (C.restriction (i + 1)).Accepts g s ⊥ := by
  intro h
  have h1 : (C.restriction i).Accepts g s (rect (C.rows i) (C.cols i)) := by
    refine b2_accepts_of hm h.2 ?_ (fun c hcc => ⟨hC.r i hcc.1, hC.c i hcc.2⟩)
    rintro ⟨u, v⟩ (hb | hb)
    swap
    · exact hb.elim
    by_cases hf : (u, v) ∈ (C.restriction i).free
    · right
      have hnf : (u, v) ∉ (C.restriction (i + 1)).free := fun h' =>
        Set.disjoint_left.mp (disj_bg _ s) h' hb
      obtain ⟨j, hj, hat⟩ := hC.first hnf
      have hji : j = i := by
        by_contra hne
        exact hC.not_free (i := i) (j := j) (by
          have : (j : ℕ) ≠ i := fun h => hne (Fin.ext h)
          omega) hat hf
      subst hji
      rcases hat with hat | hat
      · exact hat
      · exact absurd hs ((hC.bg_cross hj hat s).1 hb)
    · left
      obtain ⟨j, hj, hat⟩ := hC.first hf
      rcases hat with hat | hat
      · exact (hC.bg_diag hj hat.1 hat.2 s).2 ((hC.bg_diag (Nat.lt_succ_of_lt hj) hat.1 hat.2 s).1 hb)
      · exact (hC.bg_cross hj hat s).2 ((hC.bg_cross (Nat.lt_succ_of_lt hj) hat s).1 hb)
  refine h13 _ h1 ⟨hr.trans ?_, hc.trans ?_⟩
  · rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun u hu => ⟨b2_remRows_anti (Nat.le_succ _) hu, fun v h' => ?_⟩) (Set.toFinite _)
    exact b2_notMem_rem_r h'.1 (Nat.lt_succ_self _) hu
  · rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun u hu => ⟨b2_remCols_anti (Nat.le_succ _) hu, fun v h' => ?_⟩) (Set.toFinite _)
    exact b2_notMem_rem_c h'.2 (Nat.lt_succ_self _) hu

theorem b2_full_accepts (hm : Monotone g) {s : Bool} {i : Fin C.m} (hC : B2Wf C)
    (ha : (C.restriction i).Accepts g (C.sign i) (C.split i (C.rows i) (C.cols i)))
    (hs : C.sign i = s) : (C.restriction (i + 1)).Accepts g s (C.restriction (i + 1)).free := by
  subst hs
  refine b2_accepts_of hm ha.2 ?_ le_rfl
  rintro ⟨u, v⟩ hc
  by_cases hf : (u, v) ∈ (C.restriction (i + 1)).free
  · exact Or.inr hf
  left
  obtain ⟨j, hj, hat⟩ := hC.first hf
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | hj'
  · have hnf := hC.not_free hj' hat
    have hb : (u, v) ∈ (C.restriction i).background (C.sign i) :=
      hc.resolve_right fun h => hnf (b2_split_le (hC.r i) (hC.c i) h)
    rcases hat with hat | hat
    · exact (hC.bg_diag hj hat.1 hat.2 _).2 ((hC.bg_diag hj' hat.1 hat.2 _).1 hb)
    · exact (hC.bg_cross hj hat _).2 ((hC.bg_cross hj' hat _).1 hb)
  · have hji : j = i := Fin.ext hj'
    subst hji
    rcases hat with hat | hat
    · exact (hC.bg_diag hj hat.1 hat.2 _).2 rfl
    · exfalso
      have hfree : (u, v) ∈ (C.restriction j).free := by
        rcases hat with hat | hat
        · exact ⟨hC.r j hat.1, b2_remCols_anti (Nat.le_succ _) hat.2⟩
        · exact ⟨b2_remRows_anti (Nat.le_succ _) hat.1, hC.c j hat.2⟩
      have hb : (u, v) ∈ C.split j (C.rows j) (C.cols j) := hc.resolve_left fun h =>
        Set.disjoint_left.mp (disj_bg _ _) hfree h
      rcases hat with hat | hat <;> rcases hb with hb | hb
      · exact b2_notMem_rem_c hb.2 (Nat.lt_succ_self _) hat.2
      · exact (Finset.mem_sdiff.1 hb.1).2 hat.1
      · exact b2_notMem_rem_r hb.1 (Nat.lt_succ_self _) hat.1
      · exact (Finset.mem_sdiff.1 hb.2).2 hat.2

/-- The conclusion of Lemma 13 used here. -/
def B2L13 (p q : ℕ) (g : Set (Fin p × Fin q) → Bool) : Prop :=
  ∀ (ρ : Restriction (Set (Fin p × Fin q))) (A : Finset (Fin p)) (B : Finset (Fin q)),
    IsSymmetric g ρ A B → (1 / 5 : ℝ) * p ≤ A.card → (1 / 5 : ℝ) * q ≤ B.card → ρ.Nonconstant g →
    ∀ s : Bool, ∀ P, ρ.Accepts g s P →
      ¬ (blockHeight p q ≤ {u | u ∈ A ∧ ∀ v, (u, v) ∉ P}.ncard ∧
        blockWidth q ≤ {v | v ∈ B ∧ ∀ u, (u, v) ∉ P}.ncard)

theorem b2_small (N : B2Num p q δ T r (blockHeight p q) (blockWidth q)) (hδ : δ ≤ 1 / 1000)
    {x y : ℕ} (hx : (p : ℝ) / 3 ≤ x) (hy : (q : ℝ) / 5 ≤ y) :
    blockHeight p q ≤ x ∧ blockWidth q ≤ y := by
  have := N.a3; have := N.b5; have := N.p0; have := N.q0
  constructor
  · have : (blockHeight p q : ℝ) ≤ x := by nlinarith
    exact_mod_cast this
  · have : (blockWidth q : ℝ) ≤ y := by nlinarith
    exact_mod_cast this

theorem b2_nonconst (hm : Monotone g) (hg : IsBipartiteProperty g) (hnt : IsNontrivial g)
    (h : B2Part C g) (N : B2Num p q δ T r (blockHeight p q) (blockWidth q))
    (hδ : δ ≤ 1 / 1000) (h13 : B2L13 p q g) (i : ℕ) (hi : i ≤ C.m) :
    (C.restriction i).Nonconstant g := by
  induction i with
  | zero =>
    have h1 : (C.restriction 0).free = Set.univ := by
      ext ⟨u, v⟩
      simp [BlockSeq.restriction, rect, BlockSeq.remRows, BlockSeq.remCols]
    have h2 : (C.restriction 0).fixed = (⊥ : Set _) := by
      ext ⟨u, v⟩
      simp [BlockSeq.restriction, BlockSeq.fixedCells]
    obtain ⟨⟨X, hX⟩, Y, hY⟩ := hnt
    unfold Restriction.Nonconstant
    rw [h1, h2]
    exact ⟨⟨X, Set.subset_univ _, by rwa [bot_sup_eq]⟩, Y, Set.subset_univ _, by rwa [bot_sup_eq]⟩
  | succ k ih =>
    have hk := ih (by omega)
    have s1 := b2_sizes h N hδ k (by omega)
    have s2 := b2_sizes h N hδ (k + 1) hi
    have s3 := b2_small N hδ s2.1 s2.2
    have hp := N.p0
    refine (nonconstant_iff hm (C.sign ⟨k, hi⟩)).2 ⟨?_, ?_⟩
    · exact b2_full_accepts (i := ⟨k, hi⟩) hm h.toB2Wf (h.accepts ⟨k, hi⟩) rfl
    · refine b2_empty_rejects (i := ⟨k, hi⟩) hm h.toB2Wf ?_ s3.1 s3.2 rfl
      exact h13 _ _ _ (h.toB2Wf.symmetric hg k) (by linarith) (by linarith) hk _

/-! ### Extending a partial chain -/

/-- Append one block. -/
def b2ext (C : BlockSeq p q) (A : Finset (Fin p)) (B : Finset (Fin q)) (s : Bool) : BlockSeq p q where
  m := C.m + 1
  rows i := if h : (i : ℕ) < C.m then C.rows ⟨i, h⟩ else A
  cols i := if h : (i : ℕ) < C.m then C.cols ⟨i, h⟩ else B
  sign i := if h : (i : ℕ) < C.m then C.sign ⟨i, h⟩ else s

section Ext
variable {A : Finset (Fin p)} {B : Finset (Fin q)} {s : Bool}

theorem b2ext_remRows {i : ℕ} (hi : i ≤ C.m) : (b2ext C A B s).remRows i = C.remRows i := by
  ext u; rw [b2_mR, b2_mR]
  constructor
  · intro h j hj
    have := h ⟨j, Nat.lt_succ_of_lt j.2⟩ hj
    simpa [b2ext, j.2] using this
  · intro h j hj
    have hj' : (j : ℕ) < C.m := by omega
    simpa [b2ext, hj'] using h ⟨j, hj'⟩ hj

theorem b2ext_remCols {i : ℕ} (hi : i ≤ C.m) : (b2ext C A B s).remCols i = C.remCols i := by
  ext u; rw [b2_mC, b2_mC]
  constructor
  · intro h j hj
    have := h ⟨j, Nat.lt_succ_of_lt j.2⟩ hj
    simpa [b2ext, j.2] using this
  · intro h j hj
    have hj' : (j : ℕ) < C.m := by omega
    simpa [b2ext, hj'] using h ⟨j, hj'⟩ hj

theorem b2ext_restriction {i : ℕ} (hi : i ≤ C.m) :
    (b2ext C A B s).restriction i = C.restriction i := by
  apply b2_restriction_eq
  · change rect _ _ = rect _ _
    rw [b2ext_remRows hi, b2ext_remCols hi]
  · ext ⟨u, v⟩
    constructor
    · rintro ⟨j, hj, h⟩
      have hj' : (j : ℕ) < C.m := by omega
      refine ⟨⟨j, hj'⟩, hj, ?_⟩
      rw [b2ext_remRows (by omega), b2ext_remCols (by omega)] at h
      simpa [b2ext, hj'] using h
    · rintro ⟨j, hj, h⟩
      refine ⟨⟨j, Nat.lt_succ_of_lt j.2⟩, hj, ?_⟩
      rw [b2ext_remRows (Nat.succ_le_of_lt j.2), b2ext_remCols (Nat.succ_le_of_lt j.2)]
      simpa [b2ext, j.2] using h

theorem b2ext_split {i : ℕ} (hi : i ≤ C.m) (A' : Finset (Fin p)) (B' : Finset (Fin q)) :
    (b2ext C A B s).split i A' B' = C.split i A' B' := by
  unfold BlockSeq.split; rw [b2ext_remRows hi, b2ext_remCols hi]

theorem b2ext_part (h : B2Part C g) (hA : A ⊆ C.remRows C.m) (hB : B ⊆ C.remCols C.m)
    (hAc : A.card = blockHeight p q) (hBc : blockWidth q ≤ B.card)
    (ha : (C.restriction C.m).Accepts g s (C.split C.m A B))
    (hl : ∀ s : Bool, ∀ A ⊆ C.remRows C.m, ∀ B' ⊆ C.remCols C.m, A.card = blockHeight p q →
      blockWidth q ≤ B'.card → B'.card < B.card → ¬ (C.restriction C.m).Accepts g s (C.split C.m A B'))
    (hc : 2 * (q - (C.remCols C.m).card) < q) : B2Part (b2ext C A B s) g := by
  have key : ∀ i : Fin (C.m + 1), (∃ h : (i : ℕ) < C.m, (b2ext C A B s).rows i = C.rows ⟨i, h⟩ ∧
      (b2ext C A B s).cols i = C.cols ⟨i, h⟩ ∧ (b2ext C A B s).sign i = C.sign ⟨i, h⟩) ∨
      ((i : ℕ) = C.m ∧ (b2ext C A B s).rows i = A ∧ (b2ext C A B s).cols i = B ∧
        (b2ext C A B s).sign i = s) := by
    intro i
    by_cases h : (i : ℕ) < C.m
    · exact Or.inl ⟨h, by simp [b2ext, h]⟩
    · exact Or.inr ⟨by omega, by simp [b2ext, h]⟩
  have hle : ∀ i : Fin (C.m + 1), (i : ℕ) ≤ C.m := fun i => Nat.lt_succ_iff.1 i.2
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [b2ext_remRows (hle i)]
    rcases key i with ⟨hi, e1, e2, e3⟩ | ⟨hi, e1, e2, e3⟩
    · rw [e1]; exact h.r _
    · rw [e1, hi]; exact hA
  · rw [b2ext_remCols (hle i)]
    rcases key i with ⟨hi, e1, e2, e3⟩ | ⟨hi, e1, e2, e3⟩
    · rw [e2]; exact h.c _
    · rw [e2, hi]; exact hB
  · rcases key i with ⟨hi, e1, e2, e3⟩ | ⟨hi, e1, e2, e3⟩
    · rw [e1]; exact h.height _
    · rw [e1]; exact hAc
  · rcases key i with ⟨hi, e1, e2, e3⟩ | ⟨hi, e1, e2, e3⟩
    · rw [e2]; exact h.le_width _
    · rw [e2]; exact hBc
  · rw [b2ext_restriction (hle i), b2ext_split (hle i)]
    rcases key i with ⟨hi, e1, e2, e3⟩ | ⟨hi, e1, e2, e3⟩
    · rw [e1, e2, e3]; exact h.accepts ⟨i, hi⟩
    · rw [e1, e2, e3, hi]; exact ha
  · rw [b2ext_restriction (hle i), b2ext_remRows (hle i), b2ext_remCols (hle i)]
    intro s' A' hA' B' hB' h1 h2 h3
    rw [b2ext_split (hle i)]
    rcases key i with ⟨hi, e1, e2, e3⟩ | ⟨hi, e1, e2, e3⟩
    · rw [e2] at h3; exact h.least ⟨i, hi⟩ s' A' hA' B' hB' h1 h2 h3
    · rw [e2] at h3; rw [hi] at hA' hB' ⊢; exact hl s' A' hA' B' hB' h1 h2 h3
  · rw [b2ext_remCols (hle i)]
    rcases key i with ⟨hi, e1, e2, e3⟩ | ⟨hi, e1, e2, e3⟩
    · exact h.continues ⟨i, hi⟩
    · rw [hi]; exact hc

end Ext

theorem b2_extend (h : B2Part C g) (N : B2Num p q δ T r (blockHeight p q) (blockWidth q))
    (hδ : δ ≤ 1 / 1000) (hc : 2 * (q - (C.remCols C.m).card) < q) :
    ∃ C' : BlockSeq p q, C'.m = C.m + 1 ∧ B2Part C' g := by
  classical
  have h1 := (b2_half N hδ hc).1
  have s1 := b2_sizes h N hδ C.m le_rfl
  have s2 := b2_small N hδ s1.1 s1.2
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq s2.1
  obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq (Nat.div_le_self (C.remCols C.m).card 2)
  have hs := Finset.card_sdiff_add_card_eq_card hB
  have hex : ∃ w, ∃ s : Bool, ∃ A ⊆ C.remRows C.m, ∃ B ⊆ C.remCols C.m, A.card = blockHeight p q ∧
      blockWidth q ≤ B.card ∧ B.card = w ∧ (C.restriction C.m).Accepts g s (C.split C.m A B) := by
    by_cases ha : (C.restriction C.m).Accepts g true (C.split C.m A B)
    · exact ⟨_, true, A, hA, B, hB, hAc, by omega, rfl, ha⟩
    · exact ⟨_, false, A, hA, _, Finset.sdiff_subset, hAc, by omega, rfl, b2_split_dual hA hB ha⟩
  obtain ⟨s, A, hA, B, hB, h2, h3, h4, h5⟩ := Nat.find_spec hex
  refine ⟨b2ext C A B s, rfl, b2ext_part h hA hB h2 h3 h5 ?_ hc⟩
  intro s' A' hA' B' hB' k1 k2 k3 k4
  exact Nat.find_min hex (h4 ▸ k3) ⟨s', A', hA', B', hB', k1, k2, rfl, k4⟩

theorem b2_exists_chain (N : B2Num p q δ T r (blockHeight p q) (blockWidth q))
    (hδ : δ ≤ 1 / 1000) : ∃ C : BlockSeq p q, C.IsChain g := by
  by_contra hno
  have : ∀ k, ∃ C : BlockSeq p q, C.m = k ∧ B2Part C g := by
    intro k
    induction k with
    | zero => exact ⟨⟨0, Fin.elim0, Fin.elim0, Fin.elim0⟩, rfl,
        ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
          fun i => i.elim0, fun i => i.elim0⟩⟩
    | succ k ih =>
      obtain ⟨C, rfl, hC⟩ := ih
      by_cases hc : 2 * (q - (C.remCols C.m).card) < q
      · exact b2_extend hC N hδ hc
      · exact (hno ⟨C, hC.r, hC.c, hC.height, hC.le_width, hC.accepts, hC.least, hC.continues,
          not_lt.1 hc⟩).elim
  obtain ⟨C, hm, hC⟩ := this (q + 1)
  have h1 := b2_card_cols hC C.m le_rfl
  have hb : 0 < blockWidth q := by
    have : (0 : ℝ) < blockWidth q := N.r0.trans_le N.b1
    exact_mod_cast this
  have := Nat.mul_le_mul_right (q + 1) hb
  rw [hm] at h1
  omega

end RandAKR.Aux

namespace RandAKR.Aux
open RandAKR

/-- Fibres of a set over a finite set of values. -/
theorem b2_fiber_sum {α β : Type} [Finite α] (M : Set α) (f : α → β) (Y : Finset β) :
    ∑ y ∈ Y, {c ∈ M | f c = y}.ncard ≤ M.ncard := by
  classical
  have := Fintype.ofFinite α
  have h : ∀ y, {c ∈ M | f c = y}.ncard = (M.toFinset.filter fun c => f c = y).card := by
    intro y; rw [← Set.ncard_coe_finset]; congr 1; ext c; simp
  simp only [h]
  rw [Set.ncard_eq_toFinset_card' M, ← Finset.card_biUnion]
  · exact Finset.card_le_card fun c hc => by
      obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.1 hc
      exact (Finset.mem_filter.1 hy).1
  · intro y _ y' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)

/-- Disjoint index sets: `∑ i, #{c ∈ M : f c ∈ S i} ≤ #M`. -/
theorem b2_disj_sum {α β ι : Type} [Finite α] [Fintype ι] (M : Set α) (f : α → β)
    (S : ι → Finset β) (hS : ∀ i j x, x ∈ S i → x ∈ S j → i = j) :
    ∑ i, {c ∈ M | f c ∈ S i}.ncard ≤ M.ncard := by
  classical
  have := Fintype.ofFinite α
  have h : ∀ i, {c ∈ M | f c ∈ S i}.ncard = (M.toFinset.filter fun c => f c ∈ S i).card := by
    intro y; rw [← Set.ncard_coe_finset]; congr 1; ext c; simp
  simp only [h]
  rw [Set.ncard_eq_toFinset_card' M, ← Finset.card_biUnion]
  · exact Finset.card_le_card fun c hc => by
      obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.1 hc
      exact (Finset.mem_filter.1 hy).1
  · intro y _ y' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    exact hne (hS _ _ _ (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2)

/-- Markov: many elements of `E` have small weight. -/
theorem b2_markov {α : Type} (E : Finset α) (w : α → ℝ) (hw0 : ∀ x ∈ E, 0 ≤ w x) {W N : ℝ}
    (hW : ∑ x ∈ E, w x ≤ W) (hN0 : 0 < N) (hN : N ≤ E.card) (k : ℕ) (hk : 2 * (k : ℝ) ≤ N) :
    ∃ Y ⊆ E, Y.card = k ∧ ∀ y ∈ Y, w y ≤ 2 * W / N := by
  classical
  have h1 : k ≤ (E.filter fun x => w x ≤ 2 * W / N).card := by
    by_contra hc
    push Not at hc
    have h2 := Finset.card_filter_add_card_filter_not (s := E) fun x => w x ≤ 2 * W / N
    have h3 : (E.filter fun x => ¬ w x ≤ 2 * W / N).card • (2 * W / N) ≤ W := by
      refine (Finset.card_nsmul_le_sum _ w _ fun x hx => ?_).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun x hx _ => hw0 x hx).trans hW)
      exact (not_le.1 (Finset.mem_filter.1 hx).2).le
    have hc' : ((E.filter fun x => w x ≤ 2 * W / N).card : ℝ) < k := by exact_mod_cast hc
    have h2' : ((E.filter fun x => w x ≤ 2 * W / N).card : ℝ) +
        (E.filter fun x => ¬ w x ≤ 2 * W / N).card = E.card := by exact_mod_cast h2
    have h4 : N / 2 < (E.filter fun x => ¬ w x ≤ 2 * W / N).card := by linarith
    have hW0 : 0 ≤ W := (Finset.sum_nonneg hw0).trans hW
    rcases hW0.lt_or_eq with hW0 | hW0
    · rw [nsmul_eq_mul] at h3
      have : N / 2 * (2 * W / N) < (E.filter fun x => ¬ w x ≤ 2 * W / N).card * (2 * W / N) := by
        gcongr
      have e : N / 2 * (2 * W / N) = W := by field_simp
      linarith
    · have hemp : (E.filter fun x => ¬ w x ≤ 2 * W / N) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx
        rw [not_not, ← hW0, mul_zero, zero_div, hW0]
        exact (Finset.single_le_sum hw0 hx).trans hW
      rw [hemp] at h4; simp at h4; linarith
  obtain ⟨Y, hY, hYc⟩ := Finset.exists_subset_card_eq h1
  exact ⟨Y, hY.trans (Finset.filter_subset _ _), hYc, fun y hy => (Finset.mem_filter.1 (hY hy)).2⟩

section Count
open Classical
variable {p q : ℕ} {C : BlockSeq p q} {g : Set (Fin p × Fin q) → Bool} {δ T r : ℝ}

theorem b2_std_count (h : C.IsChain g) (N : B2Num p q δ T r (blockHeight p q) (blockWidth q))
    (hw : (∑ i with blockWidth q < (C.cols i).card, ((C.cols i).card : ℝ)) ≤ 1 / 8 * q) :
    3 * r / 16 ≤ (Finset.univ.filter fun i => C.IsStandard i).card := by
  have h1 := b2_sum_cols (b2_part_of_chain h).toB2Wf C.m le_rfl
  rw [Finset.filter_true_of_mem (fun j _ => j.2)] at h1
  have h2 := h.stops
  have h3 : q ≤ 2 * ∑ j : Fin C.m, (C.cols j).card := by omega
  have h3' : (q : ℝ) ≤ 2 * ∑ j : Fin C.m, ((C.cols j).card : ℝ) := by exact_mod_cast h3
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => blockWidth q < (C.cols i).card)] at h3'
  have h4 : (Finset.univ.filter fun i : Fin C.m => ¬ blockWidth q < (C.cols i).card) =
      Finset.univ.filter fun i => C.IsStandard i := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hh => le_antisymm (not_lt.1 hh) (h.le_width i), fun hh => not_lt.2 (le_of_eq hh)⟩
  have h6 : ∑ i ∈ Finset.univ.filter (fun i => C.IsStandard i), ((C.cols i).card : ℝ) =
      (Finset.univ.filter fun i => C.IsStandard i).card * (blockWidth q : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : (C.cols i).card = blockWidth q := (Finset.mem_filter.1 hi).2
    rw [this]
  rw [h4, h6] at h3'
  have hb := N.b3
  set K := (Finset.univ.filter fun i => C.IsStandard i).card
  have hK : (K : ℝ) * blockWidth q ≤ K * (2 * r) := by gcongr
  have h5 : 3 * r / 16 * (4 * r) ≤ K * (4 * r) := by
    have := N.rr
    nlinarith
  exact le_of_mul_le_mul_right h5 (by have := N.r0; linarith)

theorem b2_std_after (i₀ : Fin C.m) (h : C.InFirstHalf i₀) :
    ((Finset.univ.filter fun i => C.IsStandard i).card : ℝ) / 2 ≤
      (Finset.univ.filter fun i => C.IsStandard i ∧ i₀ ≤ i).card := by
  have h2 := h.2
  rw [show {j | C.IsStandard j ∧ j ≤ i₀} =
    ((Finset.univ.filter fun j => C.IsStandard j ∧ j ≤ i₀ : Finset (Fin C.m)) : Set (Fin C.m)) by
      ext; simp, show {j | C.IsStandard j} =
    ((Finset.univ.filter fun j => C.IsStandard j : Finset (Fin C.m)) : Set (Fin C.m)) by
      ext; simp, Set.ncard_coe_finset, Set.ncard_coe_finset] at h2
  have h3 : (Finset.univ.filter fun i => C.IsStandard i).card ≤
      (Finset.univ.filter fun j => C.IsStandard j ∧ j ≤ i₀).card +
      (Finset.univ.filter fun i => C.IsStandard i ∧ i₀ ≤ i).card := by
    refine le_trans (Finset.card_le_card fun i hi => ?_) (Finset.card_union_le _ _)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases le_total i i₀ with h | h
    · exact Or.inl ⟨hi, h⟩
    · exact Or.inr ⟨hi, h⟩
  have h4 : (Finset.univ.filter fun i => C.IsStandard i).card ≤
      2 * (Finset.univ.filter fun i => C.IsStandard i ∧ i₀ ≤ i).card := by omega
  have : ((Finset.univ.filter fun i => C.IsStandard i).card : ℝ) ≤
      2 * (Finset.univ.filter fun i => C.IsStandard i ∧ i₀ ≤ i).card := by exact_mod_cast h4
  linarith

/-- At least `(K-1)/2` of the `K` standard blocks are in the first half. -/
theorem b2_first_half_count :
    (Finset.univ.filter fun i => C.IsStandard i).card ≤
      2 * (Finset.univ.filter fun i => C.InFirstHalf i).card + 1 := by
  set St := Finset.univ.filter fun i : Fin C.m => C.IsStandard i with hSt
  set F := Finset.univ.filter fun i : Fin C.m => C.InFirstHalf i with hF
  let rk : Fin C.m → ℕ := fun i => (St.filter fun j => j ≤ i).card
  have hrk : ∀ i, {j | C.IsStandard j ∧ j ≤ i}.ncard = rk i := by
    intro i; change _ = (St.filter _).card
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp [hSt]
  have hall : {j | C.IsStandard j}.ncard = St.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp [hSt]
  have hmono : ∀ i ∈ St, ∀ j ∈ St, i < j → rk i < rk j := by
    intro i hi j hj hij
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun k hk => ?_).2 ⟨j, ?_, ?_⟩)
    · rw [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.trans hij.le⟩
    · exact Finset.mem_filter.2 ⟨hj, le_rfl⟩
    · intro h; exact absurd (Finset.mem_filter.1 h).2 (not_le.2 hij)
  have hinj : Set.InjOn rk St := by
    intro i hi j hj h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact absurd h (hmono i hi j hj h').ne
    · exact h'
    · exact absurd h (hmono j hj i hi h').ne'
  -- the standard blocks outside the first half have rank in `(K/2, K]`
  have h1 : (St.filter fun i => ¬ C.InFirstHalf i).card ≤ (Finset.Ioc (St.card / 2) St.card).card := by
    refine Finset.card_le_card_of_injOn rk (fun i hi => ?_) (hinj.mono (by
      intro x hx; exact (Finset.mem_filter.1 hx).1))
    have hi' := Finset.mem_filter.1 hi
    have h2 : ¬ 2 * rk i ≤ St.card := by
      intro h
      exact hi'.2 ⟨(Finset.mem_filter.1 hi'.1).2, by rw [hrk, hall]; exact h⟩
    have h3 : rk i ≤ St.card := Finset.card_le_card (Finset.filter_subset _ _)
    simp only [Finset.coe_Ioc, Set.mem_Ioc]
    omega
  rw [Nat.card_Ioc] at h1
  have h2 := Finset.card_filter_add_card_filter_not (s := St) fun i => C.InFirstHalf i
  have h3 : (St.filter fun i => C.InFirstHalf i) ⊆ F := fun i hi =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩
  have := Finset.card_le_card h3
  omega

theorem b2_sum_incidences (h : B2Wf C) {M : Bool → Set (Fin p × Fin q)} {t : ℕ}
    (hM : ∀ s, (M s).ncard ≤ 3 * t) : ∑ i, C.incidences M i ≤ 12 * t := by
  have h1 : ∀ s, ∑ i, {c ∈ M s | c.1 ∈ C.rows i ∨ c.2 ∈ C.cols i}.ncard ≤ 6 * t := by
    intro s
    have a := b2_disj_sum (M s) Prod.fst C.rows (fun i j x h1 h2 => h.r_uniq h1 h2)
    have b := b2_disj_sum (M s) Prod.snd C.cols (fun i j x h1 h2 => h.c_uniq h1 h2)
    have c : ∑ i, {c ∈ M s | c.1 ∈ C.rows i ∨ c.2 ∈ C.cols i}.ncard ≤
        ∑ i, ({c ∈ M s | c.1 ∈ C.rows i}.ncard + {c ∈ M s | c.2 ∈ C.cols i}.ncard) := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (Set.ncard_union_le _ _)
      rintro c ⟨hc, h | h⟩
      · exact Or.inl ⟨hc, h⟩
      · exact Or.inr ⟨hc, h⟩
    rw [Finset.sum_add_distrib] at c
    have := hM s
    omega
  unfold BlockSeq.incidences
  rw [Finset.sum_comm, Fintype.sum_bool]
  have := h1 true; have := h1 false
  omega

/-- The block minimizing the incidences over the first half: few incidences. -/
theorem b2_min_incidences (h : C.IsChain g)
    (N : B2Num p q δ (R g) r (blockHeight p q) (blockWidth q)) (hδ : δ ≤ 1 / 1000)
    (hw : (∑ i with blockWidth q < (C.cols i).card, ((C.cols i).card : ℝ)) ≤ 1 / 8 * q)
    {M : Bool → Set (Fin p × Fin q)} (hM : ∀ s, C.IsFixedMinterm g s (M s)) :
    (∃ i, C.InFirstHalf i) ∧ ∀ i₀, C.InFirstHalf i₀ →
      (∀ i, C.InFirstHalf i → C.incidences M i₀ ≤ C.incidences M i) →
      (C.incidences M i₀ : ℝ) ≤ 192 * δ * p := by
  have h1 := b2_std_count h N hw
  have h2 := b2_first_half_count (C := C)
  have h3 := b2_sum_incidences (b2_part_of_chain h).toB2Wf (M := M) (t := R g)
    fun s => b2_fixed_card (hM s)
  have hr : 160 ≤ r := by have := N.r2; have := N.r0; nlinarith
  set F := Finset.univ.filter fun i : Fin C.m => C.InFirstHalf i with hF
  have h2' : ((Finset.univ.filter fun i => C.IsStandard i).card : ℝ) ≤ 2 * F.card + 1 := by
    exact_mod_cast h2
  have h4 : r / 16 ≤ F.card := by linarith
  constructor
  · have : F.Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < F.card := by linarith
      exact_mod_cast this
    obtain ⟨i, hi⟩ := this
    exact ⟨i, (Finset.mem_filter.1 hi).2⟩
  · intro i₀ _ hmin
    have h5 : F.card • C.incidences M i₀ ≤ 12 * R g := by
      refine (Finset.card_nsmul_le_sum F _ _ fun i hi => hmin i (Finset.mem_filter.1 hi).2).trans
        ((Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans h3)
    have h5' : (F.card : ℝ) * C.incidences M i₀ ≤ 12 * R g := by
      rw [smul_eq_mul] at h5; exact_mod_cast h5
    have h6 : r / 16 * C.incidences M i₀ ≤ F.card * C.incidences M i₀ := by gcongr
    have h7 := N.T1
    have h8 : r * (C.incidences M i₀ : ℝ) ≤ r * (192 * δ * p) := by nlinarith
    exact le_of_mul_le_mul_left h8 N.r0

end Count

end RandAKR.Aux

namespace RandAKR.Aux
open RandAKR

theorem b2_bool {a b : Bool} (h : a ≠ b) : a = !b := by revert a b; decide

theorem b2_rowdeg {p q : ℕ} (P M : Set (Fin p × Fin q)) (h : P ⊆ M) (u : Fin p) :
    {v | (u, v) ∈ P}.ncard ≤ {c ∈ M | c.1 = u}.ncard := by
  rw [← Set.ncard_image_of_injective _ (f := fun v => (u, v)) (fun a b h => (Prod.ext_iff.1 h).2)]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨v, hv, rfl⟩; exact ⟨h hv, rfl⟩

theorem b2_coldeg {p q : ℕ} (P M : Set (Fin p × Fin q)) (h : P ⊆ M) (v : Fin q) :
    {u | (u, v) ∈ P}.ncard ≤ {c ∈ M | c.2 = v}.ncard := by
  rw [← Set.ncard_image_of_injective _ (f := fun u => (u, v)) (fun a b h => (Prod.ext_iff.1 h).1)]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨v, hv, rfl⟩; exact ⟨h hv, rfl⟩

theorem b2_nbhdRows_card {p q : ℕ} (P : Set (Fin p × Fin q)) (X : Finset (Fin p))
    (Y : Finset (Fin q)) (D : ℝ) (hD : ∀ v ∈ Y, ({u | (u, v) ∈ P}.ncard : ℝ) ≤ D) :
    ((nbhdRows P X Y).ncard : ℝ) ≤ X.card + Y.card * D := by
  classical
  have h1 : nbhdRows P X Y ⊆ ((X ∪ Y.biUnion fun v => Finset.univ.filter fun u => (u, v) ∈ P :
      Finset (Fin p)) : Set (Fin p)) := by
    rintro u (h | ⟨v, hv, h⟩)
    · simp [h]
    · simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr ⟨v, hv, h⟩
  have h2 := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h2
  have h3 := h2.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have h4 : ((nbhdRows P X Y).ncard : ℝ) ≤
      X.card + ∑ v ∈ Y, ((Finset.univ.filter fun u => (u, v) ∈ P).card : ℝ) := by exact_mod_cast h3
  refine h4.trans (add_le_add_right ?_ _)
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun v hv => ?_
  have := hD v hv
  rwa [show {u | (u, v) ∈ P} = ((Finset.univ.filter fun u => (u, v) ∈ P : Finset (Fin p)) : Set _) by
    ext; simp, Set.ncard_coe_finset] at this

theorem b2_nbhdCols_card {p q : ℕ} (P : Set (Fin p × Fin q)) (X : Finset (Fin p))
    (Y : Finset (Fin q)) (D : ℝ) (hD : ∀ u ∈ X, ({v | (u, v) ∈ P}.ncard : ℝ) ≤ D) :
    ((nbhdCols P X Y).ncard : ℝ) ≤ Y.card + X.card * D := by
  classical
  have h1 : nbhdCols P X Y ⊆ ((Y ∪ X.biUnion fun u => Finset.univ.filter fun v => (u, v) ∈ P :
      Finset (Fin q)) : Set (Fin q)) := by
    rintro u (h | ⟨v, hv, h⟩)
    · simp [h]
    · simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr ⟨v, hv, h⟩
  have h2 := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h2
  have h3 := h2.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have h4 : ((nbhdCols P X Y).ncard : ℝ) ≤
      Y.card + ∑ u ∈ X, ((Finset.univ.filter fun v => (u, v) ∈ P).card : ℝ) := by exact_mod_cast h3
  refine h4.trans (add_le_add_right ?_ _)
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun v hv => ?_
  have := hD v hv
  rwa [show {u | (v, u) ∈ P} = ((Finset.univ.filter fun u => (v, u) ∈ P : Finset (Fin q)) : Set _) by
    ext; simp, Set.ncard_coe_finset] at this

variable {p q : ℕ} {C : BlockSeq p q} {g : Set (Fin p × Fin q) → Bool} {δ r : ℝ}

/-- Lines of `W` joined to the block `i₀` are few. -/
theorem b2_joined_rows (M : Bool → Set (Fin p × Fin q)) (i₀ : Fin C.m) :
    {u | ∃ s, ∃ v ∈ C.cols i₀, (u, v) ∈ M s}.ncard ≤ C.incidences M i₀ := by
  have h1 : ∀ s, {u | ∃ v ∈ C.cols i₀, (u, v) ∈ M s}.ncard ≤
      {c ∈ M s | c.1 ∈ C.rows i₀ ∨ c.2 ∈ C.cols i₀}.ncard := by
    intro s
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (Set.ncard_image_le (f := Prod.fst) (Set.toFinite _))
    rintro u ⟨v, hv, h⟩; exact ⟨(u, v), ⟨h, Or.inr hv⟩, rfl⟩
  have h2 : {u | ∃ s, ∃ v ∈ C.cols i₀, (u, v) ∈ M s} ⊆
      {u | ∃ v ∈ C.cols i₀, (u, v) ∈ M true} ∪ {u | ∃ v ∈ C.cols i₀, (u, v) ∈ M false} := by
    rintro u ⟨s, h⟩; cases s
    · exact Or.inr h
    · exact Or.inl h
  refine ((Set.ncard_le_ncard h2 (Set.toFinite _)).trans (Set.ncard_union_le _ _)).trans ?_
  unfold BlockSeq.incidences; rw [Fintype.sum_bool]
  exact Nat.add_le_add (h1 _) (h1 _)

theorem b2_joined_cols (M : Bool → Set (Fin p × Fin q)) (i₀ : Fin C.m) :
    {v | ∃ s, ∃ u ∈ C.rows i₀, (u, v) ∈ M s}.ncard ≤ C.incidences M i₀ := by
  have h1 : ∀ s, {v | ∃ u ∈ C.rows i₀, (u, v) ∈ M s}.ncard ≤
      {c ∈ M s | c.1 ∈ C.rows i₀ ∨ c.2 ∈ C.cols i₀}.ncard := by
    intro s
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (Set.ncard_image_le (f := Prod.snd) (Set.toFinite _))
    rintro v ⟨u, hu, h⟩; exact ⟨(u, v), ⟨h, Or.inl hu⟩, rfl⟩
  have h2 : {v | ∃ s, ∃ u ∈ C.rows i₀, (u, v) ∈ M s} ⊆
      {v | ∃ u ∈ C.rows i₀, (u, v) ∈ M true} ∪ {v | ∃ u ∈ C.rows i₀, (u, v) ∈ M false} := by
    rintro u ⟨s, h⟩; cases s
    · exact Or.inr h
    · exact Or.inl h
  refine ((Set.ncard_le_ncard h2 (Set.toFinite _)).trans (Set.ncard_union_le _ _)).trans ?_
  unfold BlockSeq.incidences; rw [Fintype.sum_bool]
  exact Nat.add_le_add (h1 _) (h1 _)

/-- Select `k` low-weight lines of `S` avoiding the bad set `Z`. -/
theorem b2_select {n : ℕ} (S : Finset (Fin n)) (Z : Set (Fin n)) (w : Fin n → ℝ) (hw : ∀ x, 0 ≤ w x)
    {W N : ℝ} (hW : ∑ x, w x ≤ W) (hN0 : 0 < N) (hN : N + Z.ncard ≤ S.card) (k : ℕ)
    (hk : 2 * (k : ℝ) ≤ N) :
    ∃ Y ⊆ S, Y.card = k ∧ (∀ y ∈ Y, y ∉ Z) ∧ ∀ y ∈ Y, w y ≤ 2 * W / N := by
  classical
  have h1 : S.card ≤ (S.filter fun x => x ∉ Z).card + Z.ncard := by
    rw [← Finset.card_filter_add_card_filter_not (s := S) fun x => x ∉ Z]
    refine Nat.add_le_add_left ?_ _
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun x hx => by simpa using (Finset.mem_filter.1 hx).2) (Set.toFinite _)
  have h1' : (S.card : ℝ) ≤ (S.filter fun x => x ∉ Z).card + Z.ncard := by exact_mod_cast h1
  obtain ⟨Y, hY, h2, h3⟩ := b2_markov (S.filter fun x => x ∉ Z) w (fun x _ => hw x)
    ((Finset.sum_le_univ_sum_of_nonneg hw).trans hW) hN0 (by linarith) k hk
  exact ⟨Y, hY.trans (Finset.filter_subset _ _), h2, fun y hy => (Finset.mem_filter.1 (hY hy)).2, h3⟩

/-- The restriction with the block `i₀` deferred is symmetric. -/
theorem b2_deferred_symmetric (hC : B2Wf C) (hg : IsBipartiteProperty g) {i₀ j : Fin C.m}
    (hij : i₀ < j) (hsig : ∀ k, i₀ ≤ k → k < j → C.sign k = C.sign i₀) :
    IsSymmetric g (release (C.restriction j)
      (rect (C.rows i₀ ∪ C.remRows j) (C.cols i₀ ∪ C.remCols j)))
      (C.rows i₀ ∪ C.remRows j) (C.cols i₀ ∪ C.remCols j) := by
  have hij' : (i₀ : ℕ) < j := hij
  refine b2_symmetric_of_const hg rfl ?_ ?_
  · intro v hv u hu u' hu' h
    have hv1 : v ∉ C.cols i₀ := fun h => hv (Finset.mem_union_left _ h)
    obtain ⟨k, hk, hvk⟩ := b2_col_block fun h => hv (Finset.mem_union_right _ h)
    have key : ∀ u ∈ C.rows i₀ ∪ C.remRows j,
        ((u, v) ∈ (C.restriction j).background true ↔ C.sign k ≠ true) := by
      intro u hu
      rcases Finset.mem_union.1 hu with hu | hu
      · rcases lt_trichotomy k i₀ with h' | h' | h'
        · exact hC.bg_cross hk (Or.inr ⟨hC.r_lt h' hu, hvk⟩) true
        · exact absurd (h' ▸ hvk) hv1
        · rw [hC.bg_cross hij' (Or.inl ⟨hu, hC.c_lt h' hvk⟩) true, hsig k h'.le hk]
      · exact hC.bg_cross hk (Or.inr ⟨b2_remRows_anti hk hu, hvk⟩) true
    exact ⟨(key u' hu').2 ((key u hu).1 h.1), fun h' => hv h'.2⟩
  · intro u hu v hv v' hv' h
    have hu1 : u ∉ C.rows i₀ := fun h => hu (Finset.mem_union_left _ h)
    obtain ⟨k, hk, huk⟩ := b2_row_block fun h => hu (Finset.mem_union_right _ h)
    have key : ∀ v ∈ C.cols i₀ ∪ C.remCols j,
        ((u, v) ∈ (C.restriction j).background true ↔ C.sign k ≠ true) := by
      intro v hv
      rcases Finset.mem_union.1 hv with hv | hv
      · rcases lt_trichotomy k i₀ with h' | h' | h'
        · exact hC.bg_cross hk (Or.inl ⟨huk, hC.c_lt h' hv⟩) true
        · exact absurd (h' ▸ huk) hu1
        · rw [hC.bg_cross hij' (Or.inr ⟨hC.r_lt h' huk, hv⟩) true, hsig k h'.le hk]
      · exact hC.bg_cross hk (Or.inl ⟨huk, b2_remCols_anti hk hv⟩) true
    exact ⟨(key v' hv').2 ((key v hv).1 h.1), fun h' => hu h'.1⟩

end RandAKR.Aux

open RandAKR

set_option maxHeartbeats 2000000 in
theorem solution :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (p q : ℕ) (g : Set (Fin p × Fin q) → Bool), IsLowCostBip δ g →
      ∀ C : BlockSeq p q, C.IsChain g →
      ∀ M : Bool → Set (Fin p × Fin q), (∀ s, C.IsFixedMinterm g s (M s)) →
      ∀ i₀ : Fin C.m, C.InFirstHalf i₀ →
        (∀ i, C.InFirstHalf i → C.incidences M i₀ ≤ C.incidences M i) →
        ∀ i, i₀ ≤ i → C.sign i = C.sign i₀ := by
  classical
  obtain ⟨δ₆, h6p, h6⟩ := section_6_chain
  obtain ⟨δ₁₄, h14p, η, hη, h14⟩ := lemma_14 (1 / 5) (by norm_num)
  obtain ⟨δ₁₅, h15p, h15⟩ := lemma_15 (min (1 / 8) (η / 2)) (by positivity)
  refine ⟨min (min δ₆ (min δ₁₄ δ₁₅)) (min (1 / 10000) (η / 1000)), by positivity,
    fun p q g hg C hC M hM i₀ hi₀ hmin i hi => ?_⟩
  set δ := min (min δ₆ (min δ₁₄ δ₁₅)) (min (1 / 10000) (η / 1000)) with hδdef
  have hδ6 : δ ≤ δ₆ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ14 : δ ≤ δ₁₄ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ15 : δ ≤ δ₁₅ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ : δ ≤ 1 / 10000 := (min_le_right _ _).trans (min_le_left _ _)
  have hδη : δ ≤ η / 1000 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ0 : 0 < δ := by positivity
  have hδ' : δ ≤ 1 / 1000 := hδ.trans (by norm_num)
  clear_value δ
  have N := Aux.b2_num hg hδ0 (hδ.trans (by norm_num))
  have hlow : ∀ δ', δ ≤ δ' → IsLowCostBip δ' g := fun δ' h => ⟨hg.le, hg.property, hg.monotone,
    hg.nontrivial, hg.cost.trans (by gcongr)⟩
  have hC' := Aux.b2_part_of_chain hC
  have hwf := hC'.toB2Wf
  have hwide := h15 p q g (hlow _ hδ15) C hC
  have hq0 := N.q0
  have hp0 := N.p0
  have hr0 := N.r0
  have hwide1 := hwide.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hq0.le)
  have hwide2 := hwide.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hq0.le)
  have hinc := (Aux.b2_min_incidences hC N hδ' hwide1 hM).2 i₀ hi₀ hmin
  have hsz := ((h6 p q g (hlow _ hδ6)).2 C hC).2
  by_contra hne
  -- the first later block of the opposite sign
  obtain ⟨j, ⟨hij, hjs⟩, hjm⟩ := (wellFounded_lt (α := Fin C.m)).has_min
    {j | i₀ ≤ j ∧ C.sign j ≠ C.sign i₀} ⟨i, hi, hne⟩
  have hij : i₀ < j := lt_of_le_of_ne hij fun h => hjs (by rw [h])
  have hsig : ∀ k, i₀ ≤ k → k < j → C.sign k = C.sign i₀ := fun k h1 h2 => by
    by_contra h3; exact hjm k ⟨h1, h3⟩ h2
  set σ := C.sign i₀ with hσ
  have hjσ : C.sign j = !σ := Aux.b2_bool hjs
  set Λ := rect (C.rows i₀ ∪ C.remRows j) (C.cols i₀ ∪ C.remCols j) with hΛ
  set ρ := Aux.release (C.restriction j) Λ with hρ
  have hρf : ρ.free = Λ := rfl
  have hfl : (C.restriction j).free ≤ Λ := fun c hc =>
    ⟨Finset.mem_union_right _ hc.1, Finset.mem_union_right _ hc.2⟩
  have hsym : IsSymmetric g ρ _ _ := Aux.b2_deferred_symmetric hwf hg.property hij hsig
  have hP : ∀ s, ρ.Accepts g s (M s ∩ Λ) := fun s => by
    refine Aux.b2_trace (ρ := ρ) hg.monotone (hM s).1.prop (hM s).2 fun c hc h => ?_
    rw [hρ, Aux.release_bg hfl]
    exact ⟨(hwf.bg_compl j.2.le (fun h' => hc (hfl h')) s).2 h, hc⟩
  have hMc : ∀ s, (M s).ncard ≤ 3 * R g := fun s => Aux.b2_fixed_card (hM s)
  have hT1 := N.T1
  have hT0 := N.T0
  have hpq := N.pq
  have ha3 := N.a3
  have hb5 := N.b5
  -- the low-degree lines of `W`
  obtain ⟨Y₁, hY₁, hY₁c, hY₁Z, hY₁w⟩ := Aux.b2_select (C.remRows C.m)
    {u | ∃ s, ∃ v ∈ C.cols i₀, (u, v) ∈ M s}
    (fun u => ({c ∈ M true | c.1 = u}.ncard : ℝ) + ({c ∈ M false | c.1 = u}.ncard : ℝ))
    (fun _ => by positivity) (W := 6 * R g) (N := p / 4) (by
      rw [Finset.sum_add_distrib]
      have a1 := (Aux.b2_fiber_sum (M true) Prod.fst Finset.univ).trans (hMc true)
      have a2 := (Aux.b2_fiber_sum (M false) Prod.fst Finset.univ).trans (hMc false)
      have a1' : ∑ y, ({c ∈ M true | c.1 = y}.ncard : ℝ) ≤ 3 * R g := by exact_mod_cast a1
      have a2' : ∑ y, ({c ∈ M false | c.1 = y}.ncard : ℝ) ≤ 3 * R g := by exact_mod_cast a2
      linarith) (by positivity) (by
      have h1 := Aux.b2_joined_rows M i₀
      have h1' : ({u | ∃ s, ∃ v ∈ C.cols i₀, (u, v) ∈ M s}.ncard : ℝ) ≤ C.incidences M i₀ := by
        exact_mod_cast h1
      have h2 := hsz.1
      have h3 : 192 * δ * p ≤ 192 * (1 / 10000) * p := by gcongr
      linarith) (blockHeight p q) (by
      have : 12 * δ * p ≤ 12 * (1 / 10000) * p := by gcongr
      linarith)
  obtain ⟨Y₂, hY₂, hY₂c, hY₂Z, hY₂w⟩ := Aux.b2_select (C.remCols C.m)
    {v | ∃ s, ∃ u ∈ C.rows i₀, (u, v) ∈ M s}
    (fun u => ({c ∈ M true | c.2 = u}.ncard : ℝ) + ({c ∈ M false | c.2 = u}.ncard : ℝ))
    (fun _ => by positivity) (W := 6 * R g) (N := q / 8) (by
      rw [Finset.sum_add_distrib]
      have a1 := (Aux.b2_fiber_sum (M true) Prod.snd Finset.univ).trans (hMc true)
      have a2 := (Aux.b2_fiber_sum (M false) Prod.snd Finset.univ).trans (hMc false)
      have a1' : ∑ y, ({c ∈ M true | c.2 = y}.ncard : ℝ) ≤ 3 * R g := by exact_mod_cast a1
      have a2' : ∑ y, ({c ∈ M false | c.2 = y}.ncard : ℝ) ≤ 3 * R g := by exact_mod_cast a2
      linarith) (by positivity) (by
      have h1 := Aux.b2_joined_cols M i₀
      have h1' : ({v | ∃ s, ∃ u ∈ C.rows i₀, (u, v) ∈ M s}.ncard : ℝ) ≤ C.incidences M i₀ := by
        exact_mod_cast h1
      have h2 := hsz.2
      have h3 : 192 * δ * p ≤ 192 * (1 / 10000) * q := by gcongr
      linarith) (blockWidth q) (by
      have : 12 * δ * q ≤ 12 * (1 / 10000) * q := by gcongr
      linarith)
  -- their neighbourhoods are negligible
  have hdr : ∀ s, ∀ u ∈ Y₁, ({v | (u, v) ∈ M s ∩ Λ}.ncard : ℝ) ≤ 2 * (6 * R g) / (p / 4) := by
    intro s u hu
    refine le_trans ?_ (hY₁w u hu)
    have h1 : ({v | (u, v) ∈ M s ∩ Λ}.ncard : ℝ) ≤ {c ∈ M s | c.1 = u}.ncard := by
      exact_mod_cast Aux.b2_rowdeg (M s ∩ Λ) (M s) Set.inter_subset_left u
    refine h1.trans ?_
    cases s
    · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hdc : ∀ s, ∀ v ∈ Y₂, ({u | (u, v) ∈ M s ∩ Λ}.ncard : ℝ) ≤ 2 * (6 * R g) / (q / 8) := by
    intro s u hu
    refine le_trans ?_ (hY₂w u hu)
    have h1 : ({v | (v, u) ∈ M s ∩ Λ}.ncard : ℝ) ≤ {c ∈ M s | c.2 = u}.ncard := by
      exact_mod_cast Aux.b2_coldeg (M s ∩ Λ) (M s) Set.inter_subset_left u
    refine h1.trans ?_
    cases s
    · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  set r := Real.sqrt q with hr
  have hYr : ∀ s, ((nbhdRows (M s ∩ Λ) Y₁ Y₂).ncard : ℝ) ≤ η * p := by
    intro s
    refine (Aux.b2_nbhdRows_card _ _ _ _ (hdc s)).trans ?_
    rw [hY₁c, hY₂c]
    have h1 : (blockWidth q : ℝ) * (2 * (6 * R g) / (q / 8)) ≤ 192 * δ * p := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have : (blockWidth q : ℝ) * R g ≤ (2 * r) * (δ * (p * r)) :=
        mul_le_mul N.b3 hT1 hT0 (by positivity)
      have e : (2 * r) * (δ * (p * r)) = 2 * δ * p * q := by rw [← N.rr]; ring
      nlinarith
    have h2 : δ * p ≤ η / 1000 * p := by gcongr
    nlinarith
  have hYc : ∀ s, ((nbhdCols (M s ∩ Λ) Y₁ Y₂).ncard : ℝ) ≤ η * q := by
    intro s
    refine (Aux.b2_nbhdCols_card _ _ _ _ (hdr s)).trans ?_
    rw [hY₁c, hY₂c]
    have h1 : (blockHeight p q : ℝ) * (2 * (6 * R g) / (p / 4)) ≤ 96 * δ * p := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have h2 : (blockHeight p q : ℝ) * R g ≤ blockHeight p q * (δ * (p * r)) := by gcongr
      have h3 : (blockHeight p q : ℝ) * (δ * (p * r)) ≤ δ * p * (2 * p) := by
        calc _ = δ * p * (blockHeight p q * r) := by ring
          _ ≤ _ := by have := N.a4; gcongr
      nlinarith
    have h2 : δ * q ≤ η / 1000 * q := by gcongr
    have h3 : δ * p ≤ δ * q := by gcongr
    nlinarith
  have hcomp : ∀ s c, c ∈ M s ∩ Λ → c ∈ (C.restriction C.m).background s ∪
      rect (C.remRows C.m) (C.remCols C.m) := fun s c hc => (hM s).2 hc.1
  have hmj : (j : ℕ) + 1 ≤ C.m := j.2
  have hi0j : (i₀ : ℕ) + 1 ≤ j := hij
  have hYA₁ : ∀ s, Disjoint (C.rows i₀ : Set (Fin p)) (nbhdRows (M s ∩ Λ) Y₁ Y₂) := by
    intro s
    rw [Set.disjoint_left]
    rintro u hu (h | ⟨v, hv, h⟩)
    · exact Aux.b2_notMem_rem_r hu i₀.2 (hY₁ h)
    · exact hY₂Z v hv ⟨s, u, hu, h.1⟩
  have hYA₂ : ∀ s, Disjoint (C.cols i₀ : Set (Fin q)) (nbhdCols (M s ∩ Λ) Y₁ Y₂) := by
    intro s
    rw [Set.disjoint_left]
    rintro u hu (h | ⟨v, hv, h⟩)
    · exact Aux.b2_notMem_rem_c hu i₀.2 (hY₂ h)
    · exact hY₁Z v hv ⟨s, u, hu, h.1⟩
  have hWj₁ : C.remRows C.m ⊆ C.rows i₀ ∪ C.remRows j :=
    (Aux.b2_remRows_anti j.2.le).trans Finset.subset_union_right
  have hWj₂ : C.remCols C.m ⊆ C.cols i₀ ∪ C.remCols j :=
    (Aux.b2_remCols_anti j.2.le).trans Finset.subset_union_right
  refine h14 p q g (hlow _ hδ14) ρ _ _ hsym ?_ ?_ fun s => ?_
  · have h1 : ((C.remRows C.m).card : ℝ) ≤ (C.rows i₀ ∪ C.remRows j).card := by
      exact_mod_cast Finset.card_le_card hWj₁
    linarith [hsz.1]
  · have h1 : ((C.remCols C.m).card : ℝ) ≤ (C.cols i₀ ∪ C.remCols j).card := by
      exact_mod_cast Finset.card_le_card hWj₂
    linarith [hsz.2]
  refine ⟨M s ∩ Λ, hP s, ?_⟩
  have hrow0 : (C.rows i₀).card = blockHeight p q := hC'.height i₀
  have hcol0 : (C.cols i₀).card = blockWidth q := hi₀.1
  by_cases hs : s = σ
  · subst hs
    have e1 : nbhdRows (M σ ∩ Λ) (C.rows i₀) (C.cols i₀) ⊆ C.rows i₀ := by
      rintro u (h | ⟨v, hv, h⟩)
      · exact h
      · rcases Finset.mem_union.1 h.2.1 with hu | hu
        · exact hu
        · exact absurd hσ.symm ((hwf.compl_cross (Or.inr ⟨Aux.b2_remRows_anti hi0j hu, hv⟩) σ).1
            (hcomp _ _ h))
    have e2 : nbhdCols (M σ ∩ Λ) (C.rows i₀) (C.cols i₀) ⊆ C.cols i₀ := by
      rintro v (h | ⟨u, hu, h⟩)
      · exact h
      · rcases Finset.mem_union.1 h.2.2 with hv | hv
        · exact hv
        · exact absurd hσ.symm ((hwf.compl_cross (Or.inl ⟨hu, Aux.b2_remCols_anti hi0j hv⟩) σ).1
            (hcomp _ _ h))
    refine ⟨C.rows i₀, Finset.subset_union_left, C.cols i₀, Finset.subset_union_left, Y₁,
      hY₁.trans hWj₁, Y₂, hY₂.trans hWj₂, hrow0, hcol0, hY₁c, hY₂c, ?_, ?_, hYr _, hYc _,
      (hYA₁ _).mono_left e1, (hYA₂ _).mono_left e2⟩
    · have h1 := Set.ncard_le_ncard e1 (Set.toFinite _)
      rw [Set.ncard_coe_finset, hrow0] at h1
      have h1' : ((nbhdRows (M σ ∩ Λ) (C.rows i₀) (C.cols i₀)).ncard : ℝ) ≤ blockHeight p q := by
        exact_mod_cast h1
      have h2 : δ * p ≤ η / 1000 * p := by gcongr
      nlinarith
    · have h1 := Set.ncard_le_ncard e2 (Set.toFinite _)
      rw [Set.ncard_coe_finset, hcol0] at h1
      have h1' : ((nbhdCols (M σ ∩ Λ) (C.rows i₀) (C.cols i₀)).ncard : ℝ) ≤ blockWidth q := by
        exact_mod_cast h1
      have h2 : δ * q ≤ η / 1000 * q := by gcongr
      nlinarith
  · have hsj : C.sign j = s := hjσ.trans (Aux.b2_bool hs).symm
    obtain ⟨B', hB', hB'c⟩ := Finset.exists_subset_card_eq (hC'.le_width j)
    have e1 : nbhdRows (M s ∩ Λ) (C.rows j) B' ⊆ C.rows i₀ ∪ C.rows j := by
      rintro u (h | ⟨v, hv, h⟩)
      · exact Or.inr h
      · rcases Finset.mem_union.1 h.2.1 with hu | hu
        · exact Or.inl hu
        · right
          by_contra hu'
          have : u ∈ C.remRows (j + 1) := by
            rw [Aux.b2_remRows_succ]; exact Finset.mem_sdiff.2 ⟨hu, hu'⟩
          exact (hwf.compl_cross (Or.inr ⟨this, hB' hv⟩) s).1 (hcomp _ _ h) hsj
    have e2 : nbhdCols (M s ∩ Λ) (C.rows j) B' ⊆ C.cols i₀ ∪ C.cols j := by
      rintro v (h | ⟨u, hu, h⟩)
      · exact Or.inr (hB' h)
      · rcases Finset.mem_union.1 h.2.2 with hv | hv
        · exact Or.inl hv
        · right
          by_contra hv'
          have : v ∈ C.remCols (j + 1) := by
            rw [Aux.b2_remCols_succ]; exact Finset.mem_sdiff.2 ⟨hv, hv'⟩
          exact (hwf.compl_cross (Or.inl ⟨hu, this⟩) s).1 (hcomp _ _ h) hsj
    have d1 : Disjoint (C.rows j : Set (Fin p)) (nbhdRows (M s ∩ Λ) Y₁ Y₂) := by
      rw [Set.disjoint_left]
      rintro u hu (h | ⟨v, hv, h⟩)
      · exact Aux.b2_notMem_rem_r hu j.2 (hY₁ h)
      · exact (hwf.compl_cross (Or.inl ⟨hu, Aux.b2_remCols_anti hmj (hY₂ hv)⟩) s).1 (hcomp _ _ h) hsj
    have d2 : Disjoint (C.cols j : Set (Fin q)) (nbhdCols (M s ∩ Λ) Y₁ Y₂) := by
      rw [Set.disjoint_left]
      rintro v hv (h | ⟨u, hu, h⟩)
      · exact Aux.b2_notMem_rem_c hv j.2 (hY₂ h)
      · exact (hwf.compl_cross (Or.inr ⟨Aux.b2_remRows_anti hmj (hY₁ hu), hv⟩) s).1 (hcomp _ _ h) hsj
    refine ⟨C.rows j, (hC'.r j).trans Finset.subset_union_right, B',
      (hB'.trans (hC'.c j)).trans Finset.subset_union_right, Y₁, hY₁.trans hWj₁, Y₂, hY₂.trans hWj₂,
      hC'.height j, hB'c, hY₁c, hY₂c, ?_, ?_, hYr _, hYc _,
      ((hYA₁ s).union_left d1).mono_left e1, ((hYA₂ s).union_left d2).mono_left e2⟩
    · have h1 := (Set.ncard_le_ncard e1 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      rw [Set.ncard_coe_finset, Set.ncard_coe_finset, hrow0, hC'.height j] at h1
      have h1' : ((nbhdRows (M s ∩ Λ) (C.rows j) B').ncard : ℝ) ≤ blockHeight p q + blockHeight p q := by
        exact_mod_cast h1
      have h2 : δ * p ≤ η / 1000 * p := by gcongr
      nlinarith
    · have h1 := (Set.ncard_le_ncard e2 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      rw [Set.ncard_coe_finset, Set.ncard_coe_finset, hcol0] at h1
      have h1' : ((nbhdCols (M s ∩ Λ) (C.rows j) B').ncard : ℝ) ≤ blockWidth q + (C.cols j).card := by
        exact_mod_cast h1
      have h2 : δ * q ≤ η / 1000 * q := by gcongr
      have h3 : ((C.cols j).card : ℝ) ≤ blockWidth q + η / 2 * q := by
        by_cases hw : blockWidth q < (C.cols j).card
        · have := Finset.single_le_sum (f := fun i => ((C.cols i).card : ℝ))
            (s := Finset.univ.filter fun i => blockWidth q < (C.cols i).card)
            (fun _ _ => Nat.cast_nonneg _) (Finset.mem_filter.2 ⟨Finset.mem_univ j, hw⟩)
          have hb : (0 : ℝ) ≤ blockWidth q := Nat.cast_nonneg _
          linarith
        · have : ((C.cols j).card : ℝ) ≤ blockWidth q := by exact_mod_cast not_lt.1 hw
          have : 0 ≤ η / 2 * q := by positivity
          linarith
      nlinarith
