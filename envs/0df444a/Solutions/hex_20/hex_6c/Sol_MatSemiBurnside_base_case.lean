-- Prove2me | solution 1 for MatSemiBurnside.base_case
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:30:05.663619+00:00
-- url     : https://prove2.me/submissions/6a294f33-e9b9-4056-8511-023318280e4e

import Mathlib
import Definitions.hex_25.hex_8c.Def_MatSemiBurnside_classesMeeting
import Definitions.hex_f7.hex_48.Def_MatSemiBurnside_minRank
set_option autoImplicit false

open MatSemiBurnside

/-- **Base case: M_d ≤ N.** Guttenberg, Lhote, Shirmohammadi, Worrell, *Burnside Problems for Matrix Semigroup Quotients
with Applications to Border Complexity*, STOC 2027 submission (held version, sha256 1bc61d4e…), Appendix B, proof of Theorem 1, p.30: "For the base case, the
invertible matrices in ⟨X⟩ form a stable subsemigroup, if there are any. Every class with minimum
rank d meets this subsemigroup, so Md ≤ N." Here M_r is "the number of classes c with ρ(c) ≥ r".

**Formalization Note.** Two conclusions: the set of invertible elements of ⟨X⟩ is closed under
products and is a stable set; and the number of classes q of ⟨X⟩/∼ with `d ≤ minRank c q`,
counted by `Set.encard`, is at most N. -/
theorem solution {d : ℕ} (hd : 0 < d) (X : Finset (Matrix (Fin d) (Fin d) ℚ)) (hX : X.Nonempty)
    (c : Con (Subsemigroup.closure (X : Set (Matrix (Fin d) (Fin d) ℚ)))) (N : ℕ) (hN : 1 ≤ N) (hbound : UniformStableBound X c N) :
    (∀ a ∈ {a : Matrix (Fin d) (Fin d) ℚ | a ∈ Subsemigroup.closure (X : Set (Matrix (Fin d) (Fin d) ℚ)) ∧ IsUnit a}, ∀ b ∈ {a : Matrix (Fin d) (Fin d) ℚ | a ∈ Subsemigroup.closure (X : Set (Matrix (Fin d) (Fin d) ℚ)) ∧ IsUnit a},
        a * b ∈ {a : Matrix (Fin d) (Fin d) ℚ | a ∈ Subsemigroup.closure (X : Set (Matrix (Fin d) (Fin d) ℚ)) ∧ IsUnit a}) ∧
      IsStableSet {a : Matrix (Fin d) (Fin d) ℚ | a ∈ Subsemigroup.closure (X : Set (Matrix (Fin d) (Fin d) ℚ)) ∧ IsUnit a} ∧
      {q : c.Quotient | d ≤ minRank c q}.encard ≤ (N : ℕ∞) := by
  have hU : ∀ a : Matrix (Fin d) (Fin d) ℚ, a.rank = d → IsUnit a := by
    intro a ha
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    have htop : LinearMap.range a.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      exact ha
    intro v
    obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp htop v
    exact ⟨w, hw⟩
  set U := {a : Matrix (Fin d) (Fin d) ℚ |
    a ∈ Subsemigroup.closure (X : Set (Matrix (Fin d) (Fin d) ℚ)) ∧ IsUnit a} with hUdef
  have hmul : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U := by
    rintro a ⟨ha1, ha2⟩ b ⟨hb1, hb2⟩
    exact ⟨Subsemigroup.mul_mem _ ha1 hb1, ha2.mul hb2⟩
  have hk : ∀ x : Matrix (Fin d) (Fin d) ℚ, IsUnit x → rowKer x = ⊥ := fun x hx =>
    LinearMap.ker_eq_bot.mpr (Matrix.vecMul_injective_iff_isUnit.mpr hx)
  have hi : ∀ x : Matrix (Fin d) (Fin d) ℚ, IsUnit x → rowIm x = ⊤ := fun x hx =>
    LinearMap.range_eq_top.mpr (Matrix.vecMul_surjective_iff_isUnit.mpr hx)
  have hstab : IsStableSet U := by
    refine ⟨?_, ?_⟩
    · rintro a ⟨-, ha⟩ b ⟨-, hb⟩
      rw [Matrix.rank_of_isUnit a ha, Matrix.rank_of_isUnit b hb,
        Matrix.rank_of_isUnit _ (ha.mul hb)]
      exact ⟨rfl, rfl⟩
    · rintro a ⟨-, ha⟩ b ⟨-, hb⟩
      exact ⟨by rw [hk a ha, hk b hb], by rw [hi a ha, hi b hb]⟩
  let S : Subsemigroup (Matrix (Fin d) (Fin d) ℚ) :=
    { carrier := U
      mul_mem' := fun {a b} ha hb => hmul a ha b hb }
  have hSle : S ≤ Subsemigroup.closure (X : Set (Matrix (Fin d) (Fin d) ℚ)) := fun a ha => ha.1
  have hbd := hbound S hSle hstab
  refine ⟨hmul, hstab, le_trans (Set.encard_le_encard ?_) hbd⟩
  intro q hq
  have hne : {k : ℕ | ∃ a : Subsemigroup.closure (X : Set (Matrix (Fin d) (Fin d) ℚ)),
      (a : c.Quotient) = q ∧ (a : Matrix (Fin d) (Fin d) ℚ).rank = k}.Nonempty := by
    induction q using Con.induction_on with
    | H a => exact ⟨_, a, rfl, rfl⟩
  obtain ⟨a, haq, har⟩ := Nat.sInf_mem hne
  have hq' : d ≤ minRank c q := hq
  have hrank : (a : Matrix (Fin d) (Fin d) ℚ).rank = d := by
    apply le_antisymm (Matrix.rank_le_width _)
    unfold minRank at hq'
    rw [har]
    exact hq'
  exact ⟨a, ⟨a.2, hU _ hrank⟩, haq⟩
