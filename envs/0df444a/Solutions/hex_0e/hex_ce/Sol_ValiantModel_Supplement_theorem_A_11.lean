-- Prove2me | solution 1 for ValiantModel.Supplement.theorem_A_11
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:20:06.805722+00:00
-- url     : https://prove2.me/submissions/feecad12-26bc-47d2-8903-e6c8336a44d4

import Mathlib
import Definitions.hex_8d.hex_e5.Def_HighDimProb_Chaining_VcDim
import Definitions.hex_b2.hex_dd.Def_ValiantModel_Supplement_OnePointClosure

section
open HighDimProb.Chaining

namespace ValiantModel.Dev.A11

abbrev X := ℕ ⊕ Finset ℕ

/-- `h_{S,j}`: contains every `inl i` with `i ≠ j` and the single point `inr S`. -/
def hh (S : Finset ℕ) (j : ℕ) : X → Bool
  | .inl i => decide (i ≠ j)
  | .inr T => decide (T = S)

def Hcl : Set (X → Bool) := {h | ∃ S : Finset ℕ, ∃ j, j ∉ S ∧ h = hh S j}

theorem vc_le_two : vcDim Hcl ≤ 2 := by
  unfold vcDim
  refine iSup_le fun ⟨Λ, hΛ⟩ => ?_
  have hA : {x ∈ Λ | ∃ i, x = Sum.inl i}.encard ≤ 1 := by
    rw [Set.encard_le_one_iff]
    rintro a b ⟨ha, i, rfl⟩ ⟨hb, k, rfl⟩
    by_contra hne
    obtain ⟨f, ⟨S, j, -, rfl⟩, hf⟩ := hΛ (fun _ => false)
    have h1 := hf ⟨_, ha⟩
    have h2 := hf ⟨_, hb⟩
    simp [hh] at h1 h2
    exact hne (by rw [h1, h2])
  have hB : {x ∈ Λ | ∃ T, x = Sum.inr T}.encard ≤ 1 := by
    rw [Set.encard_le_one_iff]
    rintro a b ⟨ha, i, rfl⟩ ⟨hb, k, rfl⟩
    by_contra hne
    obtain ⟨f, ⟨S, j, -, rfl⟩, hf⟩ := hΛ (fun _ => true)
    have h1 := hf ⟨_, ha⟩
    have h2 := hf ⟨_, hb⟩
    simp [hh] at h1 h2
    exact hne (by rw [h1, h2])
  have hsub : Λ ⊆ {x ∈ Λ | ∃ i, x = Sum.inl i} ∪ {x ∈ Λ | ∃ T, x = Sum.inr T} := by
    intro x hx
    cases x with
    | inl i => exact Or.inl ⟨hx, i, rfl⟩
    | inr T => exact Or.inr ⟨hx, T, rfl⟩
  calc Λ.encard ≤ _ := Set.encard_le_encard hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ 1 + 1 := add_le_add hA hB
    _ = 2 := by norm_num

theorem vc_ge_two : 2 ≤ vcDim Hcl := by
  unfold vcDim
  have hne : (Sum.inl 0 : X) ≠ Sum.inr ∅ := by simp
  have hsh : Shatters Hcl {Sum.inl 0, Sum.inr ∅} := by
    intro g
    have h0 : (Sum.inl 0 : X) ∈ ({Sum.inl 0, Sum.inr ∅} : Set X) := by simp
    have h1 : (Sum.inr ∅ : X) ∈ ({Sum.inl 0, Sum.inr ∅} : Set X) := by simp
    set a := g ⟨_, h0⟩
    set b := g ⟨_, h1⟩
    have key : ∃ S j, j ∉ S ∧ hh S j (Sum.inl 0) = a ∧ hh S j (Sum.inr ∅) = b := by
      cases a <;> cases b
      · exact ⟨{1}, 0, by simp, by simp [hh], by simp [hh]⟩
      · exact ⟨∅, 0, by simp, by simp [hh], by simp [hh]⟩
      · exact ⟨{1}, 2, by simp, by simp [hh], by simp [hh]⟩
      · exact ⟨∅, 1, by simp, by simp [hh], by simp [hh]⟩
    obtain ⟨S, j, hj, e1, e2⟩ := key
    refine ⟨hh S j, ⟨S, j, hj, rfl⟩, ?_⟩
    rintro ⟨x, hx⟩
    rcases hx with rfl | rfl
    · exact e1
    · exact e2
  have : (({Sum.inl 0, Sum.inr ∅} : Set X)).encard = 2 := by
    rw [Set.encard_pair hne]
  calc (2 : ℕ∞) = _ := this.symm
    _ ≤ _ := le_iSup (fun Λ : {Λ : Set X // Shatters Hcl Λ} => Λ.1.encard) ⟨_, hsh⟩

theorem vc_cl_top : vcDim (ValiantModel.Supplement.onePointClosureClass Hcl) = ⊤ := by
  classical
  refine ENat.eq_top_iff_forall_ge.2 fun n => ?_
  let Λ : Set X := ((Finset.range n).image (fun i => (Sum.inl i : X)) : Set X)
  have hsh : Shatters (ValiantModel.Supplement.onePointClosureClass Hcl) Λ := by
    intro g
    let T : Finset ℕ := (Finset.range n).filter fun i =>
      ∃ hi : (Sum.inl i : X) ∈ Λ, g ⟨_, hi⟩ = true
    let c : X → Bool := fun x => decide (∀ h ∈ Hcl, h (Sum.inr T) = true → h x = true)
    have hc : c ∈ ValiantModel.Supplement.onePointClosureClass Hcl := by
      refine ⟨Sum.inr T, ⟨hh T (T.sup id + 1), ⟨T, _, ?_, rfl⟩, by simp [hh]⟩, ?_⟩
      · intro hmem
        have := Finset.le_sup (f := id) hmem
        simp only [id] at this
        omega
      · intro x; simp [c]
    refine ⟨c, hc, ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨i, hi, rfl⟩ : ∃ i ∈ Finset.range n, Sum.inl i = x := by simpa [Λ] using hx
    simp only [c]
    by_cases hg : g ⟨Sum.inl i, hx⟩ = true
    · have hiT : i ∈ T := by simp [T, hi]; exact ⟨hx, hg⟩
      rw [hg]
      simp only [decide_eq_true_eq]
      rintro h ⟨S, j, hj, rfl⟩ hT
      simp [hh] at hT
      subst hT
      simp [hh]
      rintro rfl; exact hj hiT
    · have hiT : i ∉ T := by
        intro hmem
        obtain ⟨hi', hg'⟩ := (Finset.mem_filter.1 hmem).2
        exact hg hg'
      have hgf : g ⟨Sum.inl i, hx⟩ = false := by simpa using hg
      rw [hgf]
      simp only [decide_eq_false_iff_not, not_forall]
      refine ⟨hh T i, ⟨T, i, hiT, rfl⟩, by simp [hh], ?_⟩
      simp [hh]
  have hcard : Λ.encard = n := by
    simp only [Λ]
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_range]
  calc (n : ℕ∞) = Λ.encard := hcard.symm
    _ ≤ _ := le_iSup (fun Λ : {Λ : Set X // Shatters _ Λ} => Λ.1.encard) ⟨Λ, hsh⟩

end ValiantModel.Dev.A11

namespace ValiantModel.Supplement
theorem chk_theorem_A_11 :
    ∃ X : Type, Countable X ∧ Infinite X ∧
      ∃ H : Set (X → Bool), vcDim H = 2 ∧ vcDim (onePointClosureClass H) = ⊤ :=
  ⟨Dev.A11.X, inferInstance, inferInstance, Dev.A11.Hcl,
    le_antisymm Dev.A11.vc_le_two Dev.A11.vc_ge_two, Dev.A11.vc_cl_top⟩
end ValiantModel.Supplement
end

theorem solution : type_of% @ValiantModel.Supplement.chk_theorem_A_11 := @ValiantModel.Supplement.chk_theorem_A_11
