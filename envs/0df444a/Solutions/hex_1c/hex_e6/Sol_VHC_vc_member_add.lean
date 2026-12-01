-- Prove2me | solution 1 for VHC.vc_member_add
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-30T20:50:45.540628+00:00
-- url     : https://prove2.me/submissions/cec8c2af-d9c1-48b2-a300-a38de7a870f6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_4a.hex_8d.Thm_VHC_VCMA_correct
import Theorems.hex_34.hex_87.Thm_VHC_VCMA_reduction_polytime
import Theorems.hex_2d.hex_4a.Thm_VHC_vcma_sigma2

namespace VHC.VCMASketch
open VHC BudgetCoreExchange

/-- Codes are prefix-free. -/
def PF (α : Type) [Code α] : Prop :=
  ∀ (a b : α) (s t : List Sym), Code.code a ++ s = Code.code b ++ t → a = b ∧ s = t

lemma pf_nat : PF ℕ := by
  intro a b s t h
  change (List.replicate a Sym.one ++ [Sym.stop]) ++ s =
    (List.replicate b Sym.one ++ [Sym.stop]) ++ t at h
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using h
    | succ b => simp [List.replicate_succ] at h
  | succ a ih =>
    cases b with
    | zero => simp [List.replicate_succ] at h
    | succ b =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih b h
      exact ⟨by rw [h1], h2⟩

lemma pf_list {α : Type} [Code α] (hα : PF α) : PF (List α) := by
  intro a b s t h
  change (a.flatMap (fun x => Sym.cons :: Code.code x) ++ [Sym.nil]) ++ s =
    (b.flatMap (fun x => Sym.cons :: Code.code x) ++ [Sym.nil]) ++ t at h
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using h
    | cons y b => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.flatMap_cons, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, h1⟩ := hα x y _ _ h
      obtain ⟨rfl, h2⟩ := ih b (by simpa using h1)
      exact ⟨rfl, h2⟩

lemma pf_prod {α β : Type} [Code α] [Code β] (hα : PF α) (hβ : PF β) : PF (α × β) := by
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ s t h
  change (Code.code a₁ ++ Code.code a₂) ++ s = (Code.code b₁ ++ Code.code b₂) ++ t at h
  simp only [List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := hα _ _ _ _ h
  obtain ⟨rfl, h2⟩ := hβ _ _ _ _ h1
  exact ⟨rfl, h2⟩

abbrev VInst := List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ

lemma pf_inst : PF VInst :=
  pf_prod (pf_list pf_nat) (pf_prod (pf_list pf_nat)
    (pf_prod (pf_list (pf_prod pf_nat pf_nat)) (pf_prod pf_nat pf_nat)))

lemma code_inj {a b : VInst} (h : Code.code a = Code.code b) : a = b :=
  (pf_inst a b [] [] (by simpa using h)).1

lemma code_ne_nil (a : VInst) : Code.code a ≠ [] := by
  obtain ⟨V, _⟩ := a
  change (V.flatMap (fun x => Sym.cons :: Code.code x) ++ [Sym.nil]) ++ _ ≠ []
  simp

end VHC.VCMASketch

open VHC BudgetCoreExchange VHC.VCMASketch in
theorem solution : VHC.Sigma2PQ VHC.VCMemberAdd := by
  obtain ⟨f, hf, henc, hnon⟩ := VHC.VCMA.reduction_polytime
  refine ⟨VHC.vcma_sigma2, f, hf, fun x => ?_⟩
  by_cases hx : ∃ ϕ : DNF, x = ϕ.encode
  · obtain ⟨ϕ, rfl⟩ := hx
    constructor
    · rintro ⟨ψ, hψ, he⟩
      rw [he, henc]
      exact ⟨_, (VHC.VCMA.correct ψ).1 hψ, rfl⟩
    · rintro ⟨y, hy, he⟩
      rw [henc] at he
      have := code_inj he
      subst this
      exact ⟨ϕ, (VHC.VCMA.correct ϕ).2 hy, rfl⟩
  · push Not at hx
    rw [hnon x hx]
    constructor
    · rintro ⟨ψ, -, rfl⟩
      exact absurd rfl (hx ψ)
    · rintro ⟨y, -, he⟩
      exact absurd he.symm (code_ne_nil y)
