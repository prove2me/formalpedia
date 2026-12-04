-- Prove2me | solution 1 for DilatableEntropy.relint_mem_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:47:45.388904+00:00
-- url     : https://prove2.me/submissions/62efaa16-a8fc-4328-bc93-956277751f32

import Mathlib
import Definitions.hex_4a.hex_19.Def_DilatableEntropy_seqFormPolytope

open DilatableEntropy

/-- The parent relation `j ≺ j'` (`j` is the decision point of `p_{j'}`) is well-founded. -/
theorem relintIoc_wf_parent (P : SeqDecisionProblem) :
    WellFounded (fun j j' : P.J => ∃ a, P.parent j' = some ⟨j, a⟩) := by
  let r := fun j' j : P.J => ∃ a, P.parent j' = some ⟨j, a⟩
  have ht : WellFounded (Relation.TransGen r) := P.wf.transGen
  have : IsTrans P.J (flip (Relation.TransGen r)) :=
    ⟨fun a b c hab hbc => Relation.TransGen.trans hbc hab⟩
  have : Std.Irrefl (flip (Relation.TransGen r)) := ⟨fun a h => ht.irrefl.irrefl a h⟩
  have hf : WellFounded (flip (Relation.TransGen r)) := Finite.wellFounded_of_trans_of_irrefl _
  exact Subrelation.wf (fun h => Relation.TransGen.single h) hf

/-- The uniform strategy's value `m_{ja}` (independent of `a`). -/
noncomputable def relintIocF (P : SeqDecisionProblem) : P.J → ℝ :=
  (relintIoc_wf_parent P).fix fun j rec =>
    (match h : P.parent j with
      | none => 1
      | some ⟨j', a⟩ => rec j' ⟨a, h⟩) / (Fintype.card (P.A j) : ℝ)

/-- The uniform strategy `m`. -/
noncomputable def relintIocM (P : SeqDecisionProblem) : Seq P → ℝ
  | none => 1
  | some ⟨j, _⟩ => relintIocF P j

theorem relintIocF_eq (P : SeqDecisionProblem) (j : P.J) :
    relintIocF P j = relintIocM P (P.parent j) / (Fintype.card (P.A j) : ℝ) := by
  rw [relintIocF, WellFounded.fix_eq]
  congr 1
  split <;> rename_i h
  · rw [h]; rfl
  · rename_i j' a
    rw [show relintIocM P (P.parent j) = relintIocF P j' by rw [h]; rfl]; rfl

theorem relintIocF_pos (P : SeqDecisionProblem) (j : P.J) : 0 < relintIocF P j := by
  induction j using (relintIoc_wf_parent P).induction with
  | _ j ih =>
    rw [relintIocF_eq]
    apply div_pos _ (by exact_mod_cast Fintype.card_pos)
    rcases h : P.parent j with _ | ⟨j', a⟩
    · simp [relintIocM]
    · exact ih j' ⟨a, h⟩

theorem relintIocM_pos (P : SeqDecisionProblem) (σ : Seq P) : 0 < relintIocM P σ := by
  rcases σ with _ | ⟨j, a⟩
  · simp [relintIocM]
  · exact relintIocF_pos P j

theorem relintIocM_mem (P : SeqDecisionProblem) : relintIocM P ∈ seqFormPolytope P := by
  refine ⟨fun σ => (relintIocM_pos P σ).le, rfl, fun j => ?_⟩
  simp only [relintIocM]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, relintIocF_eq]
  have : (0 : ℝ) < Fintype.card (P.A j) := by exact_mod_cast Fintype.card_pos
  field_simp
  rcases P.parent j with _ | ⟨_, _⟩ <;> rfl

theorem relintIoc_le_one (P : SeqDecisionProblem) (x : Seq P → ℝ) (hx : x ∈ seqFormPolytope P) :
    ∀ σ, x σ ≤ 1 := by
  obtain ⟨h0, h1, hs⟩ := hx
  have key : ∀ j : P.J, ∀ a, x (some ⟨j, a⟩) ≤ 1 := by
    intro j
    induction j using (relintIoc_wf_parent P).induction with
    | _ j ih =>
      intro a
      have hle : x (some ⟨j, a⟩) ≤ x (P.parent j) := by
        rw [← hs j]
        exact Finset.single_le_sum (f := fun a => x (some ⟨j, a⟩)) (fun b _ => h0 _)
          (Finset.mem_univ a)
      rcases h : P.parent j with _ | ⟨j', a'⟩
      · rw [h, h1] at hle; exact hle
      · rw [h] at hle; exact hle.trans (ih j' ⟨a', h⟩ a')
  rintro (_ | ⟨j, a⟩)
  · exact h1.le
  · exact key j a

theorem solution (P : SeqDecisionProblem) :
    ∀ x ∈ intrinsicInterior ℝ (seqFormPolytope P), ∀ σ : Seq P, 0 < x σ ∧ x σ ≤ 1 := by
  intro x hx σ
  have hxQ : x ∈ seqFormPolytope P := intrinsicInterior_subset hx
  refine ⟨?_, relintIoc_le_one P x hxQ σ⟩
  set Q := seqFormPolytope P
  set m := relintIocM P
  have hmQ : m ∈ Q := relintIocM_mem P
  obtain ⟨p, hp, rfl⟩ := hx
  let g : ℝ → affineSpan ℝ Q := fun t =>
    ⟨AffineMap.lineMap (p : Seq P → ℝ) m (-t),
      AffineMap.lineMap_mem _ p.2 (mem_affineSpan ℝ hmQ)⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    exact (AffineMap.lineMap_continuous (p := (p : Seq P → ℝ)) (q := m)).comp continuous_neg
  have hg0 : g 0 = p := by ext1; simp [g]
  have hopen : IsOpen (g ⁻¹' interior ((↑) ⁻¹' Q)) := isOpen_interior.preimage hg
  have h0mem : (0 : ℝ) ∈ g ⁻¹' interior ((↑) ⁻¹' Q) := by simp only [Set.mem_preimage, hg0]; exact hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
  have ht : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  have hgi : g (ε / 2) ∈ interior ((↑) ⁻¹' Q : Set (affineSpan ℝ Q)) := hball ht
  have hin : ((g (ε / 2) : affineSpan ℝ Q) : Seq P → ℝ) ∈ Q :=
    (interior_subset hgi : g (ε / 2) ∈ ((↑) ⁻¹' Q : Set (affineSpan ℝ Q)))
  have hnn := hin.1 σ
  simp only [g, AffineMap.lineMap_apply_module'] at hnn
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hnn
  have hm := relintIocM_pos P σ
  nlinarith
