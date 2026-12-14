-- Prove2me | solution 1 for CoupledLayerCodes.balanced_surviving
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:31:48.458314+00:00
-- url     : https://prove2.me/submissions/4f19b9ff-f1d1-4d88-b497-881a2774e93d

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells
import Definitions.hex_3c.hex_1e.Def_CoupledLayerCodes_Balanced

open CoupledLayerCodes

namespace P2M_0d1f21a7

lemma sym1_add_left (a b c : Pauli1) : sym1 (a + b) c = sym1 a c + sym1 b c := by
  simp only [sym1, Prod.fst_add, Prod.snd_add]; ring

lemma sym1_add_right (a b c : Pauli1) : sym1 a (b + c) = sym1 a b + sym1 a c := by
  simp only [sym1, Prod.fst_add, Prod.snd_add]; ring

lemma sym1_zero_left (c : Pauli1) : sym1 0 c = 0 := by simp [sym1]

lemma sym1_zero_right (c : Pauli1) : sym1 c 0 = 0 := by simp [sym1]

lemma symp_zero_left {Ω : Type*} (R : Pauli Ω) : symp 0 R = 0 := by
  simp [symp]

lemma symp_add_left {Ω : Type*} (P P' R : Pauli Ω) :
    symp (P + P') R = symp P R + symp P' R := by
  unfold symp
  rw [Finsupp.sum_add_index']
  · intro q; exact sym1_zero_left _
  · intro q a b; exact sym1_add_left _ _ _

lemma symp_sum_left {Ω ι : Type*} (s : Finset ι) (P : ι → Pauli Ω) (R : Pauli Ω) :
    symp (∑ i ∈ s, P i) R = ∑ i ∈ s, symp (P i) R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symp_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, symp_add_left, ih]

lemma symp_add_right {Ω : Type*} (P R R' : Pauli Ω) :
    symp P (R + R') = symp P R + symp P R' := by
  unfold symp
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro q _
  rw [Finsupp.add_apply, sym1_add_right]

lemma symp_relabel_left {X Y : Type*} (σ : X → Y) (P : Pauli X) (R : Pauli Y) :
    symp (relabel σ P) R = P.sum (fun x a => sym1 a (R (σ x))) := by
  unfold symp relabel
  rw [Finsupp.sum_mapDomain_index]
  · intro q; exact sym1_zero_left _
  · intro q a b; exact sym1_add_left _ _ _

variable {G : Type} [Group G] {Q1 Q2 T S : Type}

lemma aux_aux_same (D : BCLData G Q1 Q2 T S) (s : S) (P P' : Pauli (D.Qa s)) :
    symp (D.aux s P) (D.aux s P') = symp P P' := by
  unfold BCLData.aux
  rw [symp_relabel_left]
  unfold symp relabel
  apply Finsupp.sum_congr
  intro x _
  rw [Finsupp.mapDomain_apply]
  intro y z hyz
  simpa using hyz

lemma aux_aux_ne (D : BCLData G Q1 Q2 T S) {s s' : S} (h : s ≠ s') (P : Pauli (D.Qa s))
    (P' : Pauli (D.Qa s')) :
    symp (D.aux s P) (D.aux s' P') = 0 := by
  unfold BCLData.aux
  rw [symp_relabel_left]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro x _
  unfold relabel
  beta_reduce
  rw [Finsupp.mapDomain_of_notMem_range, sym1_zero_right]
  rintro ⟨y, hy⟩
  simp only [Sum.inr.injEq, Sigma.mk.injEq] at hy
  exact h hy.1.symm

lemma aux_layerEmb (D : BCLData G Q1 Q2 T S) (s : S) (P : Pauli (D.Qa s))
    (P' : Pauli (Q1 × Q2)) :
    symp (D.aux s P) (D.layerEmb P') = 0 := by
  unfold BCLData.aux
  rw [symp_relabel_left]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro x _
  unfold BCLData.layerEmb relabel
  beta_reduce
  rw [Finsupp.mapDomain_of_notMem_range, sym1_zero_right]
  rintro ⟨y, hy⟩
  simp at hy

end P2M_0d1f21a7

open P2M_0d1f21a7

theorem solution {G Q1 Q2 T S : Type} [Group G] (D : BCLData G Q1 Q2 T S)
    (hD : D.IsValid) :
    (∀ (s : S) (Tf : Finset T), D.repS s = s →
      (∀ i, symp (∑ t ∈ Tf, D.h t) (D.e s i) = 0) →
      ∑ t ∈ Tf, D.aux s (D.Γ s (Sum.inl t)) ∈ D.switched) ∧
    (∀ Tf : Finset T, ∑ t ∈ Tf, D.h t = 0 →
      ∀ s, D.repS s = s → ∑ t ∈ Tf, D.aux s (D.Γ s (Sum.inl t)) ∈ D.switched) := by
  have key : ∀ (s : S) (Tf : Finset T), D.repS s = s →
      (∀ i, symp (∑ t ∈ Tf, D.h t) (D.e s i) = 0) →
      ∑ t ∈ Tf, D.aux s (D.Γ s (Sum.inl t)) ∈ D.switched := by
    intro s Tf hs hT
    have hCP : IsCommPreserving (Sum.elim D.h (D.e s)) (D.Γ s) :=
      (hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s hs).2.2
    apply Submodule.subset_span
    refine Or.inr ⟨?_, ?_⟩
    · apply Submodule.sum_mem
      intro t _
      apply Submodule.subset_span
      exact Or.inr ⟨s, t, hs, rfl⟩
    · rintro m ⟨s', i, -, rfl⟩
      rw [symp_sum_left]
      unfold BCLData.A
      by_cases hss : s = s'
      · subst hss
        have hcomm : ∀ t, symp (D.aux s (D.Γ s (Sum.inl t)))
            (D.aux s (D.Γ s (Sum.inr i)) +
              D.layerEmb (layerA D.act1 D.c D.rep2 D.elt2 (D.e s i) (D.f s))) =
            symp (D.h t) (D.e s i) := by
          intro t
          rw [symp_add_right, aux_aux_same, aux_layerEmb, add_zero]
          have := hCP (Sum.inl t) (Sum.inr i)
          simpa using this
        rw [Finset.sum_congr rfl (fun t _ => hcomm t), ← symp_sum_left]
        exact hT i
      · apply Finset.sum_eq_zero
        intro t _
        rw [symp_add_right, aux_aux_ne _ hss, aux_layerEmb, add_zero]
  refine ⟨key, ?_⟩
  intro Tf h0 s hs
  apply key s Tf hs
  intro i
  rw [h0, symp_zero_left]
