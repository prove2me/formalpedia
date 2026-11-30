-- Prove2me | solution 1 for MetricMSO.weight_maskAssignment
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T06:59:17.355295+00:00
-- url     : https://prove2.me/submissions/185f211a-c75f-4c7e-b0f6-3b8fc353a88d

import Mathlib
import Definitions.hex_17.hex_e1.Def_MetricMSO_MembershipMask

namespace MetricMSO

variable {I : Instance} {rV rE : ℕ}

private theorem maskLeft (P : Finset (MembershipItem I rV rE)) (i : Fin rV) (v : Fin I.n) :
    v ∈ (maskAssignment P).1 i ↔ Sum.inl (i,v) ∈ P := by classical simp [maskAssignment]

private theorem maskRight (P : Finset (MembershipItem I rV rE)) (i : Fin rE) (e : Sym2 (Fin I.n)) :
    e ∈ (maskAssignment P).2 i ↔ ∃ he : e ∈ I.G.edgeSet, Sum.inr (i,⟨e,he⟩) ∈ P := by
  classical
  simp only [maskAssignment,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨⟨e,he⟩,h,rfl⟩
    exact ⟨he,h⟩
  · rintro ⟨he,h⟩
    exact ⟨⟨e,he⟩,h,rfl⟩

theorem maskAssignment_legal (P : Finset (MembershipItem I rV rE)) : edgeLegal (maskAssignment P) := by
  intro i e h
  exact ((maskRight P i e).mp h).choose

private theorem left_roundtrip (A : Assignment I rV rE) (h : edgeLegal A) :
    maskAssignment (assignmentMask A) = A := by
  classical
  apply Prod.ext
  · funext i
    ext v
    simp [maskLeft,assignmentMask]
  · funext i
    ext e
    rw [maskRight]
    simp only [assignmentMask,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun ⟨_,hh⟩ => hh, fun hh => ⟨h i e hh,hh⟩⟩

private theorem right_roundtrip (P : Finset (MembershipItem I rV rE)) :
    assignmentMask (maskAssignment P) = P := by
  classical
  ext x
  rcases x with ⟨i,v⟩|⟨i,⟨e,he⟩⟩
  · simp [assignmentMask,maskLeft]
  · simp [assignmentMask,maskRight,he]

/-- Legal tuples of free sets correspond bijectively to Boolean inclusion choices on
tagged vertex and edge coordinates. -/
noncomputable def assignmentMaskEquiv (I : Instance) (rV rE : ℕ) :
    {A : Assignment I rV rE // edgeLegal A} ≃ Finset (MembershipItem I rV rE) where
  toFun A := assignmentMask A.val
  invFun P := ⟨maskAssignment P,maskAssignment_legal P⟩
  left_inv A := Subtype.ext (left_roundtrip _ A.property)
  right_inv := right_roundtrip

/-- The bijection preserves the signed additive objective exactly. -/
theorem certified_weight_maskAssignment (w : Weights I rV rE) (P : Finset (MembershipItem I rV rE)) :
    weight w (maskAssignment P) = ∑ p ∈ P, itemWeight w p := by
  classical
  have all : P = Finset.univ.filter (fun x => x ∈ P) := by simp
  conv_rhs => rw [all]
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,weight,maskAssignment,Finset.sum_map,
    Function.Embedding.coe_subtype,Finset.sum_filter,itemWeight]

/-- Counting and optimization can use the same leaf assignments without counting
a second orientation of an undirected edge. -/
noncomputable def solutionMaskEquiv (I : Instance) (φ : Formula) (rV rE : ℕ) :
    ↥(Sol I φ rV rE) ≃ {P : Finset (MembershipItem I rV rE) // Sat I (maskAssignment P).toEnv φ} where
  toFun A := ⟨assignmentMask A.val, by
    rw [left_roundtrip A.val A.property.1]
    exact A.property.2⟩
  invFun P := ⟨maskAssignment P.val,maskAssignment_legal _,P.property⟩
  left_inv A := Subtype.ext (left_roundtrip _ A.property.1)
  right_inv P := Subtype.ext (right_roundtrip _)

theorem solution_masks_ncard (I : Instance) (φ : Formula) (rV rE : ℕ) :
    (Sol I φ rV rE).ncard =
      ({P : Finset (MembershipItem I rV rE) | Sat I (maskAssignment P).toEnv φ} : Set _).ncard := by
  exact Nat.card_congr (solutionMaskEquiv I φ rV rE)

end MetricMSO

open MetricMSO
open MetricMSO
variable {I : Instance} {rV rE : ℕ}

theorem solution (w : Weights I rV rE) (P : Finset (MembershipItem I rV rE)) :
    weight w (maskAssignment P) = ∑ p ∈ P, itemWeight w p := by
  apply MetricMSO.certified_weight_maskAssignment <;> assumption
