-- Prove2me | solution 1 for AeadNoLeaksBoringssl.codeOk_poly_hash_ad_internal
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-11T00:28:49.636247+00:00
-- url     : https://prove2.me/submissions/d14a49e3-b03c-494a-9432-c0b201043ff0

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Induction
import Mathlib.Tactic.Ring

section
section
/-! # Separation-logic heap algebra

Ported from google-deepmind/code-verification @ 8c8d371f (Apache-2.0),
`arm64-semantics/ProofLib/CoreLemmas.lean` and `ProofLib/SepLogic/Model.lean`: the plain lemmas
about `Heap.Disjoint`, `Heap.union`, `Heap.Matches` and `sepConj`, with ProofLib's custom simp
attributes removed. -/

set_option autoImplicit false

namespace Arm64

namespace SepProp
theorem satisfies_iff {P : SepProp} {m : Memory} :
    (m ⊨ P) ↔ ∃ h : Heap, P.holds h ∧ h.Matches m := Iff.rfl
theorem entails_iff {P Q : SepProp} : (P ⊢ Q) ↔ ∀ h : Heap, P.holds h → Q.holds h := Iff.rfl
theorem holds_emp_iff {h : Heap} : (emp : SepProp).holds h ↔ h = Heap.empty := Iff.rfl
theorem holds_sepConj_iff {P Q : SepProp} {h : Heap} :
    (P ∗ Q).holds h ↔
      ∃ h₁ h₂ : Heap, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ P.holds h₁ ∧ Q.holds h₂ := Iff.rfl
end SepProp

theorem holds_pointsTo8_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8 a v).holds h ↔ h = Heap.singleton a v := Iff.rfl
theorem holds_pointsTo8RO_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8RO a v).holds h ↔ h = Heap.singletonRO a v := Iff.rfl

namespace Heap

theorem Disjoint.symm {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) : h₂.Disjoint h₁ := by
  refine ⟨fun a => ?_, fun γ k => (hd.2.1 γ k).symm, fun γ k => (hd.2.2.1 γ k).symm,
    fun γ k oa v h => hd.2.2.2.1 γ k oa v h.symm, fun a => (hd.2.2.2.2 a).symm⟩
  rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr ⟨b, h2, h1⟩)

theorem Disjoint.of_phys_left {h₁ h₂ : Heap}
    (ha : h₁.auth = fun _ _ => none := by rfl)
    (hf : h₁.frag = fun _ _ => none := by rfl)
    (hp : ∀ a, h₁.phys a = none ∨ h₂.phys a = none ∨
      ∃ b, h₁.phys a = some (.ro b) ∧ h₂.phys a = some (.ro b))
    (hm : h₁.mapped = fun _ => false := by rfl) :
    h₁.Disjoint h₂ := by
  refine ⟨hp, fun γ k => Or.inl (congrFun (congrFun ha γ) k),
    fun γ k => Or.inl (congrFun (congrFun hf γ) k), fun γ k oa v h => ?_,
    fun a => Or.inl (congrFun hm a)⟩
  rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
  · rw [congrFun (congrFun ha γ) k] at h1; contradiction
  · rw [congrFun (congrFun hf γ) k] at h1; contradiction

@[simp]
theorem disjoint_empty_left (h : Heap) : Heap.empty.Disjoint h :=
  Disjoint.of_phys_left rfl rfl (fun _ => Or.inl rfl)

@[simp]
theorem disjoint_empty_right (h : Heap) : h.Disjoint Heap.empty :=
  (disjoint_empty_left h).symm

@[simp]
theorem union_empty_left (h : Heap) : Heap.empty.union h = h := by
  cases h; rfl

@[simp]
theorem union_empty_right (h : Heap) : h.union Heap.empty = h := by
  apply Heap.ext
  · funext a; dsimp [union, empty]; cases h.phys a <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.auth γ k <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.frag γ k <;> rfl
  · funext a; dsimp [union, empty]; cases h.mapped a <;> rfl

theorem union_comm_of_disjoint {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) :
    h₁.union h₂ = h₂.union h₁ := by
  apply Heap.ext
  · funext a; dsimp [union]
    rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
    · rw [h1]; cases h₂.phys a <;> rfl
    · rw [h2]; cases h₁.phys a <;> rfl
    · rw [h1, h2]
  · funext γ k; dsimp [union]
    rcases hd.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.auth γ k <;> rfl
    · rw [h2]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]
    rcases hd.2.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.frag γ k <;> rfl
    · rw [h2]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]
    rcases hd.2.2.2.2 a with h1 | h2
    · rw [h1]; cases h₂.mapped a <;> rfl
    · rw [h2]; cases h₁.mapped a <;> rfl

theorem union_assoc (h₁ h₂ h₃ : Heap) :
    (h₁.union h₂).union h₃ = h₁.union (h₂.union h₃) := by
  apply Heap.ext
  · funext a; dsimp [union]; cases h₁.phys a <;> rfl
  · funext γ k; dsimp [union]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]; cases h₁.mapped a <;> rfl

theorem disjoint_union_left {h₁ h₂ h₃ : Heap} (hd12 : h₁.Disjoint h₂) :
    (h₁.union h₂).Disjoint h₃ ↔ h₁.Disjoint h₃ ∧ h₂.Disjoint h₃ := by
  constructor
  · intro hd
    have hphys1 : ∀ a, h₁.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₁.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => exact Or.inl rfl
        | some c => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
    have hphys2 : ∀ a, h₂.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₂.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
        | some c =>
          rw [h] at hu
          rcases hd12.1 a with h1 | h2 | ⟨b', h1, h2⟩
          · rw [h] at h1; contradiction
          · exact Or.inl h2
          · rw [h1] at h; cases h; cases hu; exact Or.inr (Or.inr ⟨b, h2, h3⟩)
    have hauth1 : ∀ γ k, h₁.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hauth2 : ∀ γ k, h₂.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hfrag1 : ∀ γ k, h₁.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hfrag2 : ∀ γ k, h₂.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hcompat1 : ∀ γ k oa v,
        ((h₁.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₁.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      ·exact Or.inl ⟨by dsimp [union]; rw [ha], hf⟩
      · exact Or.inr ⟨ha, by dsimp [union]; rw [hf]⟩
    have hcompat2 : ∀ γ k oa v,
        ((h₂.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₂.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · rcases hd12.2.1 γ k with h1 | h2
        · exact Or.inl ⟨by dsimp [union]; rw [h1, ha], hf⟩
        · rw [ha] at h2; contradiction
      · rcases hd12.2.2.1 γ k with h1 | h2
        · exact Or.inr ⟨ha, by dsimp [union]; rw [h1, hf]⟩
        · rw [hf] at h2; contradiction
    have hmapped1 : ∀ a, h₁.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    have hmapped2 : ∀ a, h₂.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    exact ⟨⟨hphys1, hauth1, hfrag1, hcompat1, hmapped1⟩, ⟨hphys2, hauth2, hfrag2, hcompat2, hmapped2⟩⟩
  · rintro ⟨hd1, hd2⟩
    refine ⟨fun a => ?_, fun γ k => ?_, fun γ k => ?_, fun γ k oa v h => ?_, fun a => ?_⟩
    · dsimp [union]
      cases h : h₁.phys a with
      | none => exact hd2.1 a
      | some c =>
        rcases hd1.1 a with h1 | h3 | ⟨b, h1, h3⟩
        · rw [h] at h1; contradiction
        · exact Or.inr (Or.inl h3)
        · rw [h] at h1; exact Or.inr (Or.inr ⟨b, h1, h3⟩)
    · dsimp [union]
      cases h : h₁.auth γ k with
      | none => exact hd2.2.1 γ k
      | some oa =>
        rcases hd1.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · dsimp [union]
      cases h : h₁.frag γ k with
      | none => exact hd2.2.2.1 γ k
      | some v =>
        rcases hd1.2.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · dsimp [union] at ha
        cases h1 : h₁.auth γ k with
        | none =>
          rw [h1] at ha
          exact hd2.2.2.2.1 γ k oa v (Or.inl ⟨ha, hf⟩)
        | some oa' =>
          rw [h1] at ha; cases ha
          exact hd1.2.2.2.1 γ k oa v (Or.inl ⟨h1, hf⟩)
      · dsimp [union] at hf
        cases h1 : h₁.frag γ k with
        | none =>
          rw [h1] at hf
          exact hd2.2.2.2.1 γ k oa v (Or.inr ⟨ha, hf⟩)
        | some v' =>
          rw [h1] at hf; cases hf
          exact hd1.2.2.2.1 γ k oa v (Or.inr ⟨ha, h1⟩)
    · dsimp [union]
      cases h : h₁.mapped a with
      | false => exact hd2.2.2.2.2 a
      | true =>
        rcases hd1.2.2.2.2 a with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3

theorem disjoint_union_right {h₁ h₂ h₃ : Heap} (hd23 : h₂.Disjoint h₃) :
    h₁.Disjoint (h₂.union h₃) ↔ h₁.Disjoint h₂ ∧ h₁.Disjoint h₃ := by
  constructor
  · intro hd
    have hd' := (disjoint_union_left hd23).mp hd.symm
    exact ⟨hd'.1.symm, hd'.2.symm⟩
  · rintro ⟨hd1, hd2⟩
    exact ((disjoint_union_left hd23).mpr ⟨hd1.symm, hd2.symm⟩).symm

theorem GhostValid.of_union_left {h₁ h₂ : Heap} (hv : (h₁.union h₂).GhostValid) :
    h₁.GhostValid := by
  rcases hv with ⟨b, hb⟩
  refine ⟨b, fun γ hγ k => ?_⟩
  have ⟨hau, hfu⟩ := hb γ hγ k
  dsimp [Heap.union] at hau hfu
  constructor
  · cases h : h₁.auth γ k with
    | none => rfl
    | some _ => rw [h] at hau; contradiction
  · cases h : h₁.frag γ k with
    | none => rfl
    | some _ => rw [h] at hfu; contradiction

theorem Matches.of_union_left {h₁ h₂ : Heap} {m : Memory}
    (hm : (h₁.union h₂).Matches m) :
    h₁.Matches m :=
  ⟨fun a c h1 => hm.1 a c (by dsimp [Heap.union]; rw [h1]),
    GhostValid.of_union_left hm.2.1,
    fun a h1 => hm.2.2 a (by dsimp [Heap.union]; rw [h1, Bool.true_or])⟩

end Heap

theorem Entails.refl (P : SepProp) : P ⊢ P := SepProp.entails_iff.mpr fun _ h => h

theorem Satisfies.mono {P Q : SepProp} (h : P ⊢ Q) {m : Memory} (hm : m ⊨ P) : m ⊨ Q := by
  rcases SepProp.satisfies_iff.mp hm with ⟨hp, hP, hM⟩
  exact SepProp.satisfies_iff.mpr ⟨hp, SepProp.entails_iff.mp h hp hP, hM⟩











theorem sepConj_comm (P Q : SepProp) : (P ∗ Q) = (Q ∗ P) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, hp, hq⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hq, hp⟩
  · rintro ⟨h₁, h₂, hd, rfl, hq, hp⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hp, hq⟩



@[simp]
theorem sepConj_assoc (P Q R : SepProp) : ((P ∗ Q) ∗ R) = (P ∗ (Q ∗ R)) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁₂, h₃, hd12_3, rfl, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩
    have ⟨hd1_3, hd2_3⟩ := (Heap.disjoint_union_left hd1_2).mp hd12_3
    exact ⟨h₁, h₂.union h₃, (Heap.disjoint_union_right hd2_3).mpr ⟨hd1_2, hd1_3⟩,
      Heap.union_assoc h₁ h₂ h₃, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
  · rintro ⟨h₁, h₂₃, hd1_23, rfl, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
    have ⟨hd1_2, hd1_3⟩ := (Heap.disjoint_union_right hd2_3).mp hd1_23
    exact ⟨h₁.union h₂, h₃, (Heap.disjoint_union_left hd1_2).mpr ⟨hd1_3, hd2_3⟩,
      (Heap.union_assoc h₁ h₂ h₃).symm, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩

instance instAssociativeSepConj : Std.Associative SepProp.sepConj where
  assoc := sepConj_assoc

instance instCommutativeSepConj : Std.Commutative SepProp.sepConj where
  comm := sepConj_comm

theorem Satisfies.of_eq {P Q : SepProp} {m : Memory}
    (h : m ⊨ P) (heq : P = Q := by ac_rfl) : m ⊨ Q :=
  heq ▸ h

@[simp]
theorem emp_sepConj (P : SepProp) : (SepProp.emp ∗ P) = P := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_emp_iff]
  constructor
  · rintro ⟨h₁, h₂, _, rfl, rfl, hp⟩
    simpa using hp
  · intro hp
    exact ⟨Heap.empty, h, Heap.disjoint_empty_left h, (Heap.union_empty_left h).symm, rfl, hp⟩

@[simp]
theorem sepConj_emp (P : SepProp) : (P ∗ SepProp.emp) = P := by
  rw [sepConj_comm, emp_sepConj]


end Arm64

end
end

section
section
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

namespace Heap

theorem rw_phys_right_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₁.phys x = some (.rw b)) : h₂.phys x = none := by
  rcases hd.1 x with h | h | ⟨b', h1, _⟩
  · rw [hx] at h; cases h
  · exact h
  · rw [hx] at h1; cases h1

theorem rw_phys_left_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₂.phys x = some (.rw b)) : h₁.phys x = none :=
  rw_phys_right_none hd.symm hx

end Heap

/-! ## Memory facts about `write8` -/

namespace Memory

end Memory

namespace Heap

end Heap

/-! ## Byte slices as heaps -/

theorem bytes_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.rw bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singleton]
    | succ j =>
      have ih := bytes_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he
        have := Heap.rw_phys_left_none hd ih
        rw [he] at this; simp [Heap.singleton] at this
      rw [ha]
      simp only [Heap.union, Heap.singleton, hne, if_false, ih, List.getElem_cons_succ]

theorem bytesRO_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ᵣ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.ro bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8RO_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singletonRO]
    | succ j =>
      have ih := bytesRO_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      rw [ha]
      by_cases hne : a + 1#64 + BitVec.ofNat 64 j = a
      · -- both sides own the same read-only cell: the values agree by disjointness
        rcases hd.1 a with h0 | h0 | ⟨c, h1c, h2c⟩
        · simp [Heap.singletonRO] at h0
        · rw [← hne] at h0; rw [ih] at h0; cases h0
        · simp only [Heap.singletonRO, if_true, Option.some.injEq, HeapCell.ro.injEq] at h1c
          rw [← hne] at h2c; rw [ih] at h2c
          simp only [Option.some.injEq, HeapCell.ro.injEq] at h2c
          simp only [Heap.union, Heap.singletonRO, hne, if_true, List.getElem_cons_succ]
          rw [h1c, h2c]
      · simp only [Heap.union, Heap.singletonRO, hne, if_false, ih, List.getElem_cons_succ]

/-! ## Satisfaction-level reads and writes -/

theorem sat_bytes_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ m.perm (a + BitVec.ofNat 64 j) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

theorem sat_bytesRO_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ (m.perm (a + BitVec.ofNat 64 j)).r = true ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytesRO_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

/-! ## Splitting byte slices -/

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

end Arm64

end
end

section
section
/-! # Regions, existentials and pure facts

`memRegion a n` (a stack frame) is a byte slice of length `n` with unknown contents; pure
assertions and separating existentials move in and out of `⊨`. -/

set_option autoImplicit false

namespace Arm64

theorem sepConj_mono {P P' Q Q' : SepProp} (h1 : P ⊢ P') (h2 : Q ⊢ Q') : (P ∗ Q) ⊢ (P' ∗ Q') := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
  exact SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, h1 _ hp, h2 _ hq⟩

theorem sat_sep_mono {m : Memory} {P P' Q : SepProp} (hs : m ⊨ P ∗ Q) (h1 : P ⊢ P') :
    m ⊨ P' ∗ Q :=
  Satisfies.mono (sepConj_mono h1 (Entails.refl Q)) hs

theorem pure_sepConj_holds {φ : Prop} {P : SepProp} {h : Heap} :
    (⌜φ⌝ ∗ P).holds h ↔ φ ∧ P.holds h := by
  constructor
  · intro hh
    obtain ⟨h₁, h₂, _, rfl, ⟨rfl, hφ⟩, hp⟩ := SepProp.holds_sepConj_iff.mp hh
    exact ⟨hφ, by rw [Heap.union_empty_left]; exact hp⟩
  · rintro ⟨hφ, hp⟩
    exact SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, h, Heap.disjoint_empty_left h,
      (Heap.union_empty_left h).symm, ⟨rfl, hφ⟩, hp⟩

theorem sat_pure_sep {m : Memory} {φ : Prop} {P : SepProp} : (m ⊨ ⌜φ⌝ ∗ P) ↔ φ ∧ (m ⊨ P) := by
  constructor
  · intro hs
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    have := pure_sepConj_holds.mp hh
    exact ⟨this.1, SepProp.satisfies_iff.mpr ⟨h, this.2, hm⟩⟩
  · rintro ⟨hφ, hs⟩
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, pure_sepConj_holds.mpr ⟨hφ, hh⟩, hm⟩

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

end Arm64

end
end

section
section
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

theorem canRead_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, (m.perm (x + BitVec.ofNat 64 i)).r = true ∧
      m.isLazyFree (x + BitVec.ofNat 64 i) = false) → m.canRead x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canRead_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree] at ih ⊢
    simp only [Bool.and_eq_true] at ih
    simp [h0.1, h0.2, ih.1, ih.2]

end Arm64

end
end

section
section
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AeadNoLeaksFw


open Arm64

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

/-- `upd` at literal indices: `simp` decides the index comparison. -/
@[simp] theorem upd_apply {α : Type} (r : BitVec 5 → α) (i j : BitVec 5) (v : α) :
    upd r i v j = if j = i then v else r j := rfl

def mkS (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  { s0 with pc := pc, regs := ⟨r⟩, sp := sp, pstate := ps, mem := m, vregs := ⟨v⟩ }

section
variable (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
  (m : Memory) (v : BitVec 5 → BitVec 128)

@[simp] theorem mkS_pc : (mkS s0 pc r sp ps m v).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc r sp ps m v).sp = sp := rfl
@[simp] theorem mkS_mem : (mkS s0 pc r sp ps m v).mem = m := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc r sp ps m v).pstate = ps := rfl
@[simp] theorem mkS_status : (mkS s0 pc r sp ps m v).status = s0.status := rfl
@[simp] theorem mkS_spAligned : (mkS s0 pc r sp ps m v).spAligned = ((sp &&& 0b1111#64) == 0#64) := rfl

@[simp] theorem mkS_readGpr (i : BitVec 5) :
    (mkS s0 pc r sp ps m v).readReg64 (.gpr i) = if i = 31#5 then 0#64 else r i := by
  simp [mkS, State.readReg64, RegFile.read]
@[simp] theorem mkS_readSp : (mkS s0 pc r sp ps m v).readReg64 .sp = sp := rfl
@[simp] theorem mkS_readXzr : (mkS s0 pc r sp ps m v).readReg64 .xzr = 0#64 := rfl

@[simp] theorem mkS_writeGpr (i : BitVec 5) (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 (.gpr i) x =
      mkS s0 pc (if i = 31#5 then r else upd r i x) sp ps m v := by
  by_cases h : i = 31#5
  · simp [mkS, State.writeReg64, h]
  · simp [mkS, State.writeReg64, h, RegFile.write]; rfl
@[simp] theorem mkS_writeSp (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .sp x = mkS s0 pc r x ps m v := rfl
@[simp] theorem mkS_writeXzr (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .xzr x = mkS s0 pc r sp ps m v := rfl

@[simp] theorem mkS_advancePC : (mkS s0 pc r sp ps m v).advancePC = mkS s0 (pc + 4#64) r sp ps m v := rfl
@[simp] theorem mkS_setPC (q : BitVec 64) : (mkS s0 pc r sp ps m v).setPC q = mkS s0 q r sp ps m v := rfl
@[simp] theorem mkS_setPState (q : PState) :
    (mkS s0 pc r sp ps m v).setPState q = mkS s0 pc r sp q m v := rfl
@[simp] theorem mkS_setMem (q : Memory) : (mkS s0 pc r sp ps m v).setMem q = mkS s0 pc r sp ps q v := rfl

@[simp] theorem mkS_readV (i : BitVec 5) : (mkS s0 pc r sp ps m v).readVReg128 i = v i := rfl
@[simp] theorem mkS_writeV (i : BitVec 5) (x : BitVec 128) :
    (mkS s0 pc r sp ps m v).writeVReg128 i x = mkS s0 pc r sp ps m (upd v i x) := by
  simp only [mkS, State.writeVReg128, VRegFile.write]; rfl

end

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AeadNoLeaksFw

end
end

section
section
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj

/-! ## The CPU and the gate of an instruction

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` by a v2 run
(`Arm64.V2.Steps Arm64.V2.isa cpu`). Every
instruction executed through `Reach.mk` carries a `Gate`: the CPU has every capability bit
`V2.baseReqs` demands and the instruction is not the `MIDR_EL1` read; then the v2 step is the v1
step. The gate of a concrete instruction is discharged by `decide +kernel` against the list of bits
`CpuHas bits cpu` the proof assumes (once per proof, not per instruction). -/

/-- `cpu` reports every bit of `bits`. -/
def CpuHas (bits : List V2.HwcapBit) (cpu : V2.Cpu) : Prop := ∀ b ∈ bits, cpu.has b = true

theorem cpuHas_nil (cpu : V2.Cpu) : CpuHas [] cpu := fun _ h => nomatch h

/-- The v2 step of `i` on `cpu` is v1's. -/
def Gate (cpu : V2.Cpu) (i : Instr) : Prop :=
  cpu.hasAll (V2.baseReqs i) = true ∧ ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt

theorem Gate.of_has {bits : List V2.HwcapBit} {cpu : V2.Cpu} {i : Instr} (h : CpuHas bits cpu)
    (hs : ∀ b ∈ V2.baseReqs i, b ∈ bits) (hm : ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt) :
    Gate cpu i := by
  refine ⟨?_, hm⟩
  simp only [V2.Cpu.hasAll, List.all_eq_true]
  exact fun b hb => h b (hs b hb)

theorem fetchMem_of_v1' {prog : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : prog.fetchMem m pc = some i) : V2.fetchMem V2.isa prog m pc = some (.base i) := by
  unfold Program.fetchMem at h
  unfold V2.fetchMem V2.decode
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i h1 h2 h3
        simp [h1, h2, h3, h]

theorem v2_step_of_gate {cpu : V2.Cpu} {p : Program} {s : State} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i) :
    V2.Step V2.isa cpu p s (p.evalInst i s) := by
  have hx : V2.execDecoded cpu p (V2.Decoded.base (E := V2.isa) i) s = p.evalInst i s := by
    have hall : cpu.hasAll (V2.Decoded.base (E := V2.isa) i).reqs = true := hg.1
    simp only [V2.execDecoded, hall, if_true, V2.execBase]
    split
    · rename_i sysreg rt
      split
      · rename_i hm
        subst hm
        exact absurd rfl (hg.2 rt)
      · rfl
    · rfl
  rw [← hx]
  exact V2.Step.exec hrun (fetchMem_of_v1' hf)

def Reach (cpu : V2.Cpu) (p : Program) (s : State) (Q : State → Prop) : Prop :=
  ∃ sf, V2.Steps V2.isa cpu p s sf ∧ Q sf

theorem V2steps_trans' {cpu : V2.Cpu} {p : Program} {a b c : State}
    (h1 : V2.Steps V2.isa cpu p a b) (h2 : V2.Steps V2.isa cpu p b c) : V2.Steps V2.isa cpu p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact V2.Steps.step h (ih h2)

theorem Reach.done {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} (h : Q s) :
    Reach cpu p s Q :=
  ⟨s, V2.Steps.refl s, h⟩

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2, hq⟩

theorem Reach.steps {cpu : V2.Cpu} {p : Program} {s s' : State} {Q : State → Prop}
    (h2 : V2.Steps V2.isa cpu p s s')
    (h : Reach cpu p s' Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2steps_trans' h2 hst2, hq⟩

theorem Reach.mono {cpu : V2.Cpu} {p : Program} {s : State} {Q Q' : State → Prop}
    (h : Reach cpu p s Q) (hq : ∀ s, Q s → Q' s) : Reach cpu p s Q' := by
  obtain ⟨sf, hst2, h⟩ := h; exact ⟨sf, hst2, hq _ h⟩

theorem Reach.trans {cpu : V2.Cpu} {p : Program} {s : State} {M Q : State → Prop}
    (h : Reach cpu p s M) (hq : ∀ s, M s → Reach cpu p s Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, h⟩ := h; exact Reach.steps hst2 (hq _ h)

/-- One instruction whose result is already stated as an equation. -/
theorem Reach.step {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} {s' : State} (hrun : s0.status = .Running)
    (hf : p.fetchMem m pc = some i)
    (he : execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v) = s')
    (h : Reach cpu p s' Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q :=
  Reach.exec hrun hf hg (he ▸ h)

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Loops -/

end AeadNoLeaksFw

end
end

section
section
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `bsslAeadLib.program pl ex`. No hook has its entry point inside the text
block (`hook_none_in`); at an external function's address the hook is that function's
(`hook_extern`).

Instructions are fetched **through a code slice**, so that the 66,656-byte code list is traversed
once per function and never evaluated again:

```
theorem sl_foo : Slice 0x2a0 [0xd503245f#32, 0xb940f043#32, …] := by
  unfold Slice; decide +kernel
theorem f_2a4 (hP : …Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x2a4) = some (…) :=
  fetch_slice hP hCL sl_foo 1 0x2a4 (by rfl) (by decide) (by decide +kernel) (by rfl)
```
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  bsslAeadLib.program pl ex

theorem lib_text : bsslAeadLib.text = bsslAeadText := by
  unfold bsslAeadLib; rfl

theorem text_code : bsslAeadText.code = bsslAeadPlacedCode := by
  unfold bsslAeadText; rfl

theorem code_length : bsslAeadPlacedCode.length = 28888 := by decide +kernel

theorem text_length : bsslAeadLib.text.code.length = 28888 := by
  rw [lib_text, text_code, code_length]

theorem text_align : bsslAeadText.align = 64 := by unfold bsslAeadText; rfl

theorem patched_length_gen (blk : CodeBlock) (pl : Placement) :
    (blk.patched pl).length = 4 * (blk.code.length / 4) := by
  unfold CodeBlock.patched
  rw [List.length_flatMap]
  have : ∀ n, (List.map (fun j => (bytesOfWordLE (blk.patchedWord pl (4 * j))).length)
      (List.range n)).sum = 4 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [bytesOfWordLE, bytesLE]; omega
  exact this _

theorem patched_length (pl : Placement) :
    (bsslAeadLib.text.patched pl).length = 28888 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = bsslAeadLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

section
variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem cpuOk (h : EnvOk cpu env ex) : CpuOk cpu := h.1
theorem placeable (h : EnvOk cpu env ex) : bsslAeadLib.Placeable env.pl := h.2.1

end

theorem textPlaceable {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    bsslAeadText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    pl.base.toNat + 28888 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : bsslAeadLib.Placeable pl) (e : String)
    (he : e ∈ bsslAeadText.externs) : 28888 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((bsslAeadText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (bsslAeadText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : bsslAeadLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 28888) :
    (P pl ex).externAt? (pl.base + BitVec.ofNat 64 off) = none := by
  have e : (pl.base + BitVec.ofNat 64 off - pl.base).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [prog_externAt, e]
  rw [findSome_none, findSome_none]
  · rfl
  · intro x _; exact ite_self _
  · intro x hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    have := stub_far hP e' he'
    have hne : ((pl.ρ e' - pl.base).toNat == off) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hne, Bool.false_eq_true, ite_false]

/-! ## Fetch -/

theorem length_bytesOfWordLE (w : BitVec 32) : (bytesOfWordLE w).length = 4 := by
  simp [bytesOfWordLE, bytesLE]

theorem drop_take_flatMap_bytesOfWordLE {α : Type} (g : α → BitVec 32) :
    ∀ (L : List α) (j : Nat) (hj : j < L.length),
      ((L.flatMap fun a => bytesOfWordLE (g a)).drop (4 * j)).take 4 =
        bytesOfWordLE (g (L[j]'hj))
  | [], _, hj => by simp at hj
  | a :: L, 0, _ => by
    simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by simp [length_bytesOfWordLE])]
    exact List.take_of_length_le (by simp [length_bytesOfWordLE])
  | a :: L, j + 1, hj => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [show 4 * (j + 1) = (bytesOfWordLE (g a)).length + 4 * j by
          simp [length_bytesOfWordLE]; omega,
      ← List.drop_drop, List.drop_left]
    exact drop_take_flatMap_bytesOfWordLE g L j (by simp at hj; omega)

theorem take4_drop_patched {blk : CodeBlock} {pl : Placement} {off : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ blk.code.length) :
    ((blk.patched pl).drop off).take 4 = bytesOfWordLE (blk.patchedWord pl off) := by
  have hj : off / 4 < (List.range (blk.code.length / 4)).length := by
    simp only [List.length_range]; omega
  have h := drop_take_flatMap_bytesOfWordLE (fun j => blk.patchedWord pl (4 * j))
    (List.range (blk.code.length / 4)) (off / 4) hj
  rw [List.getElem_range, show 4 * (off / 4) = off by omega] at h
  exact h

theorem codeLoaded_cell {p : Program} {m : Memory} (h : p.CodeLoaded m) (i : Nat)
    (hi : i < p.code.length) :
    m.read8 (p.base + BitVec.ofNat 64 i) = p.code[i] ∧
    m.perm (p.base + BitVec.ofNat 64 i) = some Perm.rx := by
  unfold Program.CodeLoaded at h
  exact ⟨(h.2.2 i hi).1, (h.2.2 i hi).2.1⟩

/-- Byte `k < 4` of the word at aligned offset `off` of the placed code. -/
theorem read8_code {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) {off k : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 28888) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (bsslAeadLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 28888 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := bsslAeadLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((bsslAeadLib.text.patched pl).drop off).take 4)[k]'(by
        simp [List.length_take, List.length_drop, patched_length]; omega) := by
    simp only [List.getElem_take, List.getElem_drop, prog_code]
  rw [e1]
  simp only [ht, bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have : 8 * k + i < 32 := by omega
  simp [hi, this]; omega

/-- Fetch at an aligned offset of the block: decode of the relocated word. -/
theorem fetch_word {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 28888) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (bsslAeadText.patchedWord pl off) := by
  rw [← lib_text]
  have hb4 := base_mod4 hP
  have hnw := base_nowrap hP
  have hpc : (pl.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    have h2 : (pl.base.toNat + off) % 2 ^ 64 = pl.base.toNat + off := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  have r0 := read8_code hCL hal hlen (k := 0) (by omega)
  have r1 := read8_code hCL hal hlen (k := 1) (by omega)
  have r2 := read8_code hCL hal hlen (k := 2) (by omega)
  have r3 := read8_code hCL hal hlen (k := 3) (by omega)
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 28888 by omega), Option.isSome_none,
    Bool.false_eq_true, if_false, hpc, ne_eq, not_true_eq_false]
  generalize ha : pl.base + BitVec.ofNat 64 off = a at *
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at r0 r1 r2 r3
  have hx : m.canExec a 4 = true := by
    simp only [Memory.canExec, Memory.allPerm, BitVec.add_assoc, BitVec.reduceAdd]
    simp only [BitVec.add_zero] at r0
    simp [r0.2, r1.2, r2.2, r3.2, Perm.rx]
  simp only [hx, Bool.not_true, Bool.false_eq_true, if_false]
  congr 1
  simp only [Memory.read32]
  rw [r0.1, r1.1, r2.1, r3.1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem patchedWord_plain (pl : Placement) {off : Nat}
    (h : bsslAeadText.relocAt? off = none) :
    bsslAeadText.patchedWord pl off = bsslAeadText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (bsslAeadPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

theorem wordOfBytesLE_flatMap (W : List (BitVec 32)) (i : Nat) (hi : i < W.length)
    (code : List (BitVec 8)) (F : Nat)
    (h : (code.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE) :
    wordOfBytesLE code (F + 4 * i) = W[i] := by
  have h4 := drop_take_flatMap_bytesOfWordLE (fun w => w) W i hi
  rw [← h] at h4
  have hbyte : ∀ k, k < 4 → code.getD (F + 4 * i + k) 0#8 = (W[i]).extractLsb' (8 * k) 8 := by
    intro k hk
    have := congrArg (fun l : List (BitVec 8) => l[k]?) h4
    simp only [List.getElem?_take, List.getElem?_drop, if_pos hk,
      if_pos (show 4 * i + k < 4 * W.length by omega)] at this
    rw [List.getD_eq_getElem?_getD, Nat.add_assoc, this]
    have e : (bytesOfWordLE W[i])[k]? = some ((W[i]).extractLsb' (8 * k) 8) := by
      rw [List.getElem?_eq_getElem (by rw [length_bytesOfWordLE]; exact hk)]
      simp only [bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range, Option.some.injEq]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
      have : 8 * k + j < 32 := by omega
      simp [hj, this]; omega
    rw [e]; rfl
  have b0 := hbyte 0 (by omega)
  have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega)
  have b3 := hbyte 3 (by omega)
  rw [Nat.add_zero] at b0
  unfold wordOfBytesLE
  rw [b0, b1, b2, b3]
  generalize W[i] = w
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp

theorem wordAt_of_slice {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i : Nat)
    (hi : i < W.length) : bsslAeadText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 28888)
    (hr : bsslAeadText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (bsslAeadText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : bsslAeadText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name bsslAeadText.symbols = some off) :
    bsslAeadLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AeadNoLeaksFw

end
end

section
section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, if_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_sub_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_bitfield (op : BitfieldOp) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (immr imms : Nat) :
    execInstWithSvc svc (.bitfield .W64 op (.gpr d) (.gpr n) immr imms) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (evalBitfield .W64 op (r d) (r n) immr imms)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

theorem ex_extr (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) (lsb : Nat) :
    execInstWithSvc svc (.extr .W64 (.gpr d) (.gpr n) (.gpr k) lsb) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n ++ r k) >>> (lsb % 64)).truncate 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd, hn, hk]

theorem ex_cbz (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 false (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_b (off : BitVec 64) :
    execInstWithSvc svc (.b off) (mkS s0 pc r sp ps m v) = mkS s0 (pc + off) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ldrb_reg (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hr : m.canRead (r n + r k) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + r k)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hr, ht,
    hn, hk, Memory.readSized, AddrMode.baseReg, State.writeReg]

end exec

/-! ## Flags of `cmp` -/

end AeadNoLeaksFw

end
end

section
section
/-! # Relocated instructions: GOT accesses, `ADRP`+`ADD`, and direct branches

* `got_direct`, `got_load`: the two instructions `adrp xN, :got:sym; ldr xN, [xN, :got_lo12:sym]`,
  relaxed (`gotDirect`) or not, leave in `xN` the symbol's address, respectively the word of the GOT
  slot.
* `adrp_add`: an adjacent `adrp xN, sym; add xN, xN, :lo12:sym` pair, relaxed or not, leaves
  `sym + addend` in `xN`.
* `fetch_adrp`, `fetch_addlo`: the same two relocations when not adjacent.
* `fetch_bl`, `fetch_b`: a relocated `bl sym` / `b sym` branches to `sym`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

/-! ## Decoding by masks -/

/-! ## Page arithmetic -/

/-! ## The patched words decode -/

/-! ## Relocation entries of the block -/

/-! ## Branches -/

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

/-! ## GOT accesses -/

end AeadNoLeaksFw

end
end

section
section
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj

/-- The `n` little-endian bytes of `v`. -/
def leBytes {w : Nat} (n : Nat) (v : BitVec w) : List (BitVec 8) :=
  (List.range n).map fun i => v.extractLsb' (8 * i) 8

/-! ## Reading -/

/-- The bytes at `a` are `bs`, readable and not lazily freed. -/
def Readable (m : Memory) (a : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ (j : Nat) (hj : j < bs.length), m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧
    (m.perm (a + BitVec.ofNat 64 j)).r = true ∧ m.isLazyFree (a + BitVec.ofNat 64 j) = false

theorem readable_of_rw {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) : Readable m a bs := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := sat_bytes_read hs j hj
  exact ⟨h1, by rw [h2]; rfl, h3⟩

theorem readable_of_ro {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) : Readable m a bs :=
  fun j hj => sat_bytesRO_read hs j hj

theorem readable_of_bytesIn {m : Memory} {ro : Bool} {a : BitVec 64} {bs : List (BitVec 8)}
    {F : SepProp} (hs : m ⊨ ChachaPolyBoringsslV2.bytesIn ro a bs ∗ F) : Readable m a bs := by
  cases ro
  · exact readable_of_rw hs
  · exact readable_of_ro hs

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem canRead_slice {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true := by
  refine canRead_of fun i hi => ?_
  rw [add_add_ofNat]
  exact (h (off + i) (by omega)).2

theorem read8_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (j : Nat) (hj : j < bs.length) : m.read8 (a + BitVec.ofNat 64 j) = bs[j] := (h j hj).1

/-- Byte `j` of a `read64` is the memory byte at `a + j`. -/
theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.read64 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read64]
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 by rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp

theorem read64_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (j : Nat) (hj : j < 8) :
    (m.read64 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read64_byte _ _ _ hj, add_add_ofNat]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

theorem leBytes_length {w : Nat} (n : Nat) (v : BitVec w) : (leBytes n v).length = n := by
  simp [leBytes]

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

/-- The memory bytes `readBytes` returns are `bs` when they are readable as `bs`. -/
theorem readable_take_drop {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) : Readable m (a + BitVec.ofNat 64 off) ((bs.drop off).take n) := by
  intro j hj
  simp only [List.length_take, List.length_drop] at hj
  have := h (off + j) (by omega)
  rw [add_add_ofNat]
  simpa using this

end AeadNoLeaksFw

end
end

section
section
/-! # Entering a contract, calls, and returning

* `internalOk_of` / `publicOk_of`: reduce a judgment to a run from an entry state, with `EnvOk`
  unpacked and the library's read-only data objects (`roData`) held beside the frame.
* `done_of_mkS`: the final state of a run satisfies the judgment.
* `call_entry` / `call_internal`: a call (`bl`, `blr`, or a tail `b`) to a function through its
  contract is one step of the caller.
* `hook_entry`, `call_memcpy`/`call_memset`/`call_memcmp` specs: the same for a hooked external
  function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl
open VerifiedLibraries.Musl

/-! ## Judgments -/

/-- What the library lends every call beside the precondition: the read-only data objects and the
two weak GOT slots (`withData`). -/
def Lent (pl : Placement) : SepProp := roData pl ∗ weakGot pl

/-- The goal of a run: the final state of the subroutine entered at `s0` (a normal return). -/
def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ Lent pl ∗ R)

/-- The general goal of a run: any outcome the spec (with the lent data) allows. -/
def Outcome {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  SubroutineOutcome (withData pl spec) x R s0 sf

theorem outcome_of_done {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 sf : State} (h : Done pl spec x R s0 sf) : Outcome pl spec x R s0 sf :=
  Or.inl ⟨h.1, h.2.1, Satisfies.of_eq h.2.2 (by simp only [withData, Lent, sepConj_assoc])⟩

/-- The hypotheses of a run from the entry of a judgment: `EnvOk` unpacked by the caller (see
`Program`), the entry state running at `entry`, the precondition with `Lent` and the frame, the stack
aligned, the code loaded. -/
def EntryOk {α : Type} (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State))
    (entry : BitVec 64) (spec : Spec α) (x : α) (R : SepProp) (s0 : State) : Prop :=
  EnvOk cpu env ex ∧ s0.pc = entry ∧ s0.status = .Running ∧
    (s0.mem ⊨ spec.pre x s0 ∗ Lent env.pl ∗ R) ∧ (s0.sp &&& 0b1111#64) = 0#64 ∧
    (P env.pl ex).CodeLoaded s0.mem

/-- `codeOk` (bytes below `2^48`) from runs reaching any allowed outcome; the run may use `HeapOk`
of the precondition and the lent data (`UserSpace.within`). -/
theorem codeOk_of' {α : Type} {entry : Placement → BitVec 64} {spec : V2.Cpu → LibEnv → Spec α}
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (entry env.pl) (spec cpu env) x R s0 →
        (s0.mem ⊨ UserSpace.within ((spec cpu env).pre x s0 ∗ Lent env.pl) ∗ R) →
        Reach cpu (P env.pl ex) s0 (Outcome env.pl (spec cpu env) x R s0)) :
    codeOk entry spec := by
  intro cpu env ex hE x R s0 hpc hrun hpre hal hCL
  have hw : s0.mem ⊨ UserSpace.within ((spec cpu env).pre x s0 ∗ Lent env.pl) ∗ R := by
    simpa only [UserSpace.Spec.within, withData, Lent, sepConj_assoc] using hpre
  have h2 := sat_sep_mono hw (show UserSpace.within ((spec cpu env).pre x s0 ∗ Lent env.pl) ⊢
      ((spec cpu env).pre x s0 ∗ Lent env.pl) from SepProp.entails_iff.mpr fun _ hh => hh.1)
  obtain ⟨sf, hst, ho⟩ := h cpu env ex x R s0 ⟨hE, hpc, hrun,
    Satisfies.of_eq h2 (by simp only [sepConj_assoc]),
    by simpa [State.spAligned] using hal, hCL⟩ hw
  refine ⟨sf, hst, ?_⟩
  simpa only [Outcome, UserSpace.Spec.within, SubroutineOutcome] using ho

/-- `codeOk` from runs reaching a normal return. -/
theorem codeOk_of {α : Type} {entry : Placement → BitVec 64} {spec : V2.Cpu → LibEnv → Spec α}
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (entry env.pl) (spec cpu env) x R s0 →
        (s0.mem ⊨ UserSpace.within ((spec cpu env).pre x s0 ∗ Lent env.pl) ∗ R) →
        Reach cpu (P env.pl ex) s0 (Done env.pl (spec cpu env) x R s0)) :
    codeOk entry spec :=
  codeOk_of' fun cpu env ex x R s0 he hw =>
    Reach.mono (h cpu env ex x R s0 he hw) fun _ hd => outcome_of_done hd

/-! ## Calls -/

/-! ## Hooks -/

section
variable {env : LibEnv} {ex : String → Option (State → State)}

end

end AeadNoLeaksFw

end
end

section
section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj

/-- Low 64 bits. -/
def lo (v : BitVec 128) : BitVec 64 := v.extractLsb' 0 64
/-- High 64 bits. -/
def hi (v : BitVec 128) : BitVec 64 := v.extractLsb' 64 64
/-- The `PMULL` product. -/
def pm (a b : BitVec 64) : BitVec 128 := polyMul 64 a b

/-- `REV64` on one doubleword, 8-bit elements (as the semantics computes it). -/
def revD (d : BitVec 64) : BitVec 64 := Id.run do
  let mut acc : BitVec 64 := 0#64
  let m64 : BitVec 64 := (1#64 <<< 8) - 1#64
  for i in [0:8] do
    let elem := (d >>> (i * 8)) &&& m64
    acc := acc ||| (elem <<< ((8 - 1 - i) * 8))
  return acc

theorem lo_append (a b : BitVec 64) : lo (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_append (a b : BitVec 64) : hi (a ++ b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_lo_self (y : BitVec 128) : hi y ++ lo y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem trunc64_eq_lo (v : BitVec 128) : v.truncate 64 = lo v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, hi]

theorem ext8_eq (vm vn : BitVec 128) : ((vm ++ vn) >>> (8 * 8)).truncate 128 = lo vm ++ hi vn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, lo, hi, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-- `EOR Vd.16B, Vn.16B, Vm.16B`. -/
theorem ex_veor (d n k : BitVec 5) :
    execInstWithSvc svc (.simdThreeSame true true 0#2 k 3#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (v n ^^^ v k)) := by
  rw [← mkS_advancePC, ← mkS_writeV]; rfl

/-- `EXT Vd.16B, Vn.16B, Vm.16B, #i`. -/
theorem ex_ext (d n k : BitVec 5) (i : BitVec 4) :
    execInstWithSvc svc (.simdExt true k i n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m
        (upd v d (((v k ++ v n) >>> (i.toNat * 8)).truncate 128)) := by
  rw [← mkS_advancePC, ← mkS_writeV]
  simp [execInstWithSvc]

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

end exec

end AeadNoLeaksFw

end
end

section
section
/-! # Abstract states with `RegFile` / `VRegFile` (the pilot's style), over the framework

`mkS s0 pc m ps rf vf` is the entry state `s0` with `pc`, memory, flags, general and vector
registers replaced; `Reach cpu pl ex Q s`: from `s` the placed program reaches a state satisfying `Q`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj
open AeadNoLeaksFw (P)

/-! ## Abstract states -/

/-- The abstract state: `s0` with `pc`, memory, flags and both register files replaced. -/
def mkS (s0 : State) (pc : BitVec 64) (m : Memory) (ps : PState) (rf : RegFile) (vf : VRegFile) :
    State :=
  { s0 with pc := pc, mem := m, pstate := ps, regs := rf, vregs := vf }

section
variable (s0 : State) (pc : BitVec 64) (m : Memory) (ps : PState) (rf : RegFile) (vf : VRegFile)

@[simp] theorem mkS_mem : (mkS s0 pc m ps rf vf).mem = m := rfl
@[simp] theorem mkS_pc : (mkS s0 pc m ps rf vf).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc m ps rf vf).sp = s0.sp := rfl
@[simp] theorem mkS_status : (mkS s0 pc m ps rf vf).status = s0.status := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc m ps rf vf).pstate = ps := rfl
@[simp] theorem mkS_vregs : (mkS s0 pc m ps rf vf).vregs = vf := rfl
@[simp] theorem mkS_regs : (mkS s0 pc m ps rf vf).regs = rf := rfl

end

end ChachaPolyPort

end
end

section
section
/-! # One `Reach` transformer per instruction shape

Each `r_*` lemma reduces `Reach` at an abstract state to `Reach` at its successor, with the new
register value in a clean form (vector results through `Ghash.lo`/`hi`/`pm`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open AeadNoLeaksFw (P lo hi pm revD trunc64_eq_lo ext8_eq)

variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {Q : State → Prop} {s0 : State} {pc : BitVec 64} {m : Memory}
  {ps : PState} {rf : RegFile} {vf : VRegFile}


/-! ## Vector moves -/


/-! ## General-register steps of `aes_v8_encrypt` -/

/-! ## Naming values and reading register files -/

@[simp] theorem vread_write_same (vf : VRegFile) (i : BitVec 5) (v : BitVec 128) :
    (vf.write i v).read i = v := by simp [VRegFile.read, VRegFile.write]

@[simp] theorem vread_write_ne (vf : VRegFile) {i j : BitVec 5} (v : BitVec 128) (h : j ≠ i) :
    (vf.write i v).read j = vf.read j := by simp [VRegFile.read, VRegFile.write, h]

@[simp] theorem gread_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by simp [RegFile.read, RegFile.write]

@[simp] theorem gread_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : j ≠ i) :
    (rf.write i v).read j = rf.read j := by simp [RegFile.read, RegFile.write, h]

/-- Keeps the names that the `open … (…)` lines list reachable when a solution is pruned. -/
instance portKeep : Inhabited Unit :=
  have _ := (@AeadNoLeaksFw.lo, @AeadNoLeaksFw.hi, @AeadNoLeaksFw.pm, @AeadNoLeaksFw.revD)
  have _ := @AeadNoLeaksFw.trunc64_eq_lo
  have _ := @AeadNoLeaksFw.ext8_eq
  have _ := @AeadNoLeaksFw.lo_append
  have _ := @AeadNoLeaksFw.hi_append
  have _ := @AeadNoLeaksFw.hi_lo_self
  ⟨()⟩

end ChachaPolyPort

end
end

section
section
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open AeadNoLeaksFw (lo hi revD lo_append hi_append)

end ChachaPolyPort

end
end

section
section
/-! # The shared stepping library for Debian's AArch64 AES-GCM (everything)

Import this module, or the parts: `MkS` (abstract states), `Exec` (`Reach`, loop rules),
`Program` (environment, hooks, fetch through code slices), `Int` / `Vec` (instruction lemmas),
`Reloc` (relocated instructions), `Mem` (loads and stores in owned bytes), `Call` (judgments,
calls, hooks). Namespace `AeadNoLeaksFw` (heap and separation-logic lemmas are in `Arm64`). -/

end
end

section
section
/-! # The Poly1305 block multiplication of `chacha20_poly1305_armv8.pl`, as arithmetic

The macro `poly_mul` (26 instructions, registers `x8`–`x14`, `r = x16 + 2^64 x17`) multiplies the
accumulator `h = x8 + 2^64 x9 + 2^128 x10` by `r` and partially reduces modulo `2^130 - 5`.
`polyMulOut h0 h1 h2 r0 r1` is the triple it leaves in `x8, x9, x10`, written instruction by
instruction with the semantics' own `AddWithCarry64`; `polyMulOut_spec` says that its value is
`h * r - (2^130 - 5) * H` for some `H` and its top limb is at most `4`, when `h2 ≤ 7` and
`r0, r1 < 2^60` (a clamped `r`). -/

set_option autoImplicit false

namespace AeadNoLeaksFw

open Arm64

/-- `UMULH`. -/
def umulh (x y : BitVec 64) : BitVec 64 := ((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64

/-- `EXTR xd, xn, xm, #k` (64-bit): `((xn : xm) >> k)` truncated. -/
def extr64 (n m : BitVec 64) (k : Nat) : BitVec 64 := ((n ++ m) >>> (k % 64)).truncate 64

/-- Sum and carry of `ADDS`/`ADCS`/`ADC`. -/
def awc (x y : BitVec 64) (c : Bool) : BitVec 64 × Bool :=
  ((AddWithCarry64 x y c).1, (AddWithCarry64 x y c).2.c)

/-- The registers `(x8, x9, x10, x11, x12, x13, x14)` after `poly_mul`, from `h = (h0, h1, h2)`,
`r = (r0, r1)`. -/
def polyMulRegs (h0 h1 h2 r0 r1 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let x11 := h0 * r0
  let x12 := umulh h0 r0
  let x13 := h1 * r0
  let x14 := umulh h1 r0
  let a1 := awc x12 x13 false
  let x12 := a1.1
  let x13 := h2 * r0
  let x13 := (awc x13 x14 a1.2).1
  let x14 := h0 * r1
  let x8 := umulh h0 r1
  let a2 := awc x12 x14 false
  let x12 := a2.1
  let x14 := h1 * r1
  let x9 := umulh h1 r1
  let a3 := awc x14 x8 a2.2
  let x14 := a3.1
  let x10 := h2 * r1
  let x10 := (awc x10 x9 a3.2).1
  let a4 := awc x13 x14 false
  let x13 := a4.1
  let x14 := (awc x10 0#64 a4.2).1
  let x10 := x13 &&& 3#64
  let x8 := x13 &&& 0xfffffffffffffffc#64
  let x13 := extr64 x14 x13 2
  let a5 := awc x8 x11 false
  let x8 := a5.1
  let x11 := x14 >>> 2
  let x9 := (awc x14 x11 a5.2).1
  let a6 := awc x8 x13 false
  let x8 := a6.1
  let a7 := awc x9 x12 a6.2
  let x9 := a7.1
  let x10 := (awc x10 0#64 a7.2).1
  (x8, x9, x10, x11, x12, x13, x14)

/-! ## Nat facts of the operations -/

theorem awc_toNat (x y : BitVec 64) (c : Bool) :
    (awc x y c).1.toNat = (x.toNat + y.toNat + c.toNat) % 2 ^ 64 ∧
    (awc x y c).2 = decide (2 ^ 64 ≤ x.toNat + y.toNat + c.toNat) := by
  have hx := x.isLt; have hy := y.isLt
  simp only [awc, AddWithCarry64]
  cases c <;> simp [BitVec.toNat_add, BitVec.msb_eq_decide, BitVec.toNat_setWidth] <;> omega

theorem mul_toNat (x y : BitVec 64) : (x * y).toNat = x.toNat * y.toNat % 2 ^ 64 := by
  rw [BitVec.toNat_mul]

theorem umulh_toNat (x y : BitVec 64) : (umulh x y).toNat = x.toNat * y.toNat / 2 ^ 64 := by
  have hx := x.isLt; have hy := y.isLt
  have hp : x.toNat * y.toNat < 2 ^ 128 := by
    calc x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ 128 := by norm_num
  unfold umulh
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega),
    Nat.mod_eq_of_lt hp]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (by norm_num)]
  calc x.toNat * y.toNat < 2 ^ 128 := hp
    _ = 2 ^ 64 * 2 ^ 64 := by norm_num

theorem extr64_toNat (n m : BitVec 64) :
    (extr64 n m 2).toNat = m.toNat / 4 + 2 ^ 62 * (n.toNat % 4) := by
  have hn := n.isLt; have hm := m.isLt
  unfold extr64
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_append, Nat.shiftRight_eq_div_pow, Nat.reduceMod]
  rw [← Nat.shiftLeft_add_eq_or_of_lt hm, Nat.shiftLeft_eq]
  omega

theorem and3_toNat (x : BitVec 64) : (x &&& 3#64).toNat = x.toNat % 4 := by
  rw [BitVec.toNat_and, show (3#64).toNat = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem andn3_toNat (x : BitVec 64) :
    (x &&& 0xfffffffffffffffc#64).toNat = x.toNat - x.toNat % 4 := by
  have h := and3_toNat x
  have hd : (x &&& 0xfffffffffffffffc#64) &&& (x &&& 3#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    interval_cases i <;> simp
  have ho : (x &&& 0xfffffffffffffffc#64) ||| (x &&& 3#64) = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    interval_cases i <;> simp
  have e := BitVec.add_eq_or_of_and_eq_zero _ _ hd
  rw [ho] at e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, h] at this
  have h1 : (x &&& 0xfffffffffffffffc#64).toNat ≤ x.toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_left
  have hx := x.isLt
  have h4 : x.toNat % 4 ≤ x.toNat := Nat.mod_le _ _
  by_cases hc : (x &&& 0xfffffffffffffffc#64).toNat + x.toNat % 4 < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hc] at this; omega
  · exfalso
    have hm : (x &&& 0xfffffffffffffffc#64).toNat % 4 = 0 := by
      rw [BitVec.toNat_and]
      have : (x.toNat &&& (0xfffffffffffffffc#64).toNat) % 2 ^ 2 = 0 := by
        rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc,
          show ((0xfffffffffffffffc#64).toNat &&& 2 ^ 2 - 1) = 0 by decide, Nat.and_zero]
      simpa using this
    omega

theorem lsr2_toNat (x : BitVec 64) : (x >>> 2).toNat = x.toNat / 4 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

end AeadNoLeaksFw

namespace AeadNoLeaksFw

/-! ## The arithmetic, with the products as atoms -/

/-- Stage 1: the four limbs `x11, x12, x13, x14` hold `h * r` exactly. -/
theorem polyMul_limbs (P00 P01 P10 P11 P20 P21 : Nat)
    (b00 : P00 < 2 ^ 124) (b10 : P10 < 2 ^ 124) (b01 : P01 < 2 ^ 124) (b11 : P11 < 2 ^ 124)
    (b20 : P20 ≤ 7 * 2 ^ 60) (b21 : P21 ≤ 7 * 2 ^ 60)
    (x11 x12 x13 x14 x12b c1 x13b x13c x14b x8 x12c c2 x14c x9 x14d c3 x10 x10b x13d c4 x14e : Nat)
    (e1 : x11 = P00 % 2 ^ 64) (e2 : x12 = P00 / 2 ^ 64) (e3 : x13 = P10 % 2 ^ 64)
    (e4 : x14 = P10 / 2 ^ 64)
    (e5 : x12b = (x12 + x13) % 2 ^ 64) (e5c : c1 = (x12 + x13) / 2 ^ 64)
    (e6 : x13b = P20 % 2 ^ 64) (e7 : x13c = (x13b + x14 + c1) % 2 ^ 64)
    (e8 : x14b = P01 % 2 ^ 64) (e9 : x8 = P01 / 2 ^ 64)
    (e10 : x12c = (x12b + x14b) % 2 ^ 64) (e10c : c2 = (x12b + x14b) / 2 ^ 64)
    (e11 : x14c = P11 % 2 ^ 64) (e12 : x9 = P11 / 2 ^ 64)
    (e13 : x14d = (x14c + x8 + c2) % 2 ^ 64) (e13c : c3 = (x14c + x8 + c2) / 2 ^ 64)
    (e14 : x10 = P21 % 2 ^ 64) (e15 : x10b = (x10 + x9 + c3) % 2 ^ 64)
    (e16 : x13d = (x13c + x14d) % 2 ^ 64) (e16c : c4 = (x13c + x14d) / 2 ^ 64)
    (e17 : x14e = (x10b + 0 + c4) % 2 ^ 64) :
    x11 + 2 ^ 64 * x12c + 2 ^ 128 * x13d + 2 ^ 192 * x14e =
      P00 + 2 ^ 64 * (P10 + P01) + 2 ^ 128 * (P20 + P11) + 2 ^ 192 * P21 := by
  subst e1 e2 e3 e4 e5 e5c e6 e7 e8 e9 e10 e10c e11 e12 e13 e13c e14 e15 e16 e16c e17
  omega

/-- Stage 2: the partial reduction. `D = x11 + 2^64 x12 + 2^128 x13 + 2^192 x14` becomes
`x8 + 2^64 x9 + 2^128 x10 = D - (2^130 - 5) H` with `H = D / 2^130`, and `x10 ≤ 4` when `D` is
small enough. -/
theorem polyMul_reduce (x11 x12 x13 x14 : Nat) (b11 : x11 < 2 ^ 64) (b12 : x12 < 2 ^ 64)
    (b13 : x13 < 2 ^ 64) (b14 : x14 < 2 ^ 63 + 2 ^ 62)
    (x10 x8 x13b x8b c5 x11b x9 x8c c6 x9b c7 x10b : Nat)
    (f1 : x10 = x13 % 4) (f2 : x8 = x13 - x13 % 4) (f3 : x13b = x13 / 4 + 2 ^ 62 * (x14 % 4))
    (f4 : x8b = (x8 + x11) % 2 ^ 64) (f4c : c5 = (x8 + x11) / 2 ^ 64)
    (f5 : x11b = x14 / 4) (f6 : x9 = (x14 + x11b + c5) % 2 ^ 64)
    (f7 : x8c = (x8b + x13b) % 2 ^ 64) (f7c : c6 = (x8b + x13b) / 2 ^ 64)
    (f8 : x9b = (x9 + x12 + c6) % 2 ^ 64) (f8c : c7 = (x9 + x12 + c6) / 2 ^ 64)
    (f9 : x10b = (x10 + 0 + c7) % 2 ^ 64) :
    x10b ≤ 4 ∧
    x8c + 2 ^ 64 * x9b + 2 ^ 128 * x10b + (2 ^ 130 - 5) * (x13 / 4 + 2 ^ 62 * x14) =
      x11 + 2 ^ 64 * x12 + 2 ^ 128 * x13 + 2 ^ 192 * x14 := by
  have q4 := Nat.div_add_mod (x8 + x11) (2 ^ 64)
  have q7 := Nat.div_add_mod (x8b + x13b) (2 ^ 64)
  have q8 := Nat.div_add_mod (x9 + x12 + c6) (2 ^ 64)
  have m4 : (x8 + x11) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have m7 : (x8b + x13b) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have m8 : (x9 + x12 + c6) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  rw [← f4] at q4 m4; rw [← f4c] at q4
  rw [← f7] at q7 m7; rw [← f7c] at q7
  rw [← f8] at q8 m8; rw [← f8c] at q8
  have k13 := Nat.div_add_mod x13 4
  have k14 := Nat.div_add_mod x14 4
  have r13 : x13 % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have r14 : x14 % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [← f5] at k14
  have c5b : c5 ≤ 1 := by omega
  have e9 : x9 = x14 + x11b + c5 := by rw [f6]; exact Nat.mod_eq_of_lt (by omega)
  have c6b : c6 ≤ 1 := by omega
  have c7b : c7 ≤ 1 := by omega
  have e10 : x10b = x10 + c7 := by rw [f9]; exact Nat.mod_eq_of_lt (by omega)
  subst f1 f2 f3
  constructor
  · omega
  · omega

end AeadNoLeaksFw

namespace AeadNoLeaksFw

theorem awc_fst (x y : BitVec 64) (c : Bool) :
    (awc x y c).1.toNat = (x.toNat + y.toNat + c.toNat) % 2 ^ 64 := (awc_toNat x y c).1

theorem awc_snd (x y : BitVec 64) (c : Bool) :
    (awc x y c).2.toNat = (x.toNat + y.toNat + c.toNat) / 2 ^ 64 := by
  rw [(awc_toNat x y c).2]
  have hx := x.isLt; have hy := y.isLt
  have hc : c.toNat ≤ 1 := Bool.toNat_le c
  by_cases h : 2 ^ 64 ≤ x.toNat + y.toNat + c.toNat
  · simp only [h, decide_true, Bool.toNat_true]; omega
  · simp only [h, decide_false, Bool.toNat_false]; omega

/-- `poly_mul` on `h = (h0, h1, h2)` with `h2 ≤ 7` and a clamped `r = (r0, r1)` (both halves below
`2^60`): the result `(x8, x9, x10)` has `x10 ≤ 4` and differs from `h * r` by a multiple of
`2^130 - 5`. -/
theorem polyMulRegs_spec (h0 h1 h2 r0 r1 : BitVec 64) (hh2 : h2.toNat ≤ 7) (hr0 : r0.toNat < 2 ^ 60)
    (hr1 : r1.toNat < 2 ^ 60) :
    (polyMulRegs h0 h1 h2 r0 r1).2.2.1.toNat ≤ 4 ∧ ∃ H : Nat,
      (polyMulRegs h0 h1 h2 r0 r1).1.toNat + 2 ^ 64 * (polyMulRegs h0 h1 h2 r0 r1).2.1.toNat +
        2 ^ 128 * (polyMulRegs h0 h1 h2 r0 r1).2.2.1.toNat + (2 ^ 130 - 5) * H =
      (h0.toNat + 2 ^ 64 * h1.toNat + 2 ^ 128 * h2.toNat) * (r0.toNat + 2 ^ 64 * r1.toNat) := by
  have b0 := h0.isLt; have b1 := h1.isLt
  have P00 : h0.toNat * r0.toNat < 2 ^ 124 :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt b0) hr0 (by omega)) (by norm_num)
  have P10 : h1.toNat * r0.toNat < 2 ^ 124 :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt b1) hr0 (by omega)) (by norm_num)
  have P01 : h0.toNat * r1.toNat < 2 ^ 124 :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt b0) hr1 (by omega)) (by norm_num)
  have P11 : h1.toNat * r1.toNat < 2 ^ 124 :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt b1) hr1 (by omega)) (by norm_num)
  have P20 : h2.toNat * r0.toNat ≤ 7 * 2 ^ 60 := Nat.mul_le_mul hh2 (Nat.le_of_lt hr0)
  have P21 : h2.toNat * r1.toNat ≤ 7 * 2 ^ 60 := Nat.mul_le_mul hh2 (Nat.le_of_lt hr1)
  have p20 : (h2 * r0).toNat = h2.toNat * r0.toNat := by
    rw [mul_toNat]; exact Nat.mod_eq_of_lt (by omega)
  have p21 : (h2 * r1).toNat = h2.toNat * r1.toNat := by
    rw [mul_toNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [polyMulRegs]
  generalize ha1 : awc (umulh h0 r0) (h1 * r0) false = a1
  generalize ha2 : awc a1.1 (h0 * r1) false = a2
  generalize ha3 : awc (h1 * r1) (umulh h0 r1) a2.2 = a3
  generalize ha4 : awc (awc (h2 * r0) (umulh h1 r0) a1.2).1 a3.1 false = a4
  generalize hx14 : (awc (awc (h2 * r1) (umulh h1 r1) a3.2).1 0#64 a4.2).1 = x14
  generalize ha5 : awc (a4.1 &&& 0xfffffffffffffffc#64) (h0 * r0) false = a5
  generalize ha6 : awc a5.1 (extr64 x14 a4.1 2) false = a6
  generalize ha7 : awc (awc x14 (x14 >>> 2) a5.2).1 a2.1 a6.2 = a7
  -- stage 1
  have L := polyMul_limbs (h0.toNat * r0.toNat) (h0.toNat * r1.toNat) (h1.toNat * r0.toNat)
    (h1.toNat * r1.toNat) (h2.toNat * r0.toNat) (h2.toNat * r1.toNat) P00 P10 P01 P11 P20 P21
    (h0 * r0).toNat (umulh h0 r0).toNat (h1 * r0).toNat (umulh h1 r0).toNat a1.1.toNat a1.2.toNat
    (h2 * r0).toNat (awc (h2 * r0) (umulh h1 r0) a1.2).1.toNat (h0 * r1).toNat (umulh h0 r1).toNat
    a2.1.toNat a2.2.toNat (h1 * r1).toNat (umulh h1 r1).toNat a3.1.toNat a3.2.toNat
    (h2 * r1).toNat (awc (h2 * r1) (umulh h1 r1) a3.2).1.toNat a4.1.toNat a4.2.toNat x14.toNat
    (mul_toNat _ _) (umulh_toNat _ _) (mul_toNat _ _) (umulh_toNat _ _)
    (by rw [← ha1, awc_fst]; simp) (by rw [← ha1, awc_snd]; simp)
    (by rw [p20]; exact (Nat.mod_eq_of_lt (by omega)).symm) (awc_fst _ _ _)
    (mul_toNat _ _) (umulh_toNat _ _)
    (by rw [← ha2, awc_fst]; simp) (by rw [← ha2, awc_snd]; simp)
    (mul_toNat _ _) (umulh_toNat _ _)
    (by rw [← ha3, awc_fst]) (by rw [← ha3, awc_snd])
    (by rw [p21]; exact (Nat.mod_eq_of_lt (by omega)).symm) (awc_fst _ _ _)
    (by rw [← ha4, awc_fst]; simp) (by rw [← ha4, awc_snd]; simp)
    (by rw [← hx14, awc_fst]; simp)
  -- stage 2
  have b14 : x14.toNat < 2 ^ 63 + 2 ^ 62 := by omega
  have R := polyMul_reduce (h0 * r0).toNat a2.1.toNat a4.1.toNat x14.toNat (BitVec.isLt _)
    (BitVec.isLt _) (BitVec.isLt _) b14
    (a4.1 &&& 3#64).toNat (a4.1 &&& 0xfffffffffffffffc#64).toNat (extr64 x14 a4.1 2).toNat
    a5.1.toNat a5.2.toNat (x14 >>> 2).toNat (awc x14 (x14 >>> 2) a5.2).1.toNat a6.1.toNat a6.2.toNat
    a7.1.toNat a7.2.toNat (awc (a4.1 &&& 3#64) 0#64 a7.2).1.toNat
    (and3_toNat _) (andn3_toNat _) (extr64_toNat _ _)
    (by rw [← ha5, awc_fst]; simp) (by rw [← ha5, awc_snd]; simp)
    (lsr2_toNat _) (awc_fst _ _ _)
    (by rw [← ha6, awc_fst]; simp) (by rw [← ha6, awc_snd]; simp)
    (by rw [← ha7, awc_fst]) (by rw [← ha7, awc_snd])
    (by rw [awc_fst]; simp)
  refine ⟨R.1, a4.1.toNat / 4 + 2 ^ 62 * x14.toNat, ?_⟩
  rw [R.2, L]
  ring

end AeadNoLeaksFw

end
end

section
section
/-! # `poly_mul` as one step of a run

The 26 instructions of the `poly_mul` macro of `chacha20_poly1305_armv8.pl` (`polyMulWords`;
`mul`/`umulh`/`adds`/`adcs`/`adc`/`and`/`extr`/`lsr` on `x8`–`x14`, `r` in `x16`, `x17`), wherever
they are fetched (`hf`), take the registers `r` to `polyMulR r`: `x8, x9, x10` the reduced product
(`polyMulRegs`, whose arithmetic is `polyMulRegs_spec`), `x11`–`x14` scratch, every other register
unchanged (`polyMulR_other`). `reach_polyMul` is the step; `polyMul_acc` the value it leaves. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

open Arm64

/-- The machine words of `poly_mul`. -/
def polyMulWords : List (BitVec 32) :=
  [0x9b107d0b#32, 0x9bd07d0c#32, 0x9b107d2d#32, 0x9bd07d2e#32, 0xab0d018c#32, 0x9b107d4d#32,
   0x9a0e01ad#32, 0x9b117d0e#32, 0x9bd17d08#32, 0xab0e018c#32, 0x9b117d2e#32, 0x9bd17d29#32,
   0xba0801ce#32, 0x9b117d4a#32, 0x9a09014a#32, 0xab0e01ad#32, 0x9a1f014e#32, 0x924005aa#32,
   0x927ef5a8#32, 0x93cd09cd#32, 0xab0b0108#32, 0xd342fdcb#32, 0x9a0b01c9#32, 0xab0d0108#32,
   0xba0c0129#32, 0x9a1f014a#32]

/-- What `poly_mul` leaves in the registers `r'`, from `r`: `x8, x9, x10` the result of
`polyMulRegs` on `x8, x9, x10, x16, x17`, every register outside `x8`–`x14` unchanged. -/
def PolyMulOut (r r' : BitVec 5 → BitVec 64) : Prop :=
  let o := polyMulRegs (r 8#5) (r 9#5) (r 10#5) (r 16#5) (r 17#5)
  r' 8#5 = o.1 ∧ r' 9#5 = o.2.1 ∧ r' 10#5 = o.2.2.1 ∧
    ∀ i : BitVec 5, (i.toNat < 8 ∨ 14 < i.toNat) → r' i = r i

/-- The accumulator `x8 + 2^64 x9 + 2^128 x10` of a register file. -/
def accR (r : BitVec 5 → BitVec 64) : Nat :=
  (r 8#5).toNat + 2 ^ 64 * (r 9#5).toNat + 2 ^ 128 * (r 10#5).toNat

/-- `r = x16 + 2^64 x17`. -/
def keyR (r : BitVec 5 → BitVec 64) : Nat := (r 16#5).toNat + 2 ^ 64 * (r 17#5).toNat

/-- What `poly_mul` leaves: `x10 ≤ 4` and `acc' ≡ acc * r (mod 2^130 - 5)`. -/
theorem polyMul_acc {r r' : BitVec 5 → BitVec 64} (ho : PolyMulOut r r') (h10 : (r 10#5).toNat ≤ 7)
    (h16 : (r 16#5).toNat < 2 ^ 60) (h17 : (r 17#5).toNat < 2 ^ 60) :
    (r' 10#5).toNat ≤ 4 ∧ ∃ H : Nat, accR r' + (2 ^ 130 - 5) * H = accR r * keyR r := by
  obtain ⟨h1, H, h2⟩ := polyMulRegs_spec (r 8#5) (r 9#5) (r 10#5) (r 16#5) (r 17#5) h10 h16 h17
  obtain ⟨e8, e9, e10, -⟩ := ho
  refine ⟨by rw [e10]; exact h1, H, ?_⟩
  unfold accR keyR
  rw [e8, e9, e10]
  exact h2

/-! ## Instruction lemmas -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_mul (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.dataProc3 .W64 .MADD (.gpr d) (.gpr n) (.gpr k) .xzr)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n * r k)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hk]

theorem ex_umulh (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.dataProc3 .W64 .UMULH (.gpr d) (.gpr n) (.gpr k) .xzr)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (umulh (r n) (r k))) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, umulh, hd, hn, hk]

theorem ex_adds (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADDS (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (awc (r n) (r k) false).1) sp
        (AddWithCarry64 (r n) (r k) false).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc, hd, hn, hk]

theorem ex_adcs (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubCarry .W64 .ADDS (.gpr d) (.gpr n) (.gpr k))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (awc (r n) (r k) ps.c).1) sp
        (AddWithCarry64 (r n) (r k) ps.c).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc, hd, hn, hk]

theorem ex_adc (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubCarry .W64 .ADD (.gpr d) (.gpr n) (.gpr k))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (awc (r n) (r k) ps.c).1) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc, hd, hn, hk]

theorem ex_adc_xzr (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.addSubCarry .W64 .ADD (.gpr d) (.gpr n) .xzr)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (awc (r n) 0#64 ps.c).1) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc, hd, hn]

theorem ex_extr2 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.extr .W64 (.gpr d) (.gpr n) (.gpr k) 2) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (extr64 (r n) (r k) 2)) sp ps m v := by
  rw [ex_extr d n k hd hn hk]; rfl

theorem ex_lsr2 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 2 63) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n >>> 2)) sp ps m v := by
  rw [ex_bitfield .UBFM d n hd hn 2 63]
  rfl

theorem ex_mul_v (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    {x y : BitVec 64} (hx : r n = x) (hy : r k = y) :
    execInstWithSvc svc (.dataProc3 .W64 .MADD (.gpr d) (.gpr n) (.gpr k) .xzr)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd r d (x * y)) sp ps m v := by
  rw [ex_mul d n k hd hn hk, hx, hy]

theorem ex_umulh_v (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    {x y : BitVec 64} (hx : r n = x) (hy : r k = y) :
    execInstWithSvc svc (.dataProc3 .W64 .UMULH (.gpr d) (.gpr n) (.gpr k) .xzr)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd r d (umulh x y)) sp ps m v := by
  rw [ex_umulh d n k hd hn hk, hx, hy]

theorem ex_adds_v (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    {x y : BitVec 64} (hx : r n = x) (hy : r k = y) :
    execInstWithSvc svc (.addSubShift .W64 .ADDS (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (awc x y false).1) sp (AddWithCarry64 x y false).2 m v := by
  rw [ex_adds d n k hd hn hk, hx, hy]

theorem ex_adcs_v (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    {x y : BitVec 64} {c : Bool} (hx : r n = x) (hy : r k = y) (hc : ps.c = c) :
    execInstWithSvc svc (.addSubCarry .W64 .ADDS (.gpr d) (.gpr n) (.gpr k))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (awc x y c).1) sp (AddWithCarry64 x y c).2 m v := by
  rw [ex_adcs d n k hd hn hk, hx, hy, hc]

theorem ex_adc_v (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    {x y : BitVec 64} {c : Bool} (hx : r n = x) (hy : r k = y) (hc : ps.c = c) :
    execInstWithSvc svc (.addSubCarry .W64 .ADD (.gpr d) (.gpr n) (.gpr k))
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd r d (awc x y c).1) sp ps m v := by
  rw [ex_adc d n k hd hn hk, hx, hy, hc]

theorem ex_adc_xzr_v (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    {x : BitVec 64} {c : Bool} (hx : r n = x) (hc : ps.c = c) :
    execInstWithSvc svc (.addSubCarry .W64 .ADD (.gpr d) (.gpr n) .xzr)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd r d (awc x 0#64 c).1) sp ps m v := by
  rw [ex_adc_xzr d n hd hn, hx, hc]

theorem ex_and_v (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64)
    {x : BitVec 64} (hx : r n = x) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (x &&& mask)) sp ps m v := by
  rw [ex_and_imm d n hd hn mask, hx]

theorem ex_extr2_v (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    {x y : BitVec 64} (hx : r n = x) (hy : r k = y) :
    execInstWithSvc svc (.extr .W64 (.gpr d) (.gpr n) (.gpr k) 2) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (extr64 x y 2)) sp ps m v := by
  rw [ex_extr2 d n k hd hn hk, hx, hy]

theorem ex_lsr2_v (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) {x : BitVec 64} (hx : r n = x) :
    execInstWithSvc svc (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 2 63) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (x >>> 2)) sp ps m v := by
  rw [ex_lsr2 d n hd hn, hx]

end exec

/-! ## The step -/

theorem pc4k (pc : BitVec 64) (k : Nat) :
    pc + BitVec.ofNat 64 (4 * k) + 4#64 = pc + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc, show 4 * (k + 1) = 4 * k + 4 by omega, BitVec.ofNat_add]

section run
variable {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64} {sp : BitVec 64}
  {m : Memory} {v : BitVec 5 → BitVec 128}

theorem pm_go (hrun : s0.status = .Running)
    (hf : ∀ k, k < 26 → p.fetchMem m (pc + BitVec.ofNat 64 (4 * k)) = (polyMulWords[k]?).bind decode)
    {k : Nat} (hk : k < 26) {r : BitVec 5 → BitVec 64} {ps : PState} {Q : State → Prop}
    (ins : Instr) (hd : (polyMulWords[k]?).bind decode = some ins) {s' : State}
    (he : execInstWithSvc (evalSvc p.svc) ins (mkS s0 (pc + BitVec.ofNat 64 (4 * k)) r sp ps m v) = s')
    (h : Reach cpu p s' Q)
    (hg : Gate cpu ins := by
      exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 (pc + BitVec.ofNat 64 (4 * k)) r sp ps m v) Q :=
  Reach.step hrun ((hf k hk).trans hd) he h hg

/-- `poly_mul`, fetched at `pc`, takes `r` to registers `r'` with `PolyMulOut r r'` and leaves at
`pc + 104`. -/
theorem reach_polyMul (hrun : s0.status = .Running)
    (hf : ∀ k, k < 26 → p.fetchMem m (pc + BitVec.ofNat 64 (4 * k)) = (polyMulWords[k]?).bind decode)
    (r : BitVec 5 → BitVec 64) (ps : PState) {Q : State → Prop}
    (hQ : ∀ r' ps', PolyMulOut r r' → Q (mkS s0 (pc + 104#64) r' sp ps' m v)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q := by
  have e0 : pc = pc + BitVec.ofNat 64 (4 * 0) := by simp
  rw [e0]
  generalize h0e : r 8#5 = h0
  generalize h1e : r 9#5 = h1
  generalize h2e : r 10#5 = h2
  generalize r0e : r 16#5 = r0
  generalize r1e : r 17#5 = r1
  obtain ⟨T0, hT0⟩ : ∃ t, h0 * r0 = t := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ t, umulh h0 r0 = t := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ t, h1 * r0 = t := ⟨_, rfl⟩
  obtain ⟨T3, hT3⟩ : ∃ t, umulh h1 r0 = t := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ t, awc T1 T2 false = t := ⟨_, rfl⟩
  obtain ⟨T4, hT4⟩ : ∃ t, h2 * r0 = t := ⟨_, rfl⟩
  obtain ⟨T5, hT5⟩ : ∃ t, (awc T4 T3 A1.2).1 = t := ⟨_, rfl⟩
  obtain ⟨T6, hT6⟩ : ∃ t, h0 * r1 = t := ⟨_, rfl⟩
  obtain ⟨T7, hT7⟩ : ∃ t, umulh h0 r1 = t := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ t, awc A1.1 T6 false = t := ⟨_, rfl⟩
  obtain ⟨T8, hT8⟩ : ∃ t, h1 * r1 = t := ⟨_, rfl⟩
  obtain ⟨T9, hT9⟩ : ∃ t, umulh h1 r1 = t := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ t, awc T8 T7 A2.2 = t := ⟨_, rfl⟩
  obtain ⟨T10, hT10⟩ : ∃ t, h2 * r1 = t := ⟨_, rfl⟩
  obtain ⟨T11, hT11⟩ : ∃ t, (awc T10 T9 A3.2).1 = t := ⟨_, rfl⟩
  obtain ⟨A4, hA4⟩ : ∃ t, awc T5 A3.1 false = t := ⟨_, rfl⟩
  obtain ⟨T12, hT12⟩ : ∃ t, (awc T11 0#64 A4.2).1 = t := ⟨_, rfl⟩
  obtain ⟨T13, hT13⟩ : ∃ t, A4.1 &&& 3#64 = t := ⟨_, rfl⟩
  obtain ⟨T14, hT14⟩ : ∃ t, A4.1 &&& 0xfffffffffffffffc#64 = t := ⟨_, rfl⟩
  obtain ⟨T15, hT15⟩ : ∃ t, extr64 T12 A4.1 2 = t := ⟨_, rfl⟩
  obtain ⟨A5, hA5⟩ : ∃ t, awc T14 T0 false = t := ⟨_, rfl⟩
  obtain ⟨T16, hT16⟩ : ∃ t, T12 >>> 2 = t := ⟨_, rfl⟩
  obtain ⟨T17, hT17⟩ : ∃ t, (awc T12 T16 A5.2).1 = t := ⟨_, rfl⟩
  obtain ⟨A6, hA6⟩ : ∃ t, awc A5.1 T15 false = t := ⟨_, rfl⟩
  obtain ⟨A7, hA7⟩ : ∃ t, awc T17 A2.1 A6.2 = t := ⟨_, rfl⟩
  obtain ⟨T18, hT18⟩ : ∃ t, (awc T13 0#64 A7.2).1 = t := ⟨_, rfl⟩
  have fc : ∀ (x y : BitVec 64) (c : Bool) (A : BitVec 64 × Bool), awc x y c = A →
      (AddWithCarry64 x y c).2.c = A.2 := by
    intro x y c A h; rw [← h]; rfl
  have f1 : ∀ (x y : BitVec 64) (c : Bool) (A : BitVec 64 × Bool), awc x y c = A →
      (awc x y c).1 = A.1 := by
    intro x y c A h; rw [h]
  refine pm_go hrun hf (k := 0) (by omega) _ (by decide)
    (ex_mul_v 11#5 8#5 16#5 (by decide) (by decide) (by decide) (x := h0) (y := r0) (by simp [upd_apply, h0e]) (by simp [upd_apply, r0e])) ?_
  rw [pc4k, hT0]
  refine pm_go hrun hf (k := 1) (by omega) _ (by decide)
    (ex_umulh_v 12#5 8#5 16#5 (by decide) (by decide) (by decide) (x := h0) (y := r0) (by simp [upd_apply, h0e]) (by simp [upd_apply, r0e])) ?_
  rw [pc4k, hT1]
  refine pm_go hrun hf (k := 2) (by omega) _ (by decide)
    (ex_mul_v 13#5 9#5 16#5 (by decide) (by decide) (by decide) (x := h1) (y := r0) (by simp [upd_apply, h1e]) (by simp [upd_apply, r0e])) ?_
  rw [pc4k, hT2]
  refine pm_go hrun hf (k := 3) (by omega) _ (by decide)
    (ex_umulh_v 14#5 9#5 16#5 (by decide) (by decide) (by decide) (x := h1) (y := r0) (by simp [upd_apply, h1e]) (by simp [upd_apply, r0e])) ?_
  rw [pc4k, hT3]
  refine pm_go hrun hf (k := 4) (by omega) _ (by decide)
    (ex_adds_v 12#5 12#5 13#5 (by decide) (by decide) (by decide) (x := T1) (y := T2) (by simp [upd_apply]) (by simp [upd_apply])) ?_
  rw [pc4k, hA1]
  refine pm_go hrun hf (k := 5) (by omega) _ (by decide)
    (ex_mul_v 13#5 10#5 16#5 (by decide) (by decide) (by decide) (x := h2) (y := r0) (by simp [upd_apply, h2e]) (by simp [upd_apply, r0e])) ?_
  rw [pc4k, hT4]
  refine pm_go hrun hf (k := 6) (by omega) _ (by decide)
    (ex_adc_v 13#5 13#5 14#5 (by decide) (by decide) (by decide) (x := T4) (y := T3) (c := A1.2) (by simp [upd_apply]) (by simp [upd_apply]) (fc _ _ _ _ hA1)) ?_
  rw [pc4k, hT5]
  refine pm_go hrun hf (k := 7) (by omega) _ (by decide)
    (ex_mul_v 14#5 8#5 17#5 (by decide) (by decide) (by decide) (x := h0) (y := r1) (by simp [upd_apply, h0e]) (by simp [upd_apply, r1e])) ?_
  rw [pc4k, hT6]
  refine pm_go hrun hf (k := 8) (by omega) _ (by decide)
    (ex_umulh_v 8#5 8#5 17#5 (by decide) (by decide) (by decide) (x := h0) (y := r1) (by simp [upd_apply, h0e]) (by simp [upd_apply, r1e])) ?_
  rw [pc4k, hT7]
  refine pm_go hrun hf (k := 9) (by omega) _ (by decide)
    (ex_adds_v 12#5 12#5 14#5 (by decide) (by decide) (by decide) (x := A1.1) (y := T6) (by simp [upd_apply]) (by simp [upd_apply])) ?_
  rw [pc4k, hA2]
  refine pm_go hrun hf (k := 10) (by omega) _ (by decide)
    (ex_mul_v 14#5 9#5 17#5 (by decide) (by decide) (by decide) (x := h1) (y := r1) (by simp [upd_apply, h1e]) (by simp [upd_apply, r1e])) ?_
  rw [pc4k, hT8]
  refine pm_go hrun hf (k := 11) (by omega) _ (by decide)
    (ex_umulh_v 9#5 9#5 17#5 (by decide) (by decide) (by decide) (x := h1) (y := r1) (by simp [upd_apply, h1e]) (by simp [upd_apply, r1e])) ?_
  rw [pc4k, hT9]
  refine pm_go hrun hf (k := 12) (by omega) _ (by decide)
    (ex_adcs_v 14#5 14#5 8#5 (by decide) (by decide) (by decide) (x := T8) (y := T7) (c := A2.2) (by simp [upd_apply]) (by simp [upd_apply]) (fc _ _ _ _ hA2)) ?_
  rw [pc4k, hA3]
  refine pm_go hrun hf (k := 13) (by omega) _ (by decide)
    (ex_mul_v 10#5 10#5 17#5 (by decide) (by decide) (by decide) (x := h2) (y := r1) (by simp [upd_apply, h2e]) (by simp [upd_apply, r1e])) ?_
  rw [pc4k, hT10]
  refine pm_go hrun hf (k := 14) (by omega) _ (by decide)
    (ex_adc_v 10#5 10#5 9#5 (by decide) (by decide) (by decide) (x := T10) (y := T9) (c := A3.2) (by simp [upd_apply]) (by simp [upd_apply]) (fc _ _ _ _ hA3)) ?_
  rw [pc4k, hT11]
  refine pm_go hrun hf (k := 15) (by omega) _ (by decide)
    (ex_adds_v 13#5 13#5 14#5 (by decide) (by decide) (by decide) (x := T5) (y := A3.1) (by simp [upd_apply]) (by simp [upd_apply])) ?_
  rw [pc4k, hA4]
  refine pm_go hrun hf (k := 16) (by omega) _ (by decide)
    (ex_adc_xzr_v 14#5 10#5 (by decide) (by decide) (x := T11) (c := A4.2) (by simp [upd_apply]) (fc _ _ _ _ hA4)) ?_
  rw [pc4k, hT12]
  refine pm_go hrun hf (k := 17) (by omega) _ (by decide)
    (ex_and_v 10#5 13#5 (by decide) (by decide) 3#64 (x := A4.1) (by simp [upd_apply])) ?_
  rw [pc4k, hT13]
  refine pm_go hrun hf (k := 18) (by omega) _ (by decide)
    (ex_and_v 8#5 13#5 (by decide) (by decide) 0xfffffffffffffffc#64 (x := A4.1) (by simp [upd_apply])) ?_
  rw [pc4k, hT14]
  refine pm_go hrun hf (k := 19) (by omega) _ (by decide)
    (ex_extr2_v 13#5 14#5 13#5 (by decide) (by decide) (by decide) (x := T12) (y := A4.1) (by simp [upd_apply]) (by simp [upd_apply])) ?_
  rw [pc4k, hT15]
  refine pm_go hrun hf (k := 20) (by omega) _ (by decide)
    (ex_adds_v 8#5 8#5 11#5 (by decide) (by decide) (by decide) (x := T14) (y := T0) (by simp [upd_apply]) (by simp [upd_apply])) ?_
  rw [pc4k, hA5]
  refine pm_go hrun hf (k := 21) (by omega) _ (by decide)
    (ex_lsr2_v 11#5 14#5 (by decide) (by decide) (x := T12) (by simp [upd_apply])) ?_
  rw [pc4k, hT16]
  refine pm_go hrun hf (k := 22) (by omega) _ (by decide)
    (ex_adc_v 9#5 14#5 11#5 (by decide) (by decide) (by decide) (x := T12) (y := T16) (c := A5.2) (by simp [upd_apply]) (by simp [upd_apply]) (fc _ _ _ _ hA5)) ?_
  rw [pc4k, hT17]
  refine pm_go hrun hf (k := 23) (by omega) _ (by decide)
    (ex_adds_v 8#5 8#5 13#5 (by decide) (by decide) (by decide) (x := A5.1) (y := T15) (by simp [upd_apply]) (by simp [upd_apply])) ?_
  rw [pc4k, hA6]
  refine pm_go hrun hf (k := 24) (by omega) _ (by decide)
    (ex_adcs_v 9#5 9#5 12#5 (by decide) (by decide) (by decide) (x := T17) (y := A2.1) (c := A6.2) (by simp [upd_apply]) (by simp [upd_apply]) (fc _ _ _ _ hA6)) ?_
  rw [pc4k, hA7]
  refine pm_go hrun hf (k := 25) (by omega) _ (by decide)
    (ex_adc_xzr_v 10#5 10#5 (by decide) (by decide) (x := T13) (c := A7.2) (by simp [upd_apply]) (fc _ _ _ _ hA7)) ?_
  rw [pc4k, hT18]
  refine Reach.done ?_
  have epc : pc + BitVec.ofNat 64 (4 * (25 + 1)) = pc + 104#64 := rfl
  rw [epc]
  refine hQ _ _ ⟨?_, ?_, ?_, ?_⟩
  · rw [h0e, h1e, h2e, r0e, r1e]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, polyMulRegs]
    subst hA6 hA5 hT15 hT14 hT12 hA4 hT11 hT10 hA3 hT9 hT8 hA2 hT7 hT6 hT5 hT4 hA1 hT3 hT2 hT1 hT0
    rfl
  · rw [h0e, h1e, h2e, r0e, r1e]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, polyMulRegs]
    subst hA7 hT17 hA6 hT16 hA5 hT15 hT14 hT12 hA4 hT11 hT10 hA3 hT9 hT8 hA2 hT7 hT6 hT5 hT4 hA1 hT3 hT2 hT1 hT0
    rfl
  · rw [h0e, h1e, h2e, r0e, r1e]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, polyMulRegs]
    subst hT18 hA7 hT17 hA6 hT16 hA5 hT15 hT14 hT13 hT12 hA4 hT11 hT10 hA3 hT9 hT8 hA2 hT7 hT6 hT5 hT4 hA1 hT3 hT2 hT1 hT0
    rfl
  · intro i hi
    have : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat ≤ 14 → i ≠ k := by
      rintro k h1 h2 rfl; omega
    simp only [upd_apply, if_neg (this 8#5 (by decide) (by decide)),
      if_neg (this 9#5 (by decide) (by decide)), if_neg (this 10#5 (by decide) (by decide)),
      if_neg (this 11#5 (by decide) (by decide)), if_neg (this 12#5 (by decide) (by decide)),
      if_neg (this 13#5 (by decide) (by decide)), if_neg (this 14#5 (by decide) (by decide))]

end run

end AeadNoLeaksFw

end
end

section
section
/-! # Instructions of `.Lpoly_hash_ad_internal` not in the framework -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK0.HashAd

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_cbnz (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + 4#64 else pc + off) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

theorem ex_ldp64_post_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (han : a ≠ n) (hbn : b ≠ n) (off : BitVec 64) (hr1 : m.canRead (r n) 8 = true)
    (hr2 : m.canRead (r n + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd (upd r n (r n + off)) a (m.read64 (r n))) b (m.read64 (r n + 8#64)))
        sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr1, hr2, ha, hb, hn,
    han, hbn, Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_subs_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp
        (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

/-- `INS Vd.B[0], Wn`. -/
theorem ex_ins_b0 (d n : BitVec 5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.simdInsDup true false 1#5 3#4 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m
        (upd v d ((v d &&& ~~~0xff#128) ||| ((r n).zeroExtend 128 &&& 0xff#128))) := by
  rw [← mkS_advancePC, ← mkS_writeV]
  simp [execInstWithSvc, State.readReg64, Reg.fromZRBits, hn]
  rfl

/-- `UMOV Xd, Vn.D[0]` / `MOV Xd, Vn.D[1]`. -/
theorem ex_umov_d0 (d n : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.simdInsDup true false 8#5 7#4 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (lo (v n))) sp ps m v := by
  simp [execInstWithSvc, getSimdLane, lo, State.writeReg, Reg.fromZRBits, hd]
  have h1 : (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  rw [h1, BitVec.and_allOnes]
  congr 2

theorem ex_umov_d1 (d n : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.simdInsDup true false 24#5 7#4 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (hi (v n))) sp ps m v := by
  simp [execInstWithSvc, getSimdLane, hi, State.writeReg, Reg.fromZRBits, hd]
  have h1 : (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  rw [h1, BitVec.and_allOnes]
  congr 2

end exec

end AeadNoLeaksK0.HashAd

end
end

section
section
/-! # The arithmetic of `.Lpoly_hash_ad_internal`

RFC 8439's loop by 16-byte blocks (the accumulate lemmas are those of the mission's kernel proofs,
`ChachaPolyKern`, q725), the value of a loaded block, the carry chain `adds/adcs/adc` that adds a
block with its `2^128` bit, the clamped key's limb bounds, and the byte-by-byte build of the last
partial block in `v20`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK0.HashAd

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw Poly1305Boringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

/-! ## `accumulate` by blocks -/

/-- One Poly1305 block step on a 16-byte block. -/
def pstep (r a : Nat) (b : List (BitVec 8)) : Nat := r * (a + leBytesToNum (b ++ [1#8])) % p1305

theorem leBytesToNum_append (x y : List (BitVec 8)) :
    leBytesToNum (x ++ y) = leBytesToNum x + 256 ^ x.length * leBytesToNum y := by
  induction x with
  | nil => simp [leBytesToNum]
  | cons b x ih =>
    simp only [leBytesToNum, List.cons_append, List.foldr_cons, List.length_cons] at *
    rw [ih]
    generalize List.foldr (fun b acc => b.toNat + 256 * acc) 0 x = X
    generalize List.foldr (fun b acc => b.toNat + 256 * acc) 0 y = Y
    rw [Nat.pow_succ, Nat.mul_add, show 256 ^ x.length * 256 * Y = 256 * (256 ^ x.length * Y) by
      rw [Nat.mul_comm (256 ^ x.length) 256, Nat.mul_assoc]]
    omega

theorem leBytesToNum_one : leBytesToNum [1#8] = 1 := by decide

theorem leBytesToNum_lt (x : List (BitVec 8)) : leBytesToNum x < 256 ^ x.length := by
  induction x with
  | nil => simp [leBytesToNum]
  | cons b x ih =>
    simp only [leBytesToNum, List.foldr_cons, List.length_cons] at *
    have := b.isLt
    rw [Nat.pow_succ]
    have h2 : (List.foldr (fun b acc => b.toNat + 256 * acc) 0 x + 1) * 256 ≤ 256 ^ x.length * 256 :=
      Nat.mul_le_mul_right _ ih
    simp only [Nat.add_mul] at h2
    simp at this
    omega

theorem leBytesToNum_zeros (x : List (BitVec 8)) (n : Nat) :
    leBytesToNum (x ++ List.replicate n 0#8) = leBytesToNum x := by
  rw [leBytesToNum_append]
  have : leBytesToNum (List.replicate n 0#8) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ, leBytesToNum, List.foldr_cons] at *; rw [ih]; rfl
  rw [this]; simp

theorem pstep_eq (r a : Nat) (b : List (BitVec 8)) (hb : b.length = 16) :
    pstep r a b = r * (a + leBytesToNum b + 2 ^ 128) % p1305 := by
  unfold pstep
  rw [leBytesToNum_append, leBytesToNum_one, hb]
  simp only [Nat.reducePow, Nat.mul_one, Nat.add_assoc]

theorem accumulate_block (r a : Nat) (b m : List (BitVec 8)) (hb : b.length = 16) :
    accumulate r a (b ++ m) = accumulate r (pstep r a b) m := by
  unfold accumulate pstep
  have e : ((b ++ m).length + 15) / 16 = (m.length + 15) / 16 + 1 := by simp [hb]; omega
  rw [e, List.range_succ_eq_map, List.foldl_cons]
  simp only [Nat.mul_zero, List.drop_zero, List.take_append_of_le_length (show 16 ≤ b.length by omega),
    List.take_of_length_le (show b.length ≤ 16 by omega), List.foldl_map]
  congr 1
  funext a i
  rw [List.drop_append, hb, show 16 * (i + 1) - 16 = 16 * i by omega,
    List.drop_eq_nil_of_le (show b.length ≤ 16 * (i + 1) by omega), List.nil_append]

theorem accumulate_append (r a : Nat) (m₁ m₂ : List (BitVec 8)) (k : Nat) (h : m₁.length = 16 * k) :
    accumulate r a (m₁ ++ m₂) = accumulate r (accumulate r a m₁) m₂ := by
  induction k generalizing a m₁ with
  | zero => rw [List.eq_nil_of_length_eq_zero (by omega : m₁.length = 0)]; rfl
  | succ k ih =>
    have ht : (m₁.take 16).length = 16 := by simp; omega
    have hd : (m₁.drop 16).length = 16 * k := by simp; omega
    rw [← List.take_append_drop 16 m₁, List.append_assoc,
      accumulate_block r a _ ((m₁.drop 16) ++ m₂) ht, accumulate_block r a _ (m₁.drop 16) ht,
      ih _ _ hd]

theorem accumulate_nil (r a : Nat) : accumulate r a [] = a := rfl

/-- One block on top of a prefix of whole blocks. -/
theorem accumulate_take_succ (r a : Nat) (ad : List (BitVec 8)) (i : Nat)
    (hi : 16 * (i + 1) ≤ ad.length) :
    accumulate r a (ad.take (16 * (i + 1))) =
      pstep r (accumulate r a (ad.take (16 * i))) ((ad.drop (16 * i)).take 16) := by
  have e : ad.take (16 * (i + 1)) = ad.take (16 * i) ++ (ad.drop (16 * i)).take 16 := by
    rw [show 16 * (i + 1) = 16 * i + 16 by omega, List.take_add]
  rw [e, accumulate_append r a _ _ i (by simp; omega)]
  have h16 : ((ad.drop (16 * i)).take 16).length = 16 := by simp; omega
  rw [← List.append_nil ((ad.drop (16 * i)).take 16), accumulate_block r _ _ _ h16, List.append_nil,
    accumulate_nil]

/-- The padded AD when the AD is whole blocks. -/
theorem pad_whole (r a : Nat) (ad : List (BitVec 8)) (h : ad.length % 16 = 0) :
    accumulate r a (ad ++ pad16 ad) = accumulate r a (ad.take (16 * (ad.length / 16))) := by
  rw [show pad16 ad = [] by simp [pad16, h], List.append_nil,
    List.take_of_length_le (by omega)]

/-- The padded AD with a partial last block of `t = len % 16` bytes. -/
theorem pad_part (r a : Nat) (ad : List (BitVec 8)) (h : ad.length % 16 ≠ 0) :
    accumulate r a (ad ++ pad16 ad) =
      r * (accumulate r a (ad.take (16 * (ad.length / 16))) +
        leBytesToNum (ad.drop (16 * (ad.length / 16))) + 2 ^ 128) % p1305 := by
  have hp : pad16 ad = List.replicate (16 - ad.length % 16) 0#8 := by simp [pad16, h]
  have e : ad ++ pad16 ad = ad.take (16 * (ad.length / 16)) ++
      (ad.drop (16 * (ad.length / 16)) ++ List.replicate (16 - ad.length % 16) 0#8) := by
    rw [hp, ← List.append_assoc, List.take_append_drop]
  have hl : (ad.drop (16 * (ad.length / 16)) ++ List.replicate (16 - ad.length % 16) 0#8).length = 16 := by
    simp; omega
  rw [e, accumulate_append r a _ _ (ad.length / 16) (by simp; omega),
    ← List.append_nil (_ ++ List.replicate _ _), accumulate_block r _ _ _ hl, accumulate_nil,
    pstep_eq r _ _ hl, leBytesToNum_zeros]

/-! ## A loaded block -/

theorem toNat_leBytes8 (x : BitVec 64) : x.toNat = leBytesToNum (leBytes 8 x) := by
  simp only [leBytes, List.range, List.range.loop, List.map, leBytesToNum, List.foldr_cons,
    List.foldr_nil, BitVec.extractLsb'_toNat]
  have := x.isLt
  omega

theorem leBytes_read64 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) :
    leBytes 8 (m.read64 (a + BitVec.ofNat 64 off)) = (bs.drop off).take 8 := by
  apply List.ext_getElem
  · simp [leBytes_length]; omega
  intro j h1 h2
  rw [leBytes_getElem _ _ _ h1, read64_of h off hn j (by simpa [leBytes_length] using h1)]
  simp

theorem block_val {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) :
    (m.read64 (a + BitVec.ofNat 64 off)).toNat +
        2 ^ 64 * (m.read64 (a + BitVec.ofNat 64 off + 8#64)).toNat =
      leBytesToNum ((bs.drop off).take 16) := by
  have e8 : a + BitVec.ofNat 64 off + 8#64 = a + BitVec.ofNat 64 (off + 8) := add_add_ofNat a off 8
  rw [e8, toNat_leBytes8, toNat_leBytes8, leBytes_read64 h off (by omega),
    leBytes_read64 h (off + 8) (by omega)]
  have e : (bs.drop off).take 16 = (bs.drop off).take 8 ++ (bs.drop (off + 8)).take 8 := by
    rw [show (16 : Nat) = 8 + 8 from rfl, List.take_add, List.drop_drop, Nat.add_comm]
  rw [e, leBytesToNum_append]
  simp only [List.length_take, List.length_drop]
  rw [show min 8 (bs.length - off) = 8 by omega]
  norm_num

/-! ## Adding a block: `adds x8, x8, x11; adcs x9, x9, x12; adc x10, x10, x15` with `x15 = 1` -/

theorem awc_carry (x y : BitVec 64) (c : Bool) :
    (awc x y c).2.toNat = (x.toNat + y.toNat + c.toNat) / 2 ^ 64 := by
  rw [(awc_toNat x y c).2]
  have := Bool.toNat_le c; have hx := x.isLt; have hy := y.isLt
  by_cases h : 2 ^ 64 ≤ x.toNat + y.toNat + c.toNat
  · rw [decide_eq_true h]; simp only [Bool.toNat_true]; omega
  · rw [decide_eq_false h]; simp only [Bool.toNat_false]; omega

theorem add_block (h0 h1 h2 b0 b1 : BitVec 64) (hh2 : h2.toNat ≤ 4) :
    (awc h2 1#64 (awc h1 b1 (awc h0 b0 false).2).2).1.toNat ≤ 6 ∧
      (awc h0 b0 false).1.toNat + 2 ^ 64 * (awc h1 b1 (awc h0 b0 false).2).1.toNat +
          2 ^ 128 * (awc h2 1#64 (awc h1 b1 (awc h0 b0 false).2).2).1.toNat =
        (h0.toNat + 2 ^ 64 * h1.toNat + 2 ^ 128 * h2.toNat) + (b0.toNat + 2 ^ 64 * b1.toNat) + 2 ^ 128 := by
  have k1 := awc_carry h0 b0 false
  have k2 := awc_carry h1 b1 (awc h0 b0 false).2
  rw [awc_fst, awc_fst, awc_fst]
  have e1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [e1]
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hh0 := h0.isLt; have hh1 := h1.isLt
  simp only [Bool.toNat_false, Nat.add_zero] at k1 ⊢
  constructor <;> omega

/-! ## The clamped key -/

theorem clamp_limbs (rr : Nat) (h : clamp rr = rr) : rr % 2 ^ 64 < 2 ^ 60 ∧ rr / 2 ^ 64 < 2 ^ 60 := by
  unfold clamp at h
  rw [← h]
  constructor
  · rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  · rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)

/-! ## The last partial block in `v20`: `ext v20, v20, v20, #15; ins v20.b[0], w11` -/

theorem testBit_small {x i k : Nat} (hx : x < 2 ^ k) (hi : k ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))

theorem ext_ins (w : BitVec 128) (b : BitVec 8) (hw : w.toNat < 2 ^ 120) :
    ((((w ++ w) >>> (15 * 8)).truncate 128 &&& ~~~0xff#128) |||
        (((b.zeroExtend 64 : BitVec 64).zeroExtend 128) &&& 0xff#128)).toNat =
      w.toNat * 256 + b.toNat := by
  have e1 : ((w ++ w) >>> (15 * 8)).truncate 128 = w <<< 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft]
    by_cases h8 : i < 8
    · simp [h8, hi, show 15 * 8 + i < 128 by omega]
      rw [← BitVec.getLsbD_eq_getElem]; exact testBit_small hw (by omega)
    · simp [h8, hi, show ¬ (15 * 8 + i < 128) by omega]
      congr 1; omega
  have e2 : (w <<< 8 &&& ~~~0xff#128) = w <<< 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not]
    by_cases h8 : i < 8
    · simp [h8]
    · have : (0xff#128 : BitVec 128).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]; simp only [Bool.and_eq_false_imp]
        intro _; exact testBit_small (show 255 < 2 ^ 8 by decide) (by omega)
      simp [h8, hi]
      intro _; rw [← BitVec.getLsbD_eq_getElem]; exact this
  rw [e1, e2]
  have e3 : (((b.zeroExtend 64 : BitVec 64).zeroExtend 128) &&& 0xff#128).toNat = b.toNat := by
    rw [BitVec.toNat_and]
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    have := b.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      show (0xff#128 : BitVec 128).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt this]
  rw [BitVec.toNat_or, e3, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt (show b.toNat < 2 ^ 8 from b.isLt), Nat.shiftLeft_eq]

end AeadNoLeaksK0.HashAd

end
end

section
section
/-! # The code of `.Lpoly_hash_ad_internal` (text offset `0x2e80`, 76 instructions)

```
 0  cbnz x4, 2                  36 cbz  x4, 75
 1  ret                         37 eor  v20.16b, v20.16b, v20.16b
 2  cmp  x4, #16                38 sub  x4, x4, #1
 3  b.lt 36                     39 ext  v20.16b, v20.16b, v20.16b, #15
 4  ldp  x11, x12, [x3], #16    40 ldrb w11, [x3, x4]
 5  adds x8, x8, x11            41 ins  v20.b[0], w11
 6  adcs x9, x9, x12            42 subs x4, x4, #1
 7  adc  x10, x10, x15          43 b.ge 39
 8-33 poly_mul                  44 mov  x11, v20.d[0]
34  sub  x4, x4, #16            45 mov  x12, v20.d[1]
35  b    0                      46-48 adds/adcs/adc as 5-7; 49-74 poly_mul; 75 ret
``` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK0.HashAd

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

def words : List (BitVec 32) :=
  [0xb5000044#32, 0xd65f03c0#32, 0xf100409f#32, 0x5400042b#32, 0xa8c1306b#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32, 0x9b107d0b#32, 0x9bd07d0c#32, 0x9b107d2d#32, 0x9bd07d2e#32, 0xab0d018c#32, 0x9b107d4d#32, 0x9a0e01ad#32, 0x9b117d0e#32, 0x9bd17d08#32, 0xab0e018c#32, 0x9b117d2e#32, 0x9bd17d29#32, 0xba0801ce#32, 0x9b117d4a#32, 0x9a09014a#32, 0xab0e01ad#32, 0x9a1f014e#32, 0x924005aa#32, 0x927ef5a8#32, 0x93cd09cd#32, 0xab0b0108#32, 0xd342fdcb#32, 0x9a0b01c9#32, 0xab0d0108#32, 0xba0c0129#32, 0x9a1f014a#32, 0xd1004084#32, 0x17ffffdd#32, 0xb40004e4#32, 0x6e341e94#32, 0xd1000484#32, 0x6e147a94#32, 0x3864686b#32, 0x4e011d74#32, 0xf1000484#32, 0x54ffff8a#32, 0x4e083e8b#32, 0x4e183e8c#32, 0xab0b0108#32, 0xba0c0129#32, 0x9a0f014a#32, 0x9b107d0b#32, 0x9bd07d0c#32, 0x9b107d2d#32, 0x9bd07d2e#32, 0xab0d018c#32, 0x9b107d4d#32, 0x9a0e01ad#32, 0x9b117d0e#32, 0x9bd17d08#32, 0xab0e018c#32, 0x9b117d2e#32, 0x9bd17d29#32, 0xba0801ce#32, 0x9b117d4a#32, 0x9a09014a#32, 0xab0e01ad#32, 0x9a1f014e#32, 0x924005aa#32, 0x927ef5a8#32, 0x93cd09cd#32, 0xab0b0108#32, 0xd342fdcb#32, 0x9a0b01c9#32, 0xab0d0108#32, 0xba0c0129#32, 0x9a1f014a#32, 0xd65f03c0#32]

abbrev F : Nat := 0x2e80

theorem sl : Slice F words := by
  unfold Slice words F
  decide +kernel

theorem noreloc : (bsslAeadText.relocs.all
    fun r => decide (r.off < F ∨ F + 304 ≤ r.off)) = true := by decide +kernel

theorem decodes : ∀ k, k < 76 → (words[k]?.bind decode).isSome = true := by decide +kernel

theorem pm_words : ∀ k, k < 26 → polyMulWords[k]? = words[8 + k]? ∧ polyMulWords[k]? = words[49 + k]? := by
  decide +kernel

section
variable {pl : Placement} {ex : String → Option (State → State)}

theorem ft (hP : bsslAeadLib.Placeable pl) {m : Memory} (hC : (P pl ex).CodeLoaded m) (k : Nat)
    (hk : k < 76) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (F + 4 * k)) = words[k]?.bind decode := by
  have hk' : k < words.length := hk
  have hw : words[k]? = some words[k] := List.getElem?_eq_getElem hk'
  obtain ⟨ins, hd⟩ := Option.isSome_iff_exists.mp (decodes k hk)
  rw [hd]
  rw [hw] at hd
  exact fetch_slice hP hC sl k _ hw
    ⟨rfl, by unfold F; omega, by unfold F; omega⟩
    (relocAt_none_of_range noreloc (by unfold F; omega) (by unfold F; omega)) hd

end

/-- `pc` at instruction `k`. -/
def A (pl : Placement) (k : Nat) : BitVec 64 := pl.base + BitVec.ofNat 64 (F + 4 * k)

theorem A4 {pl : Placement} (k : Nat) : A pl k + 4#64 = A pl (k + 1) := by
  unfold A
  rw [show F + 4 * (k + 1) = F + 4 * k + 4 by omega, BitVec.ofNat_add (F + 4 * k) 4,
    BitVec.add_assoc]

theorem Ak {pl : Placement} (k j : Nat) : A pl k + BitVec.ofNat 64 (4 * j) = A pl (k + j) := by
  unfold A
  rw [show F + 4 * (k + j) = F + 4 * k + 4 * j by omega, BitVec.ofNat_add (F + 4 * k) (4 * j),
    BitVec.add_assoc]

theorem br {pl : Placement} (k k' : Nat) (off : BitVec 64) (h : BitVec.ofNat 64 (F + 4 * k) + off =
    BitVec.ofNat 64 (F + 4 * k')) : A pl k + off = A pl k' := by
  unfold A; rw [BitVec.add_assoc, h]

theorem pm_fetch {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {m : Memory} (hC : (P pl ex).CodeLoaded m) (k0 : Nat)
    (hk0 : k0 = 8 ∨ k0 = 49) :
    ∀ k, k < 26 → (P pl ex).fetchMem m (A pl k0 + BitVec.ofNat 64 (4 * k)) =
      (polyMulWords[k]?).bind decode := by
  intro k hk
  rw [Ak]
  unfold A
  rw [ft hP hC (k0 + k) (by omega)]
  rcases hk0 with rfl | rfl
  · rw [(pm_words k hk).1]
  · rw [(pm_words k hk).2]

end AeadNoLeaksK0.HashAd

end
end

section
section
/-! # The runs of `.Lpoly_hash_ad_internal` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK0.HashAd

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw Poly1305Boringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

/-! ## Registers kept -/

/-- `r` agrees with `r0` outside the registers the routine writes. -/
def KeepW (r0 r : BitVec 5 → BitVec 64) : Prop :=
  ∀ i : BitVec 5, i.toNat ∉ hashAdWrites → r i = r0 i

theorem keep_refl (r : BitVec 5 → BitVec 64) : KeepW r r := fun _ _ => rfl

theorem keep_trans {r0 r1 r2 : BitVec 5 → BitVec 64} (h1 : KeepW r0 r1) (h2 : KeepW r1 r2) :
    KeepW r0 r2 := fun i hi => (h2 i hi).trans (h1 i hi)

theorem keep_upd {r0 r : BitVec 5 → BitVec 64} (h : KeepW r0 r) {d : BitVec 5}
    (hd : d.toNat ∈ hashAdWrites) (x : BitVec 64) : KeepW r0 (upd r d x) := by
  intro i hi
  have : i ≠ d := fun e => hi (e ▸ hd)
  rw [upd_ne _ _ this]; exact h i hi

theorem keep_pm {r r' : BitVec 5 → BitVec 64} (ho : PolyMulOut r r') : KeepW r r' := by
  intro i hi
  apply ho.2.2.2 i
  simp only [hashAdWrites, List.mem_cons, List.not_mem_nil, or_false] at hi
  omega

theorem lt_cond (x y : BitVec 64) (hx : x.toNat < 2 ^ 63) (hy : y.toNat < 2 ^ 63) :
    ConditionHolds .LT (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  have ne_ne_self : ∀ n s : Bool, (n != (s != n)) = s := by decide
  simp only [ConditionHolds, AddWithCarry64, if_true, ne_ne_self]
  have hmx : x.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
  have hmy : (~~~y).msb = true := by rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_not]; omega
  rw [BitVec.msb_eq_decide]
  simp only [BitVec.toNat_add, BitVec.toNat_signExtend, hmx, hmy, BitVec.toNat_ofNat]
  simp
  omega

theorem ge_cond (ps : PState) : ConditionHolds .GE ps = !ConditionHolds .LT ps := by
  simp only [ConditionHolds]; cases ps.n <;> cases ps.v <;> rfl

theorem modstep (A Ac n R A' H : Nat) (hA : A % p1305 = Ac % p1305)
    (h : A' + (2 ^ 130 - 5) * H = (A + n) * R) : A' % p1305 = R * (Ac + n) % p1305 := by
  have h1 : A' % p1305 = ((A + n) * R) % p1305 := by
    rw [← h]; unfold p1305; simp [Nat.add_mul_mod_self_left]
  rw [h1, Nat.mul_comm, Nat.mul_mod, Nat.add_mod, hA, ← Nat.add_mod, ← Nat.mul_mod]

section run
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

abbrev St (pl : Placement) (s0 : State) (k : Nat) (r : BitVec 5 → BitVec 64) (ps : PState)
    (v : BitVec 5 → BitVec 128) : State :=
  mkS s0 (A pl k) r s0.sp ps s0.mem v

/-- The capability bits the routine's instructions need (`CpuOk`). -/
abbrev bits : List V2.HwcapBit := [V2.Hwcap.FP, V2.Hwcap.ASIMD]

theorem go (hcpu : CpuHas bits cpu) (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    (hC : (P pl ex).CodeLoaded s0.mem) {k : Nat} (hk : k < 76) {r : BitVec 5 → BitVec 64}
    {ps : PState} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (ins : Instr)
    (hd : words[k]?.bind decode = some ins) {s' : State}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (St pl s0 k r ps v) = s')
    (h : Reach cpu (P pl ex) s' Q)
    (hg : Gate cpu ins := by
      exact Gate.of_has hcpu (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 k r ps v) Q :=
  Reach.step hrun ((ft hP hC k hk).trans hd) he h hg

theorem A104 : A pl 8 + 104#64 = A pl 34 ∧ A pl 49 + 104#64 = A pl 75 := by
  constructor <;> rw [show (104#64 : BitVec 64) = BitVec.ofNat 64 (4 * 26) from rfl, Ak]

/-- One whole block (instructions 4-35): load 16 bytes, add them with the `2^128` bit, multiply by
`r`, and branch back. -/
theorem blk (hcpu : CpuHas bits cpu) (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    (hC : (P pl ex).CodeLoaded s0.mem) (r : BitVec 5 → BitVec 64) (ps : PState)
    (v : BitVec 5 → BitVec 128) (n : Nat)
    (ha : s0.mem.canRead (r 3#5) 8 = true) (hb : s0.mem.canRead (r 3#5 + 8#64) 8 = true)
    (hn : (s0.mem.read64 (r 3#5)).toNat + 2 ^ 64 * (s0.mem.read64 (r 3#5 + 8#64)).toNat = n)
    (h10 : (r 10#5).toNat ≤ 4) (h15 : r 15#5 = 1#64) (h16 : (r 16#5).toNat < 2 ^ 60)
    (h17 : (r 17#5).toNat < 2 ^ 60) :
    Reach cpu (P pl ex) (St pl s0 4 r ps v) (fun s => ∃ r' ps', s = St pl s0 0 r' ps' v ∧
      KeepW r r' ∧ r' 3#5 = r 3#5 + 16#64 ∧ r' 4#5 = r 4#5 - 16#64 ∧ (r' 10#5).toNat ≤ 4 ∧
      ∃ H, accR r' + (2 ^ 130 - 5) * H = (accR r + n + 2 ^ 128) * keyR r) := by
  refine go hcpu hP hrun hC (by omega) _ (by decide)
    (ex_ldp64_post_gpr 11#5 12#5 3#5 (by decide) (by decide) (by decide) (by decide) (by decide)
      0x10#64 ha hb) ?_
  rw [A4]
  generalize hX : s0.mem.read64 (r 3#5) = X at hn
  generalize hY : s0.mem.read64 (r 3#5 + 8#64) = Y at hn
  refine go hcpu hP hrun hC (by omega) _ (by decide)
    (ex_adds_v 8#5 8#5 11#5 (by decide) (by decide) (by decide) (x := r 8#5) (y := X)
      (by simp) (by simp)) ?_
  rw [A4]
  refine go hcpu hP hrun hC (by omega) _ (by decide)
    (ex_adcs_v 9#5 9#5 12#5 (by decide) (by decide) (by decide) (x := r 9#5) (y := Y)
      (c := (awc (r 8#5) X false).2) (by simp) (by simp) rfl) ?_
  rw [A4]
  refine go hcpu hP hrun hC (by omega) _ (by decide)
    (ex_adc_v 10#5 10#5 15#5 (by decide) (by decide) (by decide) (x := r 10#5) (y := 1#64)
      (c := (awc (r 9#5) Y (awc (r 8#5) X false).2).2) (by simp) (by simp [h15]) rfl) ?_
  rw [A4]
  obtain ⟨b10, hacc⟩ := add_block (r 8#5) (r 9#5) (r 10#5) X Y h10
  generalize hr1 : upd (upd (upd (upd (upd (upd r 3#5 (r 3#5 + 0x10#64)) 11#5 X) 12#5 Y) 8#5
    (awc (r 8#5) X false).1) 9#5 (awc (r 9#5) Y (awc (r 8#5) X false).2).1) 10#5
    (awc (r 10#5) 1#64 (awc (r 9#5) Y (awc (r 8#5) X false).2).2).1 = r1
  have k1 : KeepW r r1 := by
    rw [← hr1]
    refine keep_upd (keep_upd (keep_upd (keep_upd (keep_upd (keep_upd (keep_refl r) ?_ _) ?_ _) ?_ _)
      ?_ _) ?_ _) ?_ _ <;> decide
  have a1 : accR r1 = accR r + n + 2 ^ 128 := by
    rw [← hr1]; unfold accR; simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    rw [hacc, ← hn]
  have e10 : r1 10#5 = (awc (r 10#5) 1#64 (awc (r 9#5) Y (awc (r 8#5) X false).2).2).1 := by
    rw [← hr1]; simp
  have e3 : r1 3#5 = r 3#5 + 16#64 := by rw [← hr1]; simp
  have e4 : r1 4#5 = r 4#5 := by rw [← hr1]; simp
  have e16 : r1 16#5 = r 16#5 := by rw [← hr1]; simp
  have e17 : r1 17#5 = r 17#5 := by rw [← hr1]; simp
  have kr : keyR r1 = keyR r := by unfold keyR; rw [e16, e17]
  refine Reach.trans (reach_polyMul hrun (pm_fetch hP hC 8 (Or.inl rfl)) r1 _
    (Q := fun s => ∃ r' ps', s = St pl s0 34 r' ps' v ∧ PolyMulOut r1 r')
    (fun r' ps' ho => ⟨r', ps', by rw [A104.1], ho⟩)) ?_
  rintro _ ⟨r', ps', rfl, ho⟩
  obtain ⟨b10', H, hH⟩ := polyMul_acc ho (by rw [e10]; exact le_trans b10 (by decide)) (by rw [e16]; exact h16)
    (by rw [e17]; exact h17)
  refine go hcpu hP hrun hC (k := 34) (by omega) _ (by decide) (ex_sub_imm 4#5 4#5 (by decide) (by decide) 0x010#12) ?_
  rw [A4]
  refine go hcpu hP hrun hC (by omega) _ (by decide) (ex_b 0xffffffffffffff74#64) ?_
  rw [br 35 0 _ (by decide)]
  have o3 : r' 3#5 = r1 3#5 := ho.2.2.2 3#5 (by decide)
  have o4 : r' 4#5 = r1 4#5 := ho.2.2.2 4#5 (by decide)
  refine Reach.done ⟨_, _, rfl, keep_upd (keep_trans k1 (keep_pm ho)) (by decide) _, ?_, ?_, ?_, H, ?_⟩
  · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [o3, e3]
  · simp only [upd_same]; rw [o4, e4]; rfl
  · simpa using b10'
  · have : accR (upd r' 4#5 (r' 4#5 - BitVec.zeroExtend 64 0x010#12)) = accR r' := by
      unfold accR; simp
    rw [this, hH, a1, kr]

theorem lo_hi_toNat (w : BitVec 128) : (lo w).toNat + 2 ^ 64 * (hi w).toNat = w.toNat := by
  simp only [lo, hi, BitVec.extractLsb'_toNat]
  have := w.isLt
  omega

/-- What the byte loop leaves at instruction 44. -/
def T44 (pl : Placement) (s0 : State) (tl : List (BitVec 8)) (r : BitVec 5 → BitVec 64)
    (v : BitVec 5 → BitVec 128) (s : State) : Prop :=
  ∃ r' ps' v', s = St pl s0 44 r' ps' v' ∧ (∀ i, i ≠ 4#5 → i ≠ 11#5 → r' i = r i) ∧
    (v' 20#5).toNat = leBytesToNum tl ∧ ∀ i, i ≠ 20#5 → v' i = v i

/-- One pass of the byte loop (instructions 39-43) on byte `j` of `tl` at `q`. -/
theorem titer (hcpu : CpuHas bits cpu) (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    (hC : (P pl ex).CodeLoaded s0.mem) (q : BitVec 64) (tl : List (BitVec 8)) (htl : tl.length < 16)
    (hq : Readable s0.mem q tl) (j : Nat) (r : BitVec 5 → BitVec 64) (ps : PState)
    (v : BitVec 5 → BitVec 128) (hj : j < tl.length) (h4 : r 4#5 = BitVec.ofNat 64 j)
    (h3 : r 3#5 = q) (hv : (v 20#5).toNat = leBytesToNum (tl.drop (j + 1))) :
    Reach cpu (P pl ex) (St pl s0 39 r ps v) (fun s => ∃ r' ps' v',
      s = St pl s0 (if 1 ≤ j then 39 else 44) r' ps' v' ∧ (∀ i, i ≠ 4#5 → i ≠ 11#5 → r' i = r i) ∧
      (1 ≤ j → r' 4#5 = BitVec.ofNat 64 (j - 1)) ∧ (v' 20#5).toNat = leBytesToNum (tl.drop j) ∧
      ∀ i, i ≠ 20#5 → v' i = v i) := by
  have hrd : s0.mem.canRead (r 3#5 + r 4#5) 1 = true := by
    rw [h3, h4]; exact canRead_slice hq _ 1 (by omega)
  have hbyte : s0.mem.read8 (r 3#5 + r 4#5) = tl[j] := by rw [h3, h4]; exact read8_of hq _ hj
  have hlt : (v 20#5).toNat < 2 ^ 120 := by
    rw [hv]
    refine lt_of_lt_of_le (leBytesToNum_lt _) ?_
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by simp; omega)
  refine go hcpu hP hrun hC (by omega) _ (by decide) (ex_ext 20#5 20#5 20#5 0xf#4) ?_
  rw [A4]
  refine go hcpu hP hrun hC (by omega) _ (by decide)
    (ex_ldrb_reg 11#5 3#5 4#5 (by decide) (by decide) (by decide) hrd) ?_
  rw [A4]
  refine go hcpu hP hrun hC (by omega) _ (by decide) (ex_ins_b0 20#5 11#5 (by decide)) ?_
  rw [A4]
  refine go hcpu hP hrun hC (by omega) _ (by decide)
    (ex_subs_imm 4#5 4#5 (by decide) (by decide) 0x001#12) ?_
  rw [A4]
  refine go hcpu hP hrun hC (by omega) _ (by decide) (ex_bcond .GE 0xfffffffffffffff0#64) ?_
  have hv' : ((upd (upd v 20#5 (((v 20#5 ++ v 20#5) >>> ((0xf#4 : BitVec 4).toNat * 8)).truncate 128))
      20#5 (((upd v 20#5 (((v 20#5 ++ v 20#5) >>> ((0xf#4 : BitVec 4).toNat * 8)).truncate 128)) 20#5 &&&
        ~~~0xff#128) ||| ((upd r 11#5 ((s0.mem.read8 (r 3#5 + r 4#5)).zeroExtend 64)) 11#5).zeroExtend 128 &&&
          0xff#128)) 20#5).toNat = leBytesToNum (tl.drop j) := by
    simp only [upd_same]
    have hd : leBytesToNum (tl.drop j) = tl[j].toNat + 256 * leBytesToNum (tl.drop (j + 1)) := by
      rw [List.drop_eq_getElem_cons hj]; rfl
    rw [show (0xf#4 : BitVec 4).toNat * 8 = 15 * 8 from rfl, hbyte, ext_ins _ _ hlt, hv, hd]
    omega
  have hcond : ConditionHolds .GE (AddWithCarry64 ((upd r 11#5 ((s0.mem.read8 (r 3#5 + r 4#5)).zeroExtend 64)) 4#5)
      (~~~((0x001#12 : BitVec 12).zeroExtend 64)) true).2 = decide (1 ≤ j) := by
    rw [ge_cond, upd_ne _ _ (by decide), lt_cond _ _ (by rw [h4]; simp; omega) (by simp), h4]
    cases j with
    | zero => simp
    | succ j => simp; omega
  rw [hcond]
  have h4' : 1 ≤ j → (upd r 11#5 ((s0.mem.read8 (r 3#5 + r 4#5)).zeroExtend 64)) 4#5 -
      (0x001#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (j - 1) := by
    intro hj1
    rw [upd_ne _ _ (by decide), h4]
    apply BitVec.eq_of_toNat_eq
    simp; omega
  have hr : ∀ x y : BitVec 64, ∀ i, i ≠ 4#5 → i ≠ 11#5 → upd (upd r 11#5 x) 4#5 y i = r i := by
    intro x y i h4'' h11''; simp [upd, h4'', h11'']
  have hvo : ∀ x y : BitVec 128, ∀ i, i ≠ 20#5 → upd (upd v 20#5 x) 20#5 y i = v i := by
    intro x y i hi; simp [upd, hi]
  by_cases hj1 : 1 ≤ j
  · rw [if_pos (by simpa using hj1), br 43 39 _ (by decide)]
    refine Reach.done ⟨_, _, _, by rw [if_pos hj1], hr _ _, fun _ => by rw [upd_same]; exact h4' hj1,
      hv', hvo _ _⟩
  · rw [if_neg (by simpa using hj1), A4]
    exact Reach.done ⟨_, _, _, by rw [if_neg hj1], hr _ _, fun h => absurd h hj1, hv', hvo _ _⟩

/-- The byte loop (instructions 39-43), from byte `j` down to byte 0. -/
theorem tloop (hcpu : CpuHas bits cpu) (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    (hC : (P pl ex).CodeLoaded s0.mem) (q : BitVec 64) (tl : List (BitVec 8)) (htl : tl.length < 16)
    (hq : Readable s0.mem q tl) :
    ∀ (j : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (v : BitVec 5 → BitVec 128),
      j < tl.length → r 4#5 = BitVec.ofNat 64 j → r 3#5 = q →
      (v 20#5).toNat = leBytesToNum (tl.drop (j + 1)) →
      Reach cpu (P pl ex) (St pl s0 39 r ps v) (T44 pl s0 tl r v) := by
  intro j
  induction j with
  | zero =>
    intro r ps v hj h4 h3 hv
    refine Reach.mono (titer hcpu hP hrun hC q tl htl hq 0 r ps v hj h4 h3 hv) ?_
    rintro _ ⟨r', ps', v', rfl, hr, -, hvv, hvo⟩
    exact ⟨r', ps', v', rfl, hr, by simpa using hvv, hvo⟩
  | succ j ih =>
    intro r ps v hj h4 h3 hv
    refine Reach.trans (titer hcpu hP hrun hC q tl htl hq (j + 1) r ps v hj h4 h3 hv) ?_
    rintro _ ⟨r', ps', v', rfl, hr, h4', hvv, hvo⟩
    rw [if_pos (by omega)]
    refine Reach.mono (ih r' ps' v' (by omega) (by simpa using h4' (by omega)) ?_ hvv) ?_
    · rw [hr 3#5 (by decide) (by decide), h3]
    · rintro _ ⟨r'', ps'', v'', rfl, hr', hvv', hvo'⟩
      refine ⟨r'', ps'', v'', rfl, ?_, hvv', ?_⟩
      · intro i h4'' h11''; rw [hr' i h4'' h11'', hr i h4'' h11'']
      · intro i hi; rw [hvo' i hi, hvo i hi]

/-- What a return leaves, from registers `r` and vector registers `v`: back at `r 30`, the
registers kept outside those written, `x10 ≤ 4` and the accumulator `(acc + N + 2^128) r`. -/
def TDone (pl : Placement) (s0 : State) (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128)
    (N : Nat) (s : State) : Prop :=
  ∃ r' ps' v', s = mkS s0 (r 30#5) r' s0.sp ps' s0.mem v' ∧ KeepW r r' ∧ (r' 10#5).toNat ≤ 4 ∧
    (∀ i, i ≠ 20#5 → v' i = v i) ∧ ∃ H, accR r' + (2 ^ 130 - 5) * H = (accR r + N + 2 ^ 128) * keyR r

/-- The last partial block (instructions 44-75): `v20` holds it; add, multiply, return. -/
theorem tfin (hcpu : CpuHas bits cpu) (hP : bsslAeadLib.Placeable pl) {s0 : State}
    (hrun : s0.status = .Running) (hC : (P pl ex).CodeLoaded s0.mem) (r : BitVec 5 → BitVec 64)
    (ps : PState) (v : BitVec 5 → BitVec 128)
    (h10 : (r 10#5).toNat ≤ 4) (h15 : r 15#5 = 1#64) (h16 : (r 16#5).toNat < 2 ^ 60)
    (h17 : (r 17#5).toNat < 2 ^ 60) :
    Reach cpu (P pl ex) (St pl s0 44 r ps v) (TDone pl s0 r v (v 20#5).toNat) := by
  refine go hcpu hP hrun hC (by omega) _ (by decide) (ex_umov_d0 11#5 20#5 (by decide)) ?_
  rw [A4]
  refine go hcpu hP hrun hC (by omega) _ (by decide) (ex_umov_d1 12#5 20#5 (by decide)) ?_
  rw [A4]
  generalize hX : lo (v 20#5) = X
  generalize hY : hi (v 20#5) = Y
  have hn : X.toNat + 2 ^ 64 * Y.toNat = (v 20#5).toNat := by rw [← hX, ← hY, lo_hi_toNat]
  refine go hcpu hP hrun hC (by omega) _ (by decide)
    (ex_adds_v 8#5 8#5 11#5 (by decide) (by decide) (by decide) (x := r 8#5) (y := X)
      (by simp) (by simp)) ?_
  rw [A4]
  refine go hcpu hP hrun hC (by omega) _ (by decide)
    (ex_adcs_v 9#5 9#5 12#5 (by decide) (by decide) (by decide) (x := r 9#5) (y := Y)
      (c := (awc (r 8#5) X false).2) (by simp) (by simp) rfl) ?_
  rw [A4]
  refine go hcpu hP hrun hC (by omega) _ (by decide)
    (ex_adc_v 10#5 10#5 15#5 (by decide) (by decide) (by decide) (x := r 10#5) (y := 1#64)
      (c := (awc (r 9#5) Y (awc (r 8#5) X false).2).2) (by simp) (by simp [h15]) rfl) ?_
  rw [A4]
  obtain ⟨b10, hacc⟩ := add_block (r 8#5) (r 9#5) (r 10#5) X Y h10
  generalize hr1 : upd (upd (upd (upd (upd r 11#5 X) 12#5 Y) 8#5
    (awc (r 8#5) X false).1) 9#5 (awc (r 9#5) Y (awc (r 8#5) X false).2).1) 10#5
    (awc (r 10#5) 1#64 (awc (r 9#5) Y (awc (r 8#5) X false).2).2).1 = r1
  have k1 : KeepW r r1 := by
    rw [← hr1]
    refine keep_upd (keep_upd (keep_upd (keep_upd (keep_upd (keep_refl r) ?_ _) ?_ _) ?_ _)
      ?_ _) ?_ _ <;> decide
  have a1 : accR r1 = accR r + (v 20#5).toNat + 2 ^ 128 := by
    rw [← hr1]; unfold accR; simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    rw [hacc, ← hn]
  have e10 : r1 10#5 = (awc (r 10#5) 1#64 (awc (r 9#5) Y (awc (r 8#5) X false).2).2).1 := by
    rw [← hr1]; simp
  have e16 : r1 16#5 = r 16#5 := by rw [← hr1]; simp
  have e17 : r1 17#5 = r 17#5 := by rw [← hr1]; simp
  have e30 : r1 30#5 = r 30#5 := by rw [← hr1]; simp
  have kr : keyR r1 = keyR r := by unfold keyR; rw [e16, e17]
  refine Reach.trans (reach_polyMul hrun (pm_fetch hP hC 49 (Or.inr rfl)) r1 _
    (Q := fun s => ∃ r' ps', s = St pl s0 75 r' ps' v ∧ PolyMulOut r1 r')
    (fun r' ps' ho => ⟨r', ps', by rw [A104.2], ho⟩)) ?_
  rintro _ ⟨r', ps', rfl, ho⟩
  obtain ⟨b10', H, hH⟩ := polyMul_acc ho (by rw [e10]; exact le_trans b10 (by decide))
    (by rw [e16]; exact h16) (by rw [e17]; exact h17)
  refine go hcpu hP hrun hC (k := 75) (by omega) _ (by decide) ex_ret ?_
  have o30 : r' 30#5 = r 30#5 := by rw [ho.2.2.2 30#5 (by decide), e30]
  rw [o30]
  exact Reach.done ⟨r', _, v, rfl, keep_trans k1 (keep_pm ho), b10', fun _ _ => rfl, H,
    by rw [hH, a1, kr]⟩

theorem readable_drop {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) : Readable m (a + BitVec.ofNat 64 off) (bs.drop off) := by
  have := readable_take_drop h off (bs.length - off)
  rwa [List.take_of_length_le (by simp)] at this

/-- The last partial block from its start (instructions 36-75): `t = tl.length` bytes at `q`. -/
theorem ttail (hcpu : CpuHas bits cpu) (hP : bsslAeadLib.Placeable pl) {s0 : State}
    (hrun : s0.status = .Running) (hC : (P pl ex).CodeLoaded s0.mem) (q : BitVec 64)
    (tl : List (BitVec 8)) (ht0 : 0 < tl.length) (ht : tl.length < 16) (hq : Readable s0.mem q tl)
    (r : BitVec 5 → BitVec 64) (ps : PState) (v : BitVec 5 → BitVec 128)
    (h3 : r 3#5 = q) (h4 : r 4#5 = BitVec.ofNat 64 tl.length)
    (h10 : (r 10#5).toNat ≤ 4) (h15 : r 15#5 = 1#64) (h16 : (r 16#5).toNat < 2 ^ 60)
    (h17 : (r 17#5).toNat < 2 ^ 60) :
    Reach cpu (P pl ex) (St pl s0 36 r ps v) (TDone pl s0 r v (leBytesToNum tl)) := by
  refine go hcpu hP hrun hC (by omega) _ (by decide) (ex_cbz 4#5 (by decide) 0x9c#64) ?_
  have hne : r 4#5 ≠ 0#64 := by
    rw [h4]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
  rw [if_neg hne, A4]
  refine go hcpu hP hrun hC (by omega) _ (by decide) (ex_veor 20#5 20#5 20#5) ?_
  rw [A4]
  refine go hcpu hP hrun hC (by omega) _ (by decide)
    (ex_sub_imm 4#5 4#5 (by decide) (by decide) 0x001#12) ?_
  rw [A4]
  refine Reach.trans (tloop hcpu hP hrun hC q tl ht hq (tl.length - 1) _ ps _ (by omega) ?_ ?_ ?_) ?_
  · simp only [upd_same]; rw [h4]
    apply BitVec.eq_of_toNat_eq; simp; omega
  · simp [upd, h3]
  · simp only [upd_same, BitVec.xor_self, BitVec.toNat_zero]
    rw [show tl.length - 1 + 1 = tl.length by omega, List.drop_length]; rfl
  rintro _ ⟨r', ps', v', rfl, hr, hvv, hvo⟩
  have q : ∀ i : BitVec 5, i ≠ 4#5 → i ≠ 11#5 → r' i = r i := by
    intro i h4' h11'; rw [hr i h4' h11']; simp [upd, h4']
  refine Reach.mono (tfin hcpu hP hrun hC r' ps' v' (by rw [q 10#5 (by decide) (by decide)]; exact h10)
    (by rw [q 15#5 (by decide) (by decide)]; exact h15)
    (by rw [q 16#5 (by decide) (by decide)]; exact h16)
    (by rw [q 17#5 (by decide) (by decide)]; exact h17)) ?_
  rintro _ ⟨r'', ps'', v'', rfl, hk, b10, hvo', H, hH⟩
  have kr : KeepW r r' := by
    intro i hi
    exact q i (by rintro rfl; exact hi (by decide)) (by rintro rfl; exact hi (by decide))
  have acc' : accR r' = accR r := by
    unfold accR; rw [q 8#5 (by decide) (by decide), q 9#5 (by decide) (by decide),
      q 10#5 (by decide) (by decide)]
  have key' : keyR r' = keyR r := by
    unfold keyR; rw [q 16#5 (by decide) (by decide), q 17#5 (by decide) (by decide)]
  refine ⟨r'', ps'', v'', by rw [q 30#5 (by decide) (by decide)], keep_trans kr hk, b10, ?_, H, ?_⟩
  · intro i hi; rw [hvo' i hi, hvo i hi]
    by_cases h20 : i = 20#5
    · exact absurd h20 hi
    · simp [upd, h20]
  · rw [hH, acc', key', hvv]

/-- What the routine leaves, from entry registers `r0` and vector registers `v`. -/
def MD (s0 : State) (r0 : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128) (ad : List (BitVec 8))
    (a0 : Nat) (s : State) : Prop :=
  ∃ r' ps' v', s = mkS s0 (r0 30#5) r' s0.sp ps' s0.mem v' ∧ KeepW r0 r' ∧
    (∀ i, i ≠ 20#5 → v' i = v i) ∧ (r' 10#5).toNat ≤ 4 ∧
    accR r' % p1305 = accumulate (keyR r0) a0 (ad ++ pad16 ad) % p1305

theorem keyR_keep {r0 r : BitVec 5 → BitVec 64} (h : KeepW r0 r) : keyR r = keyR r0 := by
  unfold keyR; rw [h 16#5 (by decide), h 17#5 (by decide)]

/-- The loop over whole blocks (instructions 0-35), `n` whole blocks left after `i` done. -/
theorem mloop (hcpu : CpuHas bits cpu) (hP : bsslAeadLib.Placeable pl) {s0 : State}
    (hrun : s0.status = .Running) (hC : (P pl ex).CodeLoaded s0.mem) (base : BitVec 64)
    (ad : List (BitVec 8)) (hlen : ad.length < 2 ^ 60) (hrd : Readable s0.mem base ad)
    (r0 : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128) (a0 : Nat) (h15 : r0 15#5 = 1#64)
    (h16 : (r0 16#5).toNat < 2 ^ 60) (h17 : (r0 17#5).toNat < 2 ^ 60) :
    ∀ (n i : Nat) (r : BitVec 5 → BitVec 64) (ps : PState),
      ad.length = 16 * i + 16 * n + ad.length % 16 → KeepW r0 r →
      r 3#5 = base + BitVec.ofNat 64 (16 * i) → r 4#5 = BitVec.ofNat 64 (ad.length - 16 * i) →
      (r 10#5).toNat ≤ 4 →
      accR r % p1305 = accumulate (keyR r0) a0 (ad.take (16 * i)) % p1305 →
      Reach cpu (P pl ex) (St pl s0 0 r ps v) (MD s0 r0 v ad a0) := by
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro i r ps hn hk h3 h4 h10 hacc
    have r15 : r 15#5 = 1#64 := by rw [hk 15#5 (by decide), h15]
    have r16 : (r 16#5).toNat < 2 ^ 60 := by rw [hk 16#5 (by decide)]; exact h16
    have r17 : (r 17#5).toNat < 2 ^ 60 := by rw [hk 17#5 (by decide)]; exact h17
    have kR : keyR r = keyR r0 := keyR_keep hk
    refine go hcpu hP hrun hC (by omega) _ (by decide) (ex_cbnz 4#5 (by decide) 0x8#64) ?_
    have hz : r 4#5 = 0#64 ↔ ad.length - 16 * i = 0 := by
      rw [h4]; constructor
      · intro h; have := congrArg BitVec.toNat h; simp at this; omega
      · intro h; rw [h]
  · -- no whole block left
    by_cases ht : ad.length % 16 = 0
    · rw [if_pos (hz.2 (by omega)), A4]
      refine go hcpu hP hrun hC (by omega) _ (by decide) ex_ret ?_
      rw [hk 30#5 (by decide)]
      refine Reach.done ⟨r, ps, v, rfl, hk, fun _ _ => rfl, h10, ?_⟩
      rw [hacc, pad_whole _ _ _ ht, show ad.length / 16 = i by omega]
    · rw [if_neg (fun h => by have := hz.1 h; omega), br 0 2 _ (by decide)]
      refine go hcpu hP hrun hC (by omega) _ (by decide) (ex_cmp_imm 4#5 (by decide) 0x010#12) ?_
      rw [A4]
      refine go hcpu hP hrun hC (by omega) _ (by decide) (ex_bcond .LT 0x84#64) ?_
      rw [lt_cond _ _ (by rw [h4]; simp; omega) (by simp), h4]
      rw [if_pos (by simp; omega), br 3 36 _ (by decide)]
      have htl : (ad.drop (16 * i)).length = ad.length - 16 * i := by simp
      refine Reach.mono (ttail hcpu hP hrun hC _ (ad.drop (16 * i)) (by omega) (by omega)
        (readable_drop hrd (16 * i)) r _ v h3 (by rw [h4, htl]) h10 r15 r16 r17) ?_
      rintro _ ⟨r', ps', v', rfl, hk', b10, hvo, H, hH⟩
      refine ⟨r', ps', v', by rw [hk 30#5 (by decide)], keep_trans hk hk', hvo, b10, ?_⟩
      have := modstep (accR r) (accumulate (keyR r0) a0 (ad.take (16 * i)))
        (leBytesToNum (ad.drop (16 * i)) + 2 ^ 128) (keyR r) (accR r') H hacc
        (by rw [hH, Nat.add_assoc])
      rw [this, pad_part _ _ _ ht, show ad.length / 16 = i by omega, kR, Nat.mod_mod, Nat.add_assoc]
  · -- a whole block
    rw [if_neg (fun h => by have := hz.1 h; omega), br 0 2 _ (by decide)]
    refine go hcpu hP hrun hC (by omega) _ (by decide) (ex_cmp_imm 4#5 (by decide) 0x010#12) ?_
    rw [A4]
    refine go hcpu hP hrun hC (by omega) _ (by decide) (ex_bcond .LT 0x84#64) ?_
    rw [lt_cond _ _ (by rw [h4]; simp; omega) (by simp), h4]
    rw [if_neg (by simp; omega), A4]
    have ca : s0.mem.canRead (r 3#5) 8 = true := by rw [h3]; exact canRead_slice hrd _ 8 (by omega)
    have cb : s0.mem.canRead (r 3#5 + 8#64) 8 = true := by
      rw [h3, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
      exact canRead_slice hrd _ 8 (by omega)
    have hv : (s0.mem.read64 (r 3#5)).toNat + 2 ^ 64 * (s0.mem.read64 (r 3#5 + 8#64)).toNat =
        leBytesToNum ((ad.drop (16 * i)).take 16) := by
      rw [h3]; exact block_val hrd _ (by omega)
    refine Reach.trans (blk hcpu hP hrun hC r _ v _ ca cb hv h10 r15 r16 r17) ?_
    rintro _ ⟨r', ps', rfl, hk', e3, e4, b10, H, hH⟩
    refine ih (i + 1) r' ps' (by omega) (keep_trans hk hk') ?_ ?_ b10 ?_
    · rw [e3, h3, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat,
        show 16 * i + 16 = 16 * (i + 1) by omega]
    · rw [e4, h4]
      apply BitVec.eq_of_toNat_eq; simp; omega
    · have := modstep (accR r) (accumulate (keyR r0) a0 (ad.take (16 * i)))
        (leBytesToNum ((ad.drop (16 * i)).take 16) + 2 ^ 128) (keyR r) (accR r') H hacc
        (by rw [hH, Nat.add_assoc])
      rw [this, accumulate_take_succ _ _ _ _ (by omega), pstep_eq _ _ _ (by simp; omega), kR,
        Nat.mod_mod, Nat.add_assoc]

end run

end AeadNoLeaksK0.HashAd

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK0.HashAd.W

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

theorem range_of_owns' {h : Heap} {base : BitVec 64} {len : Nat} (hu : UserSpace.HeapOk h)
    (hlen : 0 < len) (hown : ∀ i < len, (h.phys (base + BitVec.ofNat 64 i)).isSome = true) :
    UserSpace.Range base len := by
  unfold UserSpace.Range
  have h0 : base.toNat < 2 ^ 48 := by
    have := hu _ (Or.inl (hown 0 hlen)); unfold UserSpace.Addr at this; simpa using this
  by_contra hc
  have hi : 2 ^ 48 - base.toNat < len := by omega
  have := hu _ (Or.inl (hown _ hi))
  unfold UserSpace.Addr at this
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  have : (base.toNat + (2 ^ 48 - base.toNat) % 2 ^ 64) % 2 ^ 64 = 2 ^ 48 := by
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ 48 - base.toNat < 2 ^ 64)]; omega
  omega

theorem heapOk_union {h₁ h₂ : Heap} :
    UserSpace.HeapOk (h₁.union h₂) ↔ UserSpace.HeapOk h₁ ∧ UserSpace.HeapOk h₂ := by
  unfold UserSpace.HeapOk
  constructor
  · intro h
    refine ⟨fun a ha => h a ?_, fun a ha => h a ?_⟩
    · rcases ha with ha | ha
      · left; simp only [Heap.union]; rcases e : h₁.phys a with _ | b <;> simp_all
      · right; simp [Heap.union, ha]
    · rcases ha with ha | ha
      · left; simp only [Heap.union]; rcases e : h₁.phys a with _ | b <;> simp_all
      · right; simp [Heap.union, ha]
  · rintro ⟨h1, h2⟩ a ha
    rcases ha with ha | ha
    · simp only [Heap.union] at ha
      rcases e : h₁.phys a with _ | b
      · rw [e] at ha; exact h2 a (Or.inl ha)
      · exact h1 a (Or.inl (by simp [e]))
    · simp only [Heap.union, Bool.or_eq_true] at ha
      rcases ha with ha | ha
      · exact h1 a (Or.inr ha)
      · exact h2 a (Or.inr ha)

theorem within_split (P Q : SepProp) :
    UserSpace.within (P ∗ Q) ⊢ UserSpace.within P ∗ UserSpace.within Q := by
  intro h ⟨hh, hok⟩
  obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨o1, o2⟩ := heapOk_union.mp hok
  exact SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hp, o1⟩, ⟨hq, o2⟩⟩

theorem within_split' {P Q R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (P ∗ Q) ∗ R) :
    m ⊨ UserSpace.within P ∗ UserSpace.within Q ∗ R := by
  have := sat_sep_mono h (within_split P Q)
  exact Satisfies.of_eq this (by ac_rfl)

theorem bytes_phys : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap), (a ↦ₛ bs).holds h →
    ∀ i < bs.length, (h.phys (a + BitVec.ofNat 64 i)).isSome = true
  | [], a, h, _, i, hi => by simp at hi
  | b :: bs, a, h, hh, i, hi => by
    unfold pointsToBytes at hh
    obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
    have e1 : h₁ = Heap.singleton a b := hp
    rcases i with _ | i
    · simp [Heap.union, e1, Heap.singleton]
    · have := bytes_phys bs (a + 1#64) h₂ hq i (by simp at hi; omega)
      have e : a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e]
      simp only [Heap.union]
      rcases hs : h₁.phys (a + 1#64 + BitVec.ofNat 64 i) with _ | c
      · simpa using this
      · simp

theorem bytesRO_phys : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap), (a ↦ᵣ bs).holds h →
    ∀ i < bs.length, (h.phys (a + BitVec.ofNat 64 i)).isSome = true
  | [], a, h, _, i, hi => by simp at hi
  | b :: bs, a, h, hh, i, hi => by
    unfold pointsToBytesRO at hh
    obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
    have e1 : h₁ = Heap.singletonRO a b := hp
    rcases i with _ | i
    · simp [Heap.union, e1, Heap.singletonRO]
    · have := bytesRO_phys bs (a + 1#64) h₂ hq i (by simp at hi; omega)
      have e : a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e]
      simp only [Heap.union]
      rcases hs : h₁.phys (a + 1#64 + BitVec.ofNat 64 i) with _ | c
      · simpa using this
      · simp

/-- The `Range` of an owned block, from `within`. -/
theorem rng_bytes {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (a ↦ₛ bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact range_of_owns' hok hn (bytes_phys bs a h₁ hp)

theorem rng_bytesIn {ro : Bool} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (bytesIn ro a bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  unfold bytesIn at h
  cases ro
  · exact rng_bytes h hn
  · obtain ⟨h0, hh, hm⟩ := h
    obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
    exact range_of_owns' hok hn (bytesRO_phys bs a h₁ hp)

theorem wl {A B R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (A ∗ B) ∗ R) :
    ∃ F : SepProp, m ⊨ UserSpace.within A ∗ F := ⟨_, within_split' h⟩

theorem within_rest {A B R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (A ∗ B) ∗ R) :
    m ⊨ UserSpace.within B ∗ (UserSpace.within A ∗ R) :=
  Satisfies.of_eq (within_split' h) (by ac_rfl)

theorem wr {A B R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (A ∗ B) ∗ R) :
    ∃ F : SepProp, m ⊨ UserSpace.within B ∗ F := ⟨_, within_rest h⟩


end AeadNoLeaksK0.HashAd.W

end
end

section
section
/-! # `.Lpoly_hash_ad_internal` meets `hashAdSpec` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK0.HashAd

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw Poly1305Boringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

theorem lookup_seal : lookup "chacha20_poly1305_seal" bsslAeadText.symbols = some (F + 320) := by
  unfold bsslAeadText F; decide +kernel

theorem hashAdAddr_eq (pl : Placement) : hashAdAddr pl = A pl 0 := by
  unfold hashAdAddr A
  rw [fnAddr_of lookup_seal, show F + 4 * 0 = F from rfl,
    show F + 320 = F + 320 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc,
    show (BitVec.ofNat 64 320 : BitVec 64) = 320#64 from rfl, BitVec.add_sub_cancel]

theorem hashAd_dev : codeOk hashAdAddr (fun _ _ => hashAdSpec.keepsTrace) := by
  refine codeOk_of fun cpu env ex x R s0 hE hw => ?_
  obtain ⟨hEnv, hpc, hrun, hpre, hal, hCL⟩ := hE
  have hP := placeable hEnv
  have hcpu : CpuHas bits cpu := by
    intro b hb
    simp only [bits, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact (cpuOk hEnv).1
    · exact (cpuOk hEnv).2
  obtain ⟨ro, ad⟩ := x
  have hpc' : s0.pc = A env.pl 0 := by rw [hpc, hashAdAddr_eq]
  simp only [hashAdSpec, Spec.keepsTrace] at hpre hw
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨hx4, hcl, hx15, hx10⟩, hmem⟩ := hpre
  have rd : ∀ i : BitVec 5, i ≠ 31#5 → s0.readReg64 (.gpr i) = s0.regs.regs i :=
    fun i hi => readGpr_eq s0 i hi
  have hrd : Readable s0.mem (s0.regs.regs 3#5) ad := by
    rw [← rd 3#5 (by decide)]
    exact readable_of_bytesIn (ro := ro) (F := Lent env.pl ∗ R) hmem
  have hlen : ad.length < 2 ^ 60 := by
    by_cases h0 : ad.length = 0
    · omega
    obtain ⟨F1, h1⟩ := W.wl hw
    obtain ⟨F2, h2⟩ := W.wr h1
    have := W.rng_bytesIn h2 (by omega)
    unfold UserSpace.Range at this
    omega
  -- registers at entry
  have r4 : s0.regs.regs 4#5 = BitVec.ofNat 64 ad.length := by
    rw [← rd 4#5 (by decide)]; apply BitVec.eq_of_toNat_eq; rw [hx4]; simp; omega
  have r15 : s0.regs.regs 15#5 = 1#64 := by rw [← rd 15#5 (by decide)]; exact hx15
  have r10 : (s0.regs.regs 10#5).toNat ≤ 4 := by rw [← rd 10#5 (by decide)]; exact hx10
  have eR : rOf s0 = keyR s0.regs.regs := by
    unfold rOf keyR; rw [rd 16#5 (by decide), rd 17#5 (by decide)]
  have eA : accOf s0 = accR s0.regs.regs := by
    unfold accOf accR; rw [rd 8#5 (by decide), rd 9#5 (by decide), rd 10#5 (by decide)]
  obtain ⟨c16, c17⟩ := clamp_limbs _ hcl
  have l16 : (s0.regs.regs 16#5).toNat < 2 ^ 60 := by
    rw [eR] at c16; unfold keyR at c16; have := (s0.regs.regs 16#5).isLt; omega
  have l17 : (s0.regs.regs 17#5).toNat < 2 ^ 60 := by
    rw [eR] at c17; unfold keyR at c17; have := (s0.regs.regs 16#5).isLt; omega
  have e0 : s0 = St env.pl s0 0 s0.regs.regs s0.pstate s0.vregs.regs := by
    unfold St; rw [← hpc']; exact (mkS_self s0).symm
  have hm := mloop (ex := ex) hcpu hP hrun hCL (s0.regs.regs 3#5) ad hlen hrd s0.regs.regs
    s0.vregs.regs (accOf s0) r15 l16 l17 (ad.length / 16) 0 s0.regs.regs s0.pstate (by omega)
    (keep_refl _) (by simp) (by rw [r4]; simp) r10 (by simp [eA, accumulate_nil])
  rw [← e0] at hm
  refine Reach.mono hm ?_
  rintro _ ⟨r', ps', v', rfl, hk, hvo, b10, hacc⟩
  have h30 : s0.readReg64 .lr = s0.regs.regs 30#5 := rd 30#5 (by decide)
  have kg : ∀ i : BitVec 5, i.toNat ∉ hashAdWrites → i ≠ 31#5 →
      (mkS s0 (s0.regs.regs 30#5) r' s0.sp ps' s0.mem v').readReg64 (.gpr i) =
        s0.readReg64 (.gpr i) := by
    intro i hi h31
    rw [mkS_readGpr, if_neg h31, rd i h31, hk i hi]
  refine ⟨⟨h30.symm, rfl, hrun⟩, ⟨rfl, ?_⟩, ?_⟩
  · refine ⟨kg 19#5 (by decide) (by decide), kg 20#5 (by decide) (by decide),
      kg 21#5 (by decide) (by decide), kg 22#5 (by decide) (by decide),
      kg 23#5 (by decide) (by decide), kg 24#5 (by decide) (by decide),
      kg 25#5 (by decide) (by decide), kg 26#5 (by decide) (by decide),
      kg 27#5 (by decide) (by decide), kg 28#5 (by decide) (by decide),
      kg 29#5 (by decide) (by decide), ?_⟩
    simp only [calleeSavedVRegs, VRegFile.calleeSaved, mkS, VRegFile.read]
    rw [hvo 8#5 (by decide), hvo 9#5 (by decide), hvo 10#5 (by decide), hvo 11#5 (by decide),
      hvo 12#5 (by decide), hvo 13#5 (by decide), hvo 14#5 (by decide), hvo 15#5 (by decide)]
  · simp only [hashAdSpec, Spec.keepsTrace]
    rw [sepConj_assoc, sat_pure_sep]
    refine ⟨rfl, ?_⟩
    rw [sepConj_assoc, sat_pure_sep]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hmem⟩
    · rw [mkS_readGpr, if_neg (by decide)]; exact b10
    · have e : accOf (mkS s0 (s0.regs.regs 30#5) r' s0.sp ps' s0.mem v') = accR r' := by
        unfold accOf accR; simp
      rw [e, hacc, eR, eA]
    · intro i hi
      show r' i = s0.regs.regs i
      exact hk i hi
    · intro i hi
      show v' i = s0.vregs.regs i
      exact hvo i hi

end AeadNoLeaksK0.HashAd

alias AeadNoLeaksBoringssl.codeOk_poly_hash_ad_internal_dev := AeadNoLeaksK0.HashAd.hashAd_dev

end
end

section
open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (hashAdAddr hashAdSpec)
open AeadNoLeaksBoringssl

theorem solution :
    codeOk hashAdAddr (fun _ _ => hashAdSpec.keepsTrace) := by
  apply AeadNoLeaksBoringssl.codeOk_poly_hash_ad_internal_dev <;> assumption

end
