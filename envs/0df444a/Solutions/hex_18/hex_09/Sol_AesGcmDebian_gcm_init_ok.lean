-- Prove2me | solution 1 for AesGcmDebian.gcm_init_ok
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-28T23:18:16.671523+00:00
-- url     : https://prove2.me/submissions/cec7a84c-7eb4-4102-ba8e-df5baf149b39

import Definitions.hex_4a.hex_3d.Def_AesGcmDebian_GcmRep
import Definitions.hex_ea.hex_e0.Def_AesGcmDebian_PlacedObj
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_f6.hex_6f.Thm_AesGcmDebian_publicOk_aes_v8_encrypt
import Theorems.hex_62.hex_5a.Thm_AesGcmDebian_publicOk_gcm_init_v8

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
theorem holds_sepExists_iff {α : Sort _} {P : α → SepProp} {h : Heap} :
    (sepExists P).holds h ↔ ∃ x, (P x).holds h := Iff.rfl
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

theorem Entails.trans {P Q R : SepProp} (h1 : P ⊢ Q) (h2 : Q ⊢ R) : P ⊢ R :=
  SepProp.entails_iff.mpr fun h hp => SepProp.entails_iff.mp h2 h (SepProp.entails_iff.mp h1 h hp)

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

/-- Left commutativity of separating conjunction: `P ∗ (Q ∗ R) = Q ∗ (P ∗ R)`. -/
theorem sepConj_left_comm (P Q R : SepProp) : (P ∗ (Q ∗ R)) = (Q ∗ (P ∗ R)) := by
  rw [← sepConj_assoc, sepConj_comm P Q, sepConj_assoc]

instance instAssociativeSepConj : Std.Associative SepProp.sepConj where
  assoc := sepConj_assoc

instance instCommutativeSepConj : Std.Commutative SepProp.sepConj where
  comm := sepConj_comm

theorem Entails.of_eq {P Q : SepProp} (heq : P = Q := by ac_rfl) : P ⊢ Q :=
  heq ▸ Entails.refl P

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

theorem pointsToBytes_cons (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (a ↦ₛ (b :: bs)) = (a ↦₈ b) ∗ ((a + 1#64) ↦ₛ bs) := rfl
theorem pointsToBytes_nil (a : BitVec 64) : (a ↦ₛ ([] : List (BitVec 8))) = emp := rfl

namespace Heap

/-- `h` with the cell at `x` replaced by `c`. -/
def upd (h : Heap) (x : BitVec 64) (c : HeapCell) : Heap :=
  { h with phys := fun y => if y = x then some c else h.phys y }

theorem upd_union_left (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) :
    (h₁.union h₂).upd x c = (h₁.upd x c).union h₂ := by
  apply Heap.ext
  · funext y; by_cases hy : y = x <;> simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem upd_union_right (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) (hx : h₁.phys x = none) :
    (h₁.union h₂).upd x c = h₁.union (h₂.upd x c) := by
  apply Heap.ext
  · funext y; by_cases hy : y = x
    · subst hy; simp [upd, union, hx]
    · simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem Disjoint.upd_left {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₂.phys x = none) : (h₁.upd x c).Disjoint h₂ := by
  refine ⟨fun y => ?_, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2⟩
  by_cases hy : y = x
  · subst hy; exact Or.inr (Or.inl hx)
  · simp only [upd, hy, if_false]; exact hd.1 y

theorem Disjoint.upd_right {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₁.phys x = none) : h₁.Disjoint (h₂.upd x c) :=
  (hd.symm.upd_left c hx).symm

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

theorem read8_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).read8 x = v := by
  simp [write8, read8]

theorem read8_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).read8 y = m.read8 y := by
  simp [write8, read8, h]

theorem perm_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).perm y = m.perm y := by
  by_cases h : y = x
  · subst h; simp only [write8, perm, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, perm, h]

theorem isAnon_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isAnon y = m.isAnon y := by
  by_cases h : y = x
  · subst h; simp only [write8, isAnon, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, isAnon, h]

theorem isLazyFree_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isLazyFree x = false := by
  simp only [write8, isLazyFree, rawPerm, if_true]
  cases hc : m.cells x with
  | none => rfl
  | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl

theorem isLazyFree_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).isLazyFree y = m.isLazyFree y := by
  simp [write8, isLazyFree, h]

end Memory

namespace Heap

theorem Matches.upd_write {h : Heap} {m : Memory} (hm : h.Matches m) {x : BitVec 64} {b : BitVec 8}
    (hx : h.phys x = some (.rw b)) (v : BitVec 8) :
    (h.upd x (.rw v)).Matches (m.write8 x v) := by
  refine ⟨fun y c hy => ?_, hm.2.1, fun y hy => ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      simp only [upd, if_true, Option.some.injEq] at hy
      subst hy
      have h0 := hm.1 y _ hx
      simp only at h0
      refine ⟨Memory.read8_write8_same' _ _ _, ?_, Memory.isLazyFree_write8_same' _ _ _⟩
      rw [Memory.perm_write8']; exact h0.2.1
    · simp only [upd, hyx, if_false] at hy
      have h0 := hm.1 y c hy
      rw [Memory.read8_write8_ne' _ _ hyx, Memory.perm_write8', Memory.isLazyFree_write8_ne' _ _ hyx]
      exact h0
  · have h0 := hm.2.2 y hy
    rw [Memory.perm_write8', Memory.isAnon_write8']; exact h0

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

theorem bytes_upd : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length) (v : BitVec 8),
      (a ↦ₛ bs.set j v).holds (h.upd (a + BitVec.ofNat 64 j) (.rw v))
  | _, [], _, _, j, hj, _ => by simp at hj
  | a, b :: bs, h, hh, j, hj, v => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    have h2a : h2.phys a = none :=
      Heap.rw_phys_right_none hd (b := b) (by simp [Heap.singleton])
    cases j with
    | zero =>
      simp only [List.set_cons_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      rw [Heap.upd_union_left]
      refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singleton a v, h2, ?_, ?_, rfl, h2h⟩
      · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
          by_cases hy : y = a
          · subst hy; exact Or.inr (Or.inl h2a)
          · exact Or.inl (by simp [Heap.singleton, hy])) rfl
      · apply Heap.ext
        · funext y; by_cases hy : y = a <;> simp [Heap.upd, Heap.union, Heap.singleton, hy]
        · rfl
        · rfl
        · rfl
    | succ j =>
      have hj' : j < bs.length := by simp at hj; omega
      have ih := bytes_upd h2h j hj' v
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hph := bytes_phys h2h j hj'
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he; rw [he] at hph; rw [h2a] at hph; cases hph
      have h1x : (Heap.singleton a b).phys (a + 1#64 + BitVec.ofNat 64 j) = none := by
        simp [Heap.singleton, hne]
      rw [ha, Heap.upd_union_right _ _ _ _ h1x, List.set_cons_succ]
      exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_right _ h1x, rfl, rfl, ih⟩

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

theorem sat_bytes_write {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) (v : BitVec 8) :
    (m.write8 (a + BitVec.ofNat 64 j) v) ⊨ (a ↦ₛ bs.set j v) ∗ F := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  refine SepProp.satisfies_iff.mpr ⟨(h1.upd (a + BitVec.ofNat 64 j) (.rw v)).union h2, ?_, ?_⟩
  · exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_left _ (Heap.rw_phys_right_none hd hp), rfl,
      bytes_upd h1h j hj v, h2h⟩
  · rw [← Heap.upd_union_left]
    exact hm.upd_write (b := bs[j]) (by simp [Heap.union, hp]) v

/-! ## Splitting byte slices -/

theorem pointsToBytes_append (a : BitVec 64) (xs ys : List (BitVec 8)) :
    (a ↦ₛ (xs ++ ys)) = (a ↦ₛ xs) ∗ ((a + BitVec.ofNat 64 xs.length) ↦ₛ ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToBytes_nil]
  | cons x xs ih =>
    rw [List.cons_append, pointsToBytes_cons, pointsToBytes_cons, ih, sepConj_assoc]
    have e : a + 1#64 + BitVec.ofNat 64 xs.length = a + BitVec.ofNat 64 (x :: xs).length := by
      simp only [List.length_cons]; rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [e]

theorem pointsToBytes_split (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : n ≤ bs.length) :
    (a ↦ₛ bs) = (a ↦ₛ bs.take n) ∗ ((a + BitVec.ofNat 64 n) ↦ₛ bs.drop n) := by
  have h := pointsToBytes_append a (bs.take n) (bs.drop n)
  rw [List.take_append_drop, List.length_take_of_le hn] at h
  exact h

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

theorem pointsTo64_eq_bytes (a : BitVec 64) (v : BitVec 64) :
    (a ↦₆₄ v) = (a ↦ₛ unpack64 v) := by
  simp only [pointsTo64, unpack64, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp,
    BitVec.add_zero]
  have h2 : a + 1#64 + 1#64 = a + 2#64 := by bv_omega
  have h3 : a + 2#64 + 1#64 = a + 3#64 := by bv_omega
  have h4 : a + 3#64 + 1#64 = a + 4#64 := by bv_omega
  have h5 : a + 4#64 + 1#64 = a + 5#64 := by bv_omega
  have h6 : a + 5#64 + 1#64 = a + 6#64 := by bv_omega
  have h7 : a + 6#64 + 1#64 = a + 7#64 := by bv_omega
  rw [h2, h3, h4, h5, h6, h7]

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

theorem sepExists_sepConj {α : Sort _} (P : α → SepProp) (Q : SepProp) :
    ((∃∗ x, P x) ∗ Q) = ∃∗ x, (P x ∗ Q) := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_sepExists_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩; exact ⟨x, h₁, h₂, hd, rfl, hp, hq⟩
  · rintro ⟨x, h₁, h₂, hd, rfl, hp, hq⟩; exact ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩

theorem sat_sepExists {m : Memory} {α : Sort _} {P : α → SepProp} :
    (m ⊨ ∃∗ x, P x) ↔ ∃ x, m ⊨ P x := by
  constructor
  · intro hs
    obtain ⟨h, ⟨x, hp⟩, hm⟩ := SepProp.satisfies_iff.mp hs
    exact ⟨x, SepProp.satisfies_iff.mpr ⟨h, hp, hm⟩⟩
  · rintro ⟨x, hs⟩
    obtain ⟨h, hp, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, ⟨x, hp⟩, hm⟩

theorem regionHeap_phys (base : BitVec 64) (len : Nat) (m : Memory) (y : BitVec 64) :
    (regionHeap base len m).phys y =
      if (y - base).toNat < len then some (.rw (m.read8 y)) else none := by
  unfold regionHeap InRegion; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

theorem bytes_shape : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h →
      h.auth = (fun _ _ => none) ∧ h.frag = (fun _ _ => none) ∧ h.mapped = (fun _ => false) ∧
      ∀ y, bs.length ≤ (y - a).toNat → h.phys y = none
  | a, [], h, hh => by
    rw [pointsToBytes_nil, SepProp.holds_emp_iff] at hh; subst hh
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | a, b :: bs, h, hh => by
    obtain ⟨h1, h2, _, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    obtain ⟨ha, hf, hm, hp⟩ := bytes_shape h2h
    refine ⟨?_, ?_, ?_, fun y hy => ?_⟩
    · funext γ k; simp [Heap.union, Heap.singleton, ha]
    · funext γ k; simp [Heap.union, Heap.singleton, hf]
    · funext y; simp [Heap.union, Heap.singleton, hm]
    · have hya : y ≠ a := by
        intro he; subst he; simp at hy
      have : bs.length ≤ (y - (a + 1#64)).toNat := by
        simp only [List.length_cons] at hy; bv_omega
      simp [Heap.union, Heap.singleton, hya, hp y this]

theorem bytes_entails_memRegion (a : BitVec 64) (bs : List (BitVec 8)) :
    (a ↦ₛ bs) ⊢ memRegion a bs.length := by
  intro h hh
  obtain ⟨ha, hf, hm, hp⟩ := bytes_shape hh
  refine ⟨Memory.ofFn (fun y => bs.getD (y - a).toNat 0), ?_⟩
  show h = regionHeap a bs.length _
  apply Heap.ext
  · funext y
    rw [regionHeap_phys]
    split
    · rename_i hy
      have := bytes_phys hh (y - a).toNat hy
      rw [show a + BitVec.ofNat 64 (y - a).toNat = y by bv_omega] at this
      rw [this]
      simp only [Memory.read8, Memory.ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy,
        Option.getD_some]
    · rename_i hy; exact hp y (by omega)
  · exact ha
  · exact hf
  · exact hm

theorem regionHeap_holds_bytes : ∀ (n : Nat) (a : BitVec 64) (m : Memory), n < 2 ^ 64 →
    (a ↦ₛ m.readBytes a n).holds (regionHeap a n m)
  | 0, a, m, _ => by
    show _ = _
    apply Heap.ext
    · funext y; simp [regionHeap, InRegion, Heap.empty]
    · rfl
    · rfl
    · rfl
  | n + 1, a, m, hn => by
    have ih := regionHeap_holds_bytes n (a + 1#64) m (by omega)
    refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singleton a (m.read8 a), regionHeap (a + 1#64) n m,
      ?_, ?_, rfl, ih⟩
    · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
        by_cases hy : y = a
        · subst hy; right; left
          rw [regionHeap_phys, if_neg]; bv_omega
        · left; simp [Heap.singleton, hy]) rfl
    · apply Heap.ext
      · funext y
        by_cases hy : y = a
        · subst hy
          simp only [Heap.union, Heap.singleton, if_true, regionHeap_phys]
          rw [if_pos (by bv_omega)]
        · simp only [Heap.union, Heap.singleton, hy, if_false, regionHeap_phys]
          have e : ((y - a).toNat < n + 1) ↔ ((y - (a + 1#64)).toNat < n) := by
            constructor <;> intro h <;> bv_omega
          by_cases hc : (y - (a + 1#64)).toNat < n
          · rw [if_pos (e.mpr hc), if_pos hc]
          · rw [if_neg (fun h => hc (e.mp h)), if_neg hc]
      · rfl
      · rfl
      · rfl

theorem readBytes_length (m : Memory) : ∀ (a : BitVec 64) (n : Nat), (m.readBytes a n).length = n
  | _, 0 => rfl
  | a, n + 1 => by simp [Memory.readBytes, readBytes_length m (a + 1#64) n]

theorem memRegion_entails_bytes (a : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) :
    memRegion a n ⊢ ∃∗ bs, ⌜bs.length = n⌝ ∗ (a ↦ₛ bs) := by
  intro h hh
  obtain ⟨m, hm⟩ := hh
  change h = regionHeap a n m at hm
  subst hm
  exact ⟨m.readBytes a n, pure_sepConj_holds.mpr ⟨readBytes_length m a n,
    regionHeap_holds_bytes n a m hn⟩⟩

end Arm64

end
end

section
section
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

theorem concat8_extract (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
      v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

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

theorem canWrite_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, m.perm (x + BitVec.ofNat 64 i) = some Perm.rw) → m.canWrite x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canWrite_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canWrite, Memory.allPerm] at ih ⊢
    simp [h0, ih, Perm.rw]

/-- Byte `i` of `unpack64 v`. -/
theorem unpack64_getElem (v : BitVec 64) (i : Nat) (hi : i < 8) :
    (unpack64 v)[i]'(by simp; omega) = v.extractLsb' (8 * i) 8 := by
  interval_cases i <;> rfl

theorem sat64_byte {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F)
    (i : Nat) (hi : i < 8) :
    m.read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 ∧
      m.perm (a + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 i) = false := by
  rw [pointsTo64_eq_bytes] at hs
  have := sat_bytes_read hs i (by simp; omega)
  rwa [unpack64_getElem v i hi] at this

theorem sat64_read {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F) :
    m.read64 a = v ∧ m.canRead a 8 = true ∧ m.canWrite a 8 = true := by
  refine ⟨?_, canRead_of (fun i hi => ?_), canWrite_of (fun i hi => (sat64_byte hs i hi).2.1)⟩
  · have h0 := (sat64_byte hs 0 (by omega)).1
    have h1 := (sat64_byte hs 1 (by omega)).1
    have h2 := (sat64_byte hs 2 (by omega)).1
    have h3 := (sat64_byte hs 3 (by omega)).1
    have h4 := (sat64_byte hs 4 (by omega)).1
    have h5 := (sat64_byte hs 5 (by omega)).1
    have h6 := (sat64_byte hs 6 (by omega)).1
    have h7 := (sat64_byte hs 7 (by omega)).1
    simp only [BitVec.ofNat_eq_ofNat, Nat.reduceMul] at h0 h1 h2 h3 h4 h5 h6 h7
    simp only [Memory.read64]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    exact concat8_extract v
  · have := sat64_byte hs i hi
    rw [this.2.1]; exact ⟨rfl, this.2.2⟩

theorem sat64_write {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F)
    (w : BitVec 64) : m.write64 a w ⊨ (a ↦₆₄ w) ∗ F := by
  rw [pointsTo64_eq_bytes] at hs ⊢
  have e : ∀ i : Nat, a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 i := fun _ => rfl
  have s0 := sat_bytes_write hs 0 (by simp) (w.extractLsb' 0 8)
  have s1 := sat_bytes_write s0 1 (by simp) (w.extractLsb' 8 8)
  have s2 := sat_bytes_write s1 2 (by simp) (w.extractLsb' 16 8)
  have s3 := sat_bytes_write s2 3 (by simp) (w.extractLsb' 24 8)
  have s4 := sat_bytes_write s3 4 (by simp) (w.extractLsb' 32 8)
  have s5 := sat_bytes_write s4 5 (by simp) (w.extractLsb' 40 8)
  have s6 := sat_bytes_write s5 6 (by simp) (w.extractLsb' 48 8)
  have s7 := sat_bytes_write s6 7 (by simp) (w.extractLsb' 56 8)
  clear e
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s7
  simp only [Memory.write64, BitVec.add_zero]
  convert s7 using 3
  simp [unpack64]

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

namespace AesGcmFw


open Arm64

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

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

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AesGcmFw

end
end

section
section
/-! # Execution by backward chaining, and the loop rules

`Reach p s Q`: from `s` the program `p` reaches a state satisfying `Q`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmFw

open Arm64 Arm64.Obj

def Reach (p : Program) (s : State) (Q : State → Prop) : Prop := ∃ sf, Steps p s sf ∧ Q sf

theorem Steps.trans' {p : Program} {a b c : State} (h1 : Steps p a b) (h2 : Steps p b c) :
    Steps p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact Steps.step h (ih h2)

theorem Reach.done {p : Program} {s : State} {Q : State → Prop} (h : Q s) : Reach p s Q :=
  ⟨s, Steps.refl s, h⟩

theorem Reach.exec {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i)
    (h : Reach p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach p s Q := by
  obtain ⟨sf, hst, hq⟩ := h
  exact ⟨sf, Steps.step (Step.exec hrun hf) hst, hq⟩

theorem Reach.steps {p : Program} {s s' : State} {Q : State → Prop} (h1 : Steps p s s')
    (h : Reach p s' Q) : Reach p s Q := by
  obtain ⟨sf, hst, hq⟩ := h
  exact ⟨sf, Steps.trans' h1 hst, hq⟩

/-- Rewrite the current state (`mkS …`) into an equal one. -/
theorem Reach.congr {p : Program} {s s' : State} {Q : State → Prop} (h : s' = s)
    (hr : Reach p s' Q) : Reach p s Q := h ▸ hr

/-- One instruction on an abstract state: fetch `i`, compute `execInstWithSvc` (rewrite it with
the `ex_*` lemmas). -/
theorem Reach.mk {p : Program} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running)
    (hf : p.fetchMem m pc = some i)
    (h : Reach p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q) :
    Reach p (mkS s0 pc r sp ps m v) Q :=
  Reach.exec hrun hf h

/-- One step, keeping track of the loaded code. -/
theorem Reach.mkC {p : Program} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running) (hCL : p.CodeLoaded m)
    (hf : p.fetchMem m pc = some i)
    (h : p.CodeLoaded (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)).mem →
      Reach p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q) :
    Reach p (mkS s0 pc r sp ps m v) Q := by
  have hst : Step p (mkS s0 pc r sp ps m v) (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) :=
    Step.exec hrun hf
  exact Reach.exec hrun hf (h (Arm64Facts.steps_codeLoaded_v2 (Steps.step hst (Steps.refl _)) hCL))

/-- Code loaded before stays loaded after any run. -/
theorem codeLoaded_steps {p : Program} {s s' : State} (h : Steps p s s') (hL : p.CodeLoaded s.mem) :
    p.CodeLoaded s'.mem := Arm64Facts.steps_codeLoaded_v2 h hL

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- `pc + 4` at an address `base + k`. -/
theorem pc4 (b : BitVec 64) (k : Nat) :
    b + BitVec.ofNat 64 k + 4#64 = b + BitVec.ofNat 64 (k + 4) :=
  pc_add b k 4

/-! ## Loops -/

end AesGcmFw

end
end

section
section
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmLib.program pl ex`. No hook has its entry point inside the text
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

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebian

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  opensslDebianAesGcmLib.program pl ex

abbrev T : CodeBlock := opensslDebianAesGcmText

theorem lib_text : opensslDebianAesGcmLib.text = opensslDebianAesGcmText := by
  unfold opensslDebianAesGcmLib; rfl

theorem text_code : opensslDebianAesGcmText.code = opensslDebianAesGcmPlacedCode := by
  unfold opensslDebianAesGcmText; rfl

theorem code_length : opensslDebianAesGcmPlacedCode.length = 66656 := by decide +kernel

theorem text_length : opensslDebianAesGcmLib.text.code.length = 66656 := by
  rw [lib_text, text_code, code_length]

theorem text_externs : opensslDebianAesGcmText.externs =
    ["AES_set_encrypt_key", "CRYPTO_clear_free", "CRYPTO_malloc", "CRYPTO_memcmp", "memcpy",
      "memset"] := by unfold opensslDebianAesGcmText; rfl

theorem text_align : opensslDebianAesGcmText.align = 32 := by unfold opensslDebianAesGcmText; rfl

theorem text_weak : opensslDebianAesGcmText.weakRefs = [] := by unfold opensslDebianAesGcmText; rfl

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
    (opensslDebianAesGcmLib.text.patched pl).length = 66656 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = opensslDebianAesGcmLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

theorem placeable {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    opensslDebianAesGcmLib.Placeable pl := h.1
theorem gotLocal {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    GotLocalRelaxed pl := h.2.1
theorem armcapUniform {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    ArmcapUniform pl := h.2.2.1
theorem hooksOk {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    HooksOk ex := h.2.2.2.1
theorem linkOk {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    Link.PlacedLib.LinkOk opensslDebianAesGcmLib pl ex := h.2.2.2.2

theorem textPlaceable {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) :
    opensslDebianAesGcmText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) :
    pl.base.toNat + 66656 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) (e : String)
    (he : e ∈ opensslDebianAesGcmText.externs) : 66656 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((opensslDebianAesGcmText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (opensslDebianAesGcmText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 66656) :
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

/-- The stub lookup returns the hook of `e` when hooks agree at equal addresses. -/
theorem findSome_stub {pl : Placement} {ex : String → Option (State → State)} {fns : List String}
    (hag : Link.HooksAgree fns pl.ρ ex) (e : String) (he : e ∈ fns) :
    ∀ L : List String, (∀ x ∈ L, x ∈ fns) →
      (L.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (pl.ρ e - pl.base).toNat then ex n else none) =
      if L.any (fun e' => (pl.ρ e' - pl.base).toNat == (pl.ρ e - pl.base).toNat) then ex e else none
  | [], _ => by simp
  | a :: L, hL => by
    have ih := findSome_stub hag e he L (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.findSome?_cons, List.any_cons]
    by_cases hc : (pl.ρ a - pl.base).toNat = (pl.ρ e - pl.base).toNat
    · have hρ : pl.ρ a = pl.ρ e := by
        have := BitVec.eq_of_toNat_eq hc
        simpa using this
      have hx : ex a = ex e := hag a (hL a (by simp)) e he hρ
      simp only [hc, beq_self_eq_true, if_true, Bool.true_or, hx]
      cases h : ex e with
      | none => simp only [ih]; split <;> simp [h]
      | some f => rfl
    · have hc' : ((pl.ρ a - pl.base).toNat == (pl.ρ e - pl.base).toNat) = false := by
        simpa using hc
      simp only [hc', Bool.false_eq_true, if_false, Bool.false_or, ih]

theorem externFns_eq : Link.PlacedLib.externFns opensslDebianAesGcmLib =
    opensslDebianAesGcmText.externs := by
  unfold Link.PlacedLib.externFns
  rw [lib_text, text_externs]
  unfold opensslDebianAesGcmLib opensslDebianAesGcmData
  decide

/-- Under `LinkOk`, the hook found at an external function's address is its own. -/
theorem hook_extern {pl : Placement} {ex : String → Option (State → State)}
    (hL : Link.PlacedLib.LinkOk opensslDebianAesGcmLib pl ex) (e : String)
    (he : e ∈ opensslDebianAesGcmText.externs) :
    (P pl ex).externAt? (pl.ρ e) = ex e := by
  have h := findSome_stub hL.1 e (externFns_eq ▸ he) opensslDebianAesGcmText.externs
    (fun x hx => externFns_eq ▸ hx)
  have hany : opensslDebianAesGcmText.externs.any
      (fun e' => (pl.ρ e' - pl.base).toNat == (pl.ρ e - pl.base).toNat) = true := by
    rw [List.any_eq_true]; exact ⟨e, he, by simp⟩
  rw [hany, if_pos rfl] at h
  rw [prog_externAt, h]
  cases ex e with
  | some f => rfl
  | none =>
    rw [Option.none_or, findSome_none]; intro x _; exact ite_self _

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
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 66656) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (opensslDebianAesGcmLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 66656 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := opensslDebianAesGcmLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((opensslDebianAesGcmLib.text.patched pl).drop off).take 4)[k]'(by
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
    (hP : opensslDebianAesGcmLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 66656) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (opensslDebianAesGcmText.patchedWord pl off) := by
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
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 66656 by omega), Option.isSome_none,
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
    (h : opensslDebianAesGcmText.relocAt? off = none) :
    opensslDebianAesGcmText.patchedWord pl off = opensslDebianAesGcmText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (opensslDebianAesGcmPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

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
    (hi : i < W.length) : opensslDebianAesGcmText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 66656)
    (hr : opensslDebianAesGcmText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (opensslDebianAesGcmText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : opensslDebianAesGcmText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmText.symbols = some off) :
    opensslDebianAesGcmLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AesGcmFw

end
end

section
section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj

theorem awc_false_fst (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_setWidth]
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_stp64_pre_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw1 : m.canWrite (sp + off) 8 = true)
    (hw2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.PreIndex .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp + off) ps
        ((m.write64 (sp + off) (r a)).write64 (sp + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw1, hw2, ha, hb,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_stp64_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw1 : m.canWrite (sp + off) 8 = true)
    (hw2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (sp + off) (r a)).write64 (sp + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw1, hw2, ha, hb,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_stp64_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hw1 : m.canWrite (r n + off) 8 = true)
    (hw2 : m.canWrite (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps
        ((m.write64 (r n + off) (r a)).write64 (r n + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, ha, hb, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldp64_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead (sp + off) 8 = true)
    (hr2 : m.canRead (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 (sp + off))) b (m.read64 (sp + off + 8#64)))
        sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr1, hr2, ha, hb,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldp64_post_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead sp 8 = true)
    (hr2 : m.canRead (sp + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex .sp off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 sp)) b (m.read64 (sp + 8#64)))
        (sp + off) ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr1, hr2, ha, hb,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldp64_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hr1 : m.canRead (r n + off) 8 = true)
    (hr2 : m.canRead (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 (r n + off))) b (m.read64 (r n + off + 8#64)))
        sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr1, hr2, ha, hb, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldr64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 (r n + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ha, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_mov (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd, hn]

theorem ex_add_gpr_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

theorem ex_add_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd, hn]

theorem ex_movz32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((imm.zeroExtend 64).truncate 32 |>.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

theorem ex_bl (off : BitVec 64) :
    execInstWithSvc svc (.bl off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + off) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc]

theorem ex_hint (k : BitVec 7) :
    execInstWithSvc svc (.hint k) (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_nop :
    execInstWithSvc svc .nop (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_movz64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

theorem ex_str64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ha, hn,
    Memory.writeSized, AddrMode.baseReg]

end exec

/-! ## Flags of `cmp` -/

theorem al16_iff (x : BitVec 64) : (x &&& 0b1111#64 = 0#64) ↔ x.toNat % 16 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  have : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  simp

theorem al16_sub (x : BitVec 64) (k : Nat) (hk : k % 16 = 0) (hk2 : k < 2 ^ 64)
    (h : x &&& 0b1111#64 = 0#64) : (x - BitVec.ofNat 64 k) &&& 0b1111#64 = 0#64 := by
  rw [al16_iff] at h ⊢
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2]
  have := x.isLt
  omega

theorem sat_false {m : Memory} {F : SepProp} (h : m ⊨ ⌜False⌝ ∗ F) : False :=
  (sat_pure_sep.mp h).1

end AesGcmFw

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

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebian

/-! ## Decoding by masks -/

theorem beq_false_of_mask {w K A M C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A &&& M) :
    (w &&& M == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, ← hK, BitVec.and_assoc, BitVec.and_comm M K, ← BitVec.and_assoc]

theorem beq_false_of_mask' {w K A C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A) :
    (w == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, hK]

theorem decode_adr_class (w : BitVec 32) (hK : w &&& 0x1f000000#32 = 0x10000000#32) :
    decode w = some (.adr (w.getLsbD 31) (Reg.fromZRBits (w.extractLsb' 0 5))
      (if w.getLsbD 31 then ((w.extractLsb' 5 19 ++ w.extractLsb' 29 2).signExtend 64) <<< 12
       else (w.extractLsb' 5 19 ++ w.extractLsb' 29 2).signExtend 64)) := by
  rw [decode]
  simp only [beq_false_of_mask' hK (C := 0xd503201f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4000001#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4200000#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd503201f#32) (M := 0xfffff01f#32) (by decide),
    beq_false_of_mask hK (C := 0#32) (M := 0xffff0000#32) (by decide),
    beq_false_of_mask hK (C := 0xd50b7420#32) (M := 0xffffffe0#32) (by decide), hK]
  simp

theorem decode_addimm_class (w : BitVec 32) (hK : w &&& 0x1f800000#32 = 0x11000000#32) :
    decode w = some (
      let op := AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29)
      .addSubImm (RegWidth.ofBool (w.getLsbD 31)) op
        (if op.setsFlags then Reg.fromZRBits (w.extractLsb' 0 5) else Reg.fromSPBits (w.extractLsb' 0 5))
        (Reg.fromSPBits (w.extractLsb' 5 5)) (w.extractLsb' 10 12) (w.getLsbD 22)) := by
  rw [decode]
  simp only [beq_false_of_mask' hK (C := 0xd503201f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4000001#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4200000#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd503201f#32) (M := 0xfffff01f#32) (by decide),
    beq_false_of_mask hK (C := 0#32) (M := 0xffff0000#32) (by decide),
    beq_false_of_mask hK (C := 0xd50b7420#32) (M := 0xffffffe0#32) (by decide),
    beq_false_of_mask hK (C := 0x10000000#32) (M := 0x1f000000#32) (by decide), hK]
  simp

theorem decode_ldr64 (w : BitVec 32) (hK : w &&& 0xffc00000#32 = 0xf9400000#32) :
    decode w = some (.ldr .W64 .X64 false (Reg.fromZRBits (w.extractLsb' 0 5))
      (.Offset (Reg.fromSPBits (w.extractLsb' 5 5))
        (((w.extractLsb' 10 12).zeroExtend 64) <<< 3))) := by
  rw [decode]
  simp (config := {maxSteps := 4000000}) (disch := decide) only [beq_false_of_mask hK,
    beq_false_of_mask' hK, Bool.false_and, Bool.or_false, if_false, Bool.false_eq_true]
  have hb := fun i => (show (w.getLsbD i && (0xffc00000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hK])
  have hc : (w &&& 0x3f000000#32 == 0x39000000#32) = true := by
    simp only [beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [BitVec.getLsbD_and] at this ⊢
    interval_cases i <;> simp_all
  have e30 : BitVec.extractLsb' 30 2 w = 3#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb (30 + i)
    simp only [BitVec.getLsbD_extractLsb'] at this ⊢
    interval_cases i <;> simp_all
  have e22 : BitVec.extractLsb' 22 2 w = 1#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb (22 + i)
    simp only [BitVec.getLsbD_extractLsb'] at this ⊢
    interval_cases i <;> simp_all
  rw [if_pos hc, e30, e22]
  rfl

theorem decode_branch (w : BitVec 32) (hK : w &&& 0x7c000000#32 = 0x14000000#32) :
    decode w = some (if w.getLsbD 31 then .bl (((w.extractLsb' 0 26).signExtend 64) <<< 2)
      else .b (((w.extractLsb' 0 26).signExtend 64) <<< 2)) := by
  rw [decode]
  simp (config := {maxSteps := 4000000}) (disch := decide) only [beq_false_of_mask hK,
    beq_false_of_mask' hK, Bool.false_and, Bool.or_false, if_false, Bool.false_eq_true]
  rw [if_pos (by simpa using hK)]
  split <;> rfl

/-! ## Page arithmetic -/

theorem hi_bits32 (D : BitVec 64) (h1 : -(2^32:Int) ≤ D.toInt) (h2 : D.toInt < 2^32) :
    ∀ i, 32 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 32 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem hi_bits20 (D : BitVec 64) (h1 : -(2^20:Int) ≤ D.toInt) (h2 : D.toInt < 2^20) :
    ∀ i, 20 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 20 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem hi_bits27 (D : BitVec 64) (h1 : -(2^27:Int) ≤ D.toInt) (h2 : D.toInt < 2^27) :
    ∀ i, 27 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 27 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem pageOf_eq (x : BitVec 64) : pageOf x = (x >>> 12) <<< 12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [pageOf, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

theorem pageOf_toNat (x : BitVec 64) : (pageOf x).toNat = x.toNat / 4096 * 4096 := by
  rw [pageOf_eq]; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]; omega

theorem lo_bits (a b : BitVec 64) : ∀ i, i < 12 → (pageOf a - pageOf b).getLsbD i = false := by
  intro i hi
  have h : (pageOf a - pageOf b).toNat % 4096 = 0 := by
    rw [BitVec.toNat_sub, pageOf_toNat, pageOf_toNat]
    have := a.isLt; have := b.isLt; omega
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  generalize (pageOf a - pageOf b).toNat = n at h ⊢
  interval_cases i <;> simp <;> omega

theorem pageOf_add_lo (T : BitVec 64) : pageOf T + (T &&& 0xfff#64) = T := by
  apply BitVec.eq_of_toNat_eq
  have h2 : (T &&& 0xfff#64).toNat = T.toNat % 4096 := by
    rw [BitVec.toNat_and]
    have : (0xfff#64 : BitVec 64).toNat = 2 ^ 12 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_add, pageOf_toNat, h2]
  have := T.isLt; omega

theorem page_add_lo (T : BitVec 64) : pageOf T + (T.extractLsb' 0 12).setWidth 64 = T := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, pageOf_toNat]
  simp [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat]
  have := T.isLt; omega

/-! ## The patched words decode -/

theorem decode_adrp {W : BitVec 32} (hW : W &&& 0x9f000000#32 = 0x90000000#32) {Pl Tg : BitVec 64}
    (hr : AdrpInRange Pl Tg) :
    decode (adrpWord W Pl Tg) =
      some (.adr true (Reg.fromZRBits (W.extractLsb' 0 5)) (pageOf Tg - pageOf Pl)) := by
  unfold adrpWord
  have hlo := lo_bits Tg Pl
  have hhi := hi_bits32 _ hr.1 hr.2
  generalize pageOf Tg - pageOf Pl = D at hlo hhi
  have hb := fun i => (show (W.getLsbD i && (0x9f000000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hW])
  have hm : adrpWordOff W D &&& 0x1f000000#32 = 0x10000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [adrpWordOff, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have b31 : (adrpWordOff W D).getLsbD 31 = true := by
    have := hb 31
    simp only [adrpWordOff, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    simp_all
  have rd : (adrpWordOff W D).extractLsb' 0 5 = W.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrpWordOff, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have off : ((adrpWordOff W D).extractLsb' 5 19 ++
      (adrpWordOff W D).extractLsb' 29 2).signExtend 64 <<< 12 = D := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrpWordOff, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.msb_append, BitVec.getMsbD]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | exact hlo _ (by omega) | exact hhi _ (by omega) (by omega) |
        exact (hhi _ (by omega) (by omega)).symm
  rw [decode_adr_class _ hm, b31, rd, if_pos rfl, off]

theorem decode_adrRelaxed (A : BitVec 32) {Pl Tg : BitVec 64} (hr : AdrInRange Pl Tg) :
    decode (adrWord (adrTemplate A) Pl Tg) =
      some (.adr false (Reg.fromZRBits (A.extractLsb' 0 5)) (Tg - Pl)) := by
  have hhi := hi_bits20 _ hr.1 hr.2
  unfold adrWord
  generalize Tg - Pl = D at hhi
  have hm : adrWordOff (adrTemplate A) D &&& 0x1f000000#32 = 0x10000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, adrTemplate, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have b31 : (adrWordOff (adrTemplate A) D).getLsbD 31 = false := by
    simp [adrWordOff, adrTemplate]
  have rd : (adrWordOff (adrTemplate A) D).extractLsb' 0 5 = A.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, adrTemplate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have hoff : ((adrWordOff (adrTemplate A) D).extractLsb' 5 19 ++
      (adrWordOff (adrTemplate A) D).extractLsb' 29 2).signExtend 64 = D := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, adrTemplate, BitVec.getLsbD_signExtend, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_setWidth, BitVec.msb_append, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | rfl | exact hhi _ (by omega) (by omega) |
        exact (hhi _ (by omega) (by omega)).symm
  rw [decode_adr_class _ hm, b31, rd, if_neg (by decide), hoff]

theorem decode_addLo12 {W : BitVec 32} (hW : W &&& 0xffc00000#32 = 0x91000000#32) (Tg : BitVec 64) :
    decode (lo12Word 0 W Tg) =
      some (.addSubImm .W64 .ADD (Reg.fromSPBits (W.extractLsb' 0 5))
        (Reg.fromSPBits (W.extractLsb' 5 5)) (Tg.extractLsb' 0 12) false) := by
  have hb := fun i => (show (W.getLsbD i && (0xffc00000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hW])
  have hm : lo12Word 0 W Tg &&& 0x1f800000#32 = 0x11000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have b : ∀ i, 22 ≤ i → i < 32 → (lo12Word 0 W Tg).getLsbD i =
      (0x91000000#32 : BitVec 32).getLsbD i := by
    intro i h1 h2
    have := hb i
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have imm : (lo12Word 0 W Tg).extractLsb' 10 12 = Tg.extractLsb' 0 12 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    interval_cases i <;> simp
  have r0 : (lo12Word 0 W Tg).extractLsb' 0 5 = W.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have r5 : (lo12Word 0 W Tg).extractLsb' 5 5 = W.extractLsb' 5 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  rw [decode_addimm_class _ hm, b 31 (by omega) (by omega), b 30 (by omega) (by omega),
    b 29 (by omega) (by omega), b 22 (by omega) (by omega), imm, r0, r5]
  rfl

theorem ldrToAdd_class (A : BitVec 32) :
    ldrToAddWord A &&& 0xffc00000#32 = 0x91000000#32 ∧
      (ldrToAddWord A).extractLsb' 0 5 = A.extractLsb' 0 5 ∧
      (ldrToAddWord A).extractLsb' 5 5 = A.extractLsb' 5 5 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ldrToAddWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or]
    interval_cases i <;> simp

theorem decode_ldrLo12 {A : BitVec 32} (hA : A &&& 0xffc00000#32 = 0xf9400000#32) (Tg : BitVec 64)
    (hal : Lo12Aligned 3 Tg) :
    decode (lo12Word 3 A Tg) =
      some (.ldr .W64 .X64 false (Reg.fromZRBits (A.extractLsb' 0 5))
        (.Offset (Reg.fromSPBits (A.extractLsb' 5 5)) (Tg &&& 0xfff#64))) := by
  have hb := fun i => (show (A.getLsbD i && (0xffc00000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hA])
  have hm : lo12Word 3 A Tg &&& 0xffc00000#32 = 0xf9400000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have r0 : (lo12Word 3 A Tg).extractLsb' 0 5 = A.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have r5 : (lo12Word 3 A Tg).extractLsb' 5 5 = A.extractLsb' 5 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have himm : ((lo12Word 3 A Tg).extractLsb' 10 12).zeroExtend 64 <<< 3 = Tg &&& 0xfff#64 := by
    have hz : ∀ i, i < 3 → Tg.getLsbD i = false := by
      intro i hi
      have := congrArg (fun x => x.getLsbD i) hal
      simp only [lo12AlignMask, BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
      interval_cases i <;> simp_all
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      exact hz _ (by omega)
  rw [decode_ldr64 _ hm, r0, r5, himm]

theorem decode_nopWord : decode nopWord = some .nop := by decide

theorem decode_branchWord (W : BitVec 32) (hW : W &&& 0x7c000000#32 = 0x14000000#32)
    {Pl Tg : BitVec 64} (hr : BranchInRange Pl Tg) :
    decode (branchWord W Pl Tg) =
      some (if W.getLsbD 31 then .bl (Tg - Pl) else .b (Tg - Pl)) := by
  have hhi := hi_bits27 _ hr.2.1 hr.2.2
  have hal := hr.1
  unfold branchWord
  have hlo : ∀ i, i < 2 → (Tg - Pl).getLsbD i = false := by
    intro i hi
    simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    generalize (Tg - Pl).toNat = n at hal ⊢
    interval_cases i <;> simp <;> omega
  generalize Tg - Pl = D at hhi hlo
  have hb := fun i => (show (W.getLsbD i && (0x7c000000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hW])
  generalize hX : (W &&& 0xfc000000#32) ||| (((D >>> 2).setWidth 32) &&& 0x03ffffff#32) = X
  have hm : X &&& 0x7c000000#32 = 0x14000000#32 := by
    subst hX
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp_all
  have b31 : X.getLsbD 31 = W.getLsbD 31 := by subst hX; simp
  have off : ((X.extractLsb' 0 26).signExtend 64) <<< 2 = D := by
    subst hX
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.msb_eq_getLsbD_last]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | exact (hlo _ (by omega)).symm | exact hlo _ (by omega) | rfl |
        exact hhi _ (by omega) (by omega) | exact (hhi _ (by omega) (by omega)).symm
  rw [decode_branch _ hm, b31, off]

/-! ## Relocation entries of the block -/

theorem reloc_mem {off : Nat} {r : RelocEntry} (h : T.relocAt? off = some r) : r ∈ T.relocs :=
  List.mem_of_find?_eq_some h

theorem reloc_off {off : Nat} {r : RelocEntry} (h : T.relocAt? off = some r) : r.off = off := by
  have := List.find?_some h
  simpa using this

theorem reloc_range {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) :
    off % 4 = 0 ∧ off + 4 ≤ 66656 ∧
      T.relocInRange pl r.kind off (pl.base + BitVec.ofNat 64 off) (T.relocTarget pl off r) := by
  have := (textPlaceable hP).relocs_ok r (reloc_mem h)
  rw [reloc_off h, show T.code = opensslDebianAesGcmPlacedCode from text_code, code_length] at this
  exact this

theorem relocTarget_nonbranch (pl : Placement) (off : Nat) (r : RelocEntry)
    (h1 : r.kind ≠ .call26) (h2 : r.kind ≠ .jump26) : T.relocTarget pl off r = T.target pl r := by
  have : T.b2bNext? r = none := by
    unfold CodeBlock.b2bNext?
    rw [if_neg (by simp [h1, h2])]
  unfold CodeBlock.relocTarget
  rw [this]; split <;> simp_all

/-! ## Branches -/

theorem fetch_branch {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .call26 ∨ r.kind = .jump26)
    (hb : T.b2bNext? r = none) {w : BitVec 32} (hw : T.wordAt off = w)
    (hW : w &&& 0x7c000000#32 = 0x14000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (if w.getLsbD 31 then .bl (T.target pl r - (pl.base + BitVec.ofNat 64 off))
        else .b (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  obtain ⟨hal, hlen, hr⟩ := reloc_range hP h
  have ht : T.relocTarget pl off r = T.target pl r := by
    unfold CodeBlock.relocTarget; rw [hb]; split <;> simp_all
  have hnu : T.undefWeakBranch pl r = false := by
    unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
  have hrel : ∀ o, T.relocAt? o = some r → T.relaxedAt pl o = false := by
    intro o ho
    unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
    rw [ho]
    split
    · rename_i r1 r2 e1 e2
      cases e1
      rcases hk with hk | hk <;> simp [hk]
    · rfl
  have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
      rw [show off - 4 + 4 = off by omega, h]
      split
      · rename_i r1 r2 e1 e2
        cases e2
        rcases hk with hk | hk <;> simp [hk]
      · simp
    · simp [h4]
  have hgot : r.kind.isGotOrTlsIe = false := by rcases hk with hk | hk <;> rw [hk] <;> rfl
  have hpw : T.patchedWord pl off =
      branchWord w (pl.base + BitVec.ofNat 64 off) (T.target pl r) := by
    unfold CodeBlock.patchedWord
    rw [h]
    simp only [hrel off h, hprev, hgot, hnu, ht, hw, Bool.false_and, Bool.false_eq_true, if_false]
    rcases hk with hk | hk <;> rw [hk] <;> rfl
  have hrg : BranchInRange (pl.base + BitVec.ofNat 64 off) (T.target pl r) := by
    rw [ht] at hr
    rcases hk with hk | hk <;> rw [hk] at hr <;> exact hr
  rw [fetch_word hP hCL hal hlen, hpw, decode_branchWord w hW hrg]

/-- `bl sym` (`call26`): `off` the relocated word, `r` its relocation. -/
theorem fetch_bl {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .call26)
    (hb : T.b2bNext? r = none) (hw : T.wordAt off = 0x94000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.bl (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  rw [fetch_branch hP hCL h (Or.inl hk) hb hw (by decide)]; rfl

/-- The target of a relocation against an external symbol with addend `0`. -/
theorem target_extern {pl : Placement} {r : RelocEntry} {sym : String} (hs : r.sym = sym)
    (ha : r.addend = 0) (hx : lookup sym T.symbols = none) : T.target pl r = pl.ρ sym := by
  unfold CodeBlock.target addSignedAddr CodeBlock.resolve
  rw [hs, ha, hx]; rfl

/-- The target of a relocation against a function of the block with addend `0`. -/
theorem target_symbol {pl : Placement} {r : RelocEntry} {sym : String} {o : Nat} (hs : r.sym = sym)
    (ha : r.addend = 0) (hx : lookup sym T.symbols = some o) :
    T.target pl r = pl.base + BitVec.ofNat 64 o := by
  unfold CodeBlock.target addSignedAddr CodeBlock.resolve
  rw [hs, ha, hx]; rfl

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

theorem fetch_adrp {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .adrpHi21)
    (hnr : T.relaxableAt off = false) {w : BitVec 32} (hw : T.wordAt off = w)
    (hW : w &&& 0x9f000000#32 = 0x90000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.adr true (Reg.fromZRBits (w.extractLsb' 0 5))
        (pageOf (T.target pl r) - pageOf (pl.base + BitVec.ofNat 64 off))) := by
  obtain ⟨hal, hlen, hr⟩ := reloc_range hP h
  have ht := relocTarget_nonbranch pl off r (by rw [hk]; decide) (by rw [hk]; decide)
  have hnu : T.undefWeakBranch pl r = false := by
    unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
  have h1 : T.relaxedAt pl off = false := by unfold CodeBlock.relaxedAt; rw [hnr]; rfl
  have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
      rw [show off - 4 + 4 = off by omega, h]
      split
      · rename_i r1 r2 e1 e2
        cases e2
        simp [hk]
      · simp
    · simp [h4]
  have hgot : r.kind.isGotOrTlsIe = false := by rw [hk]; rfl
  have hpw : T.patchedWord pl off = adrpWord w (pl.base + BitVec.ofNat 64 off) (T.target pl r) := by
    unfold CodeBlock.patchedWord
    rw [h]
    simp only [h1, hprev, hgot, hnu, ht, hw, Bool.false_and, Bool.false_eq_true, if_false]
    rw [hk]; rfl
  rw [ht, hk] at hr
  rw [fetch_word hP hCL hal hlen, hpw, decode_adrp hW hr]

theorem fetch_addlo {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .addLo12)
    (hnr : (decide (4 ≤ off) && T.relaxableAt (off - 4)) = false) {w : BitVec 32}
    (hw : T.wordAt off = w) (hW : w &&& 0xffc00000#32 = 0x91000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.addSubImm .W64 .ADD (Reg.fromSPBits (w.extractLsb' 0 5))
        (Reg.fromSPBits (w.extractLsb' 5 5)) ((T.target pl r).extractLsb' 0 12) false) := by
  obtain ⟨hal, hlen, _⟩ := reloc_range hP h
  have ht := relocTarget_nonbranch pl off r (by rw [hk]; decide) (by rw [hk]; decide)
  have hnu : T.undefWeakBranch pl r = false := by
    unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
  have h1 : T.relaxedAt pl off = false := by
    unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
    rw [h]
    split
    · rename_i r1 r2 e1 e2
      cases e1
      simp [hk]
    · rfl
  have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    unfold CodeBlock.relaxedAt
    rw [← Bool.and_assoc, hnr]; rfl
  have hgot : r.kind.isGotOrTlsIe = false := by rw [hk]; rfl
  have hpw : T.patchedWord pl off = lo12Word 0 w (T.target pl r) := by
    unfold CodeBlock.patchedWord
    rw [h]
    simp only [h1, hprev, hgot, hnu, ht, hw, Bool.false_and, Bool.false_eq_true, if_false]
    rw [hk]; rfl
  rw [fetch_word hP hCL hal hlen, hpw, decode_addLo12 hW]

/-! ## The adjacent `ADRP`+`ADD` pair -/

theorem fromZR_ne {n : BitVec 5} (hn : n ≠ 31#5) : Reg.fromZRBits n = .gpr n := by
  simp [Reg.fromZRBits, hn]

theorem fromSP_ne {n : BitVec 5} (hn : n ≠ 31#5) : Reg.fromSPBits n = .gpr n := by
  simp [Reg.fromSPBits, hn]

theorem upd_upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (x y : α) :
    upd (upd r i x) i y = upd r i y := by
  funext j; simp only [upd]; split <;> rfl

theorem pageOf_pc (x : BitVec 64) : x &&& 0xfffffffffffff000#64 = pageOf x := rfl

theorem ex_adr (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (page : Bool)
    (d : BitVec 5) (hd : d ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.adr page (.gpr d) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((if page then pageOf pc else pc) + off)) sp ps m v := by
  cases page <;> simp [execInstWithSvc, hd, pageOf_pc]

theorem and_1f (w : BitVec 32) : w &&& 0x1f#32 = (w.extractLsb' 0 5).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem shr5_and_1f (w : BitVec 32) :
    (w >>> 5) &&& 0x1f#32 = (w.extractLsb' 5 5).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

theorem setWidth5_inj {a b : BitVec 5} (h : a.setWidth 32 = b.setWidth 32) : a = b := by
  have := congrArg (BitVec.setWidth 5) h
  simpa using this

theorem adrp_regs {w1 w2 : BitVec 32} {n : BitVec 5} (e12 : w1 &&& 0x1f#32 = w2 &&& 0x1f#32)
    (e51 : (w2 >>> 5) &&& 0x1f#32 = w1 &&& 0x1f#32) (ne31 : ¬ w1 &&& 0x1f#32 = 0x1f#32)
    (hrd : w1.extractLsb' 0 5 = n) :
    n ≠ 31#5 ∧ w2.extractLsb' 0 5 = n ∧ w2.extractLsb' 5 5 = n := by
  rw [and_1f, and_1f] at e12
  rw [shr5_and_1f, and_1f] at e51
  rw [and_1f, hrd] at ne31
  refine ⟨fun e => ne31 (by rw [e]; rfl), ?_, ?_⟩
  · rw [← hrd]; exact (setWidth5_inj e12).symm
  · rw [← hrd]; exact setWidth5_inj e51

/-- `adrp xN, sym; add xN, xN, :lo12:sym` (adjacent, relaxed by the linker or not) puts
`sym + addend` into `xN`. -/
theorem adrp_add {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) {off : Nat} {r1 r2 : RelocEntry}
    (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.relaxableAt off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8))
      (upd r n (T.target pl r1)) sp ps m v) Q) :
    Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  have hg' := hg
  unfold CodeBlock.relaxableAt at hg'
  rw [h1, h2] at hg'
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hw1, hw2] at hg'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, es⟩, ea⟩, hA⟩, hB⟩, e12⟩, e51⟩, ne31⟩ := hg'
  obtain ⟨hn, rd2, rn2⟩ := adrp_regs e12 e51 ne31 hrd
  have cA : w1 &&& 0x9f000000#32 = 0x90000000#32 := by simpa [isAdrpWord] using hA
  have cB : w2 &&& 0xffc00000#32 = 0x91000000#32 := by simpa [isAddImm64Word] using hB
  obtain ⟨hal1, hlen1, hr1⟩ := reloc_range hP h1
  obtain ⟨hal2, hlen2, _⟩ := reloc_range hP h2
  have ht1 := relocTarget_nonbranch pl off r1 (by rw [k1]; decide) (by rw [k1]; decide)
  have ht2 := relocTarget_nonbranch pl (off + 4) r2 (by rw [k2]; decide) (by rw [k2]; decide)
  have tt : T.target pl r2 = T.target pl r1 := by unfold CodeBlock.target; rw [es, ea]
  have hnu : ∀ r', T.undefWeakBranch pl r' = false := by
    intro r'; unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
  have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
      rw [show off - 4 + 4 = off by omega, h1]
      split
      · rename_i q1 q2 e1 e2
        cases e2
        simp [k1]
      · simp
    · simp [h4]
  have hnr2 : T.relaxedAt pl (off + 4) = false := by
    unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
    rw [h2]
    split
    · rename_i q1 q2 e1 e2
      cases e1
      simp [k2]
    · rfl
  have hrx : T.relaxedAt pl off = pl.relax off := by
    unfold CodeBlock.relaxedAt; rw [hg]; rfl
  have g1 : r1.kind.isGotOrTlsIe = false := by rw [k1]; rfl
  have g2 : r2.kind.isGotOrTlsIe = false := by rw [k2]; rfl
  have pw1 : T.patchedWord pl off = if pl.relax off then nopWord
      else adrpWord w1 (pl.base + BitVec.ofNat 64 off) (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h1]
    simp only [hrx, hprev, g1, hnu, ht1, hw1, Bool.false_and, Bool.false_eq_true, if_false]
    rw [k1]; rfl
  have pw2 : T.patchedWord pl (off + 4) = if pl.relax off then
        adrWord (adrTemplate w2) (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1)
      else lo12Word 0 w2 (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h2]
    have e4 : off + 4 - 4 = off := by omega
    have d4 : decide (4 ≤ off + 4) = true := by simp
    simp only [hnr2, e4, d4, hrx, g2, hnu, ht2, tt, hw2, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, if_false]
    rw [k2]; rfl
  have f1 := fetch_word hP hCL hal1 hlen1
  have f2 := fetch_word hP hCL hal2 hlen2
  rw [pw1] at f1
  rw [pw2] at f2
  cases hx : pl.relax off
  · simp only [hx, Bool.false_eq_true, if_false] at f1 f2
    rw [ht1, k1] at hr1
    rw [decode_adrp cA hr1, hrd, fromZR_ne hn] at f1
    rw [decode_addLo12 cB, rd2, rn2, fromSP_ne hn] at f2
    refine Reach.mk hrun f1 ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_pos rfl, pc4]
    refine Reach.mk hrun f2 ?_
    rw [ex_add_imm _ _ hn hn, upd_upd, upd_same, pc4]
    have e : pageOf (pl.base + BitVec.ofNat 64 off) +
        (pageOf (T.target pl r1) - pageOf (pl.base + BitVec.ofNat 64 off)) +
        ((T.target pl r1).extractLsb' 0 12).zeroExtend 64 = T.target pl r1 := by
      rw [BitVec.add_comm (pageOf _), BitVec.sub_add_cancel]
      exact page_add_lo _
    rw [e]
    exact h
  · simp only [hx, if_true] at f1 f2
    have hr2 : AdrInRange (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1) := by
      have := (textPlaceable hP).relaxed_ok off r2 (by rw [← hrx] at hx; exact hx) h2
      rwa [tt] at this
    rw [decode_nopWord] at f1
    rw [decode_adrRelaxed _ hr2, rd2, fromZR_ne hn] at f2
    refine Reach.mk hrun f1 ?_
    rw [ex_nop, pc4]
    refine Reach.mk hrun f2 ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_neg (by decide), pc4,
      BitVec.add_comm (pl.base + _), BitVec.sub_add_cancel]
    exact h

/-! ## GOT accesses -/

/-- The two relocated instructions of a GOT access, in the linker's three shapes. -/
theorem got_site {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r1 r2 : RelocEntry} (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.gotPairAt off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n) :
    n ≠ 31#5 ∧
    (pl.relax off = true →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some .nop ∧
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) =
        some (.adr false (.gpr n) (T.target pl r1 - (pl.base + BitVec.ofNat 64 (off + 4))))) ∧
    (pl.relax off = false →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
        some (.adr true (.gpr n)
          (pageOf (T.target pl r1) - pageOf (pl.base + BitVec.ofNat 64 off)))) ∧
    (pl.relax off = false → pl.relax (off + 4) = true →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) =
        some (.addSubImm .W64 .ADD (.gpr n) (.gpr n) ((T.target pl r1).extractLsb' 0 12) false)) ∧
    (pl.relax off = false → pl.relax (off + 4) = false →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) =
        some (.ldr .W64 .X64 false (.gpr n)
          (.Offset (.gpr n) (T.target pl r1 &&& 0xfff#64)))) := by
  have hg' := hg
  unfold CodeBlock.gotPairAt at hg'
  rw [h1, h2] at hg'
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hw1, hw2] at hg'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, es⟩, a1⟩, a2⟩, hA⟩, hB⟩, e12⟩, e51⟩, ne31⟩ := hg'
  obtain ⟨hn, rd2, rn2⟩ := adrp_regs e12 e51 ne31 hrd
  have cA : w1 &&& 0x9f000000#32 = 0x90000000#32 := by simpa [isAdrpWord] using hA
  have cB : w2 &&& 0xffc00000#32 = 0xf9400000#32 := by simpa [isLdr64UnsignedWord] using hB
  obtain ⟨hal1, hlen1, hr1⟩ := reloc_range hP h1
  obtain ⟨hal2, hlen2, hr2⟩ := reloc_range hP h2
  have ht1 := relocTarget_nonbranch pl off r1 (by rw [k1]; decide) (by rw [k1]; decide)
  have ht2 := relocTarget_nonbranch pl (off + 4) r2 (by rw [k2]; decide) (by rw [k2]; decide)
  have tt : T.target pl r2 = T.target pl r1 := by unfold CodeBlock.target; rw [es, a1, a2]
  have hnu : ∀ r', T.undefWeakBranch pl r' = false := by
    intro r'; unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
  have nr1 : T.relaxableAt off = false := by
    unfold CodeBlock.relaxableAt; rw [h1, h2]; simp [k1]
  have x1 : T.relaxedAt pl off = false := by unfold CodeBlock.relaxedAt; rw [nr1]; rfl
  have x2 : T.relaxedAt pl (off + 4) = false := by
    unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
    rw [h2]
    split
    · rename_i q1 q2 e1 e2
      cases e1
      simp [k2]
    · rfl
  have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
      rw [show off - 4 + 4 = off by omega, h1]
      split
      · rename_i q1 q2 e1 e2
        cases e2
        simp [k1]
      · simp
    · simp [h4]
  have gprev : (decide (4 ≤ off) && (T.gotPairAt (off - 4) && pl.relax (off - 4))) = false := by
    by_cases h4 : 4 ≤ off
    · have : T.gotPairAt (off - 4) = false := by
        unfold CodeBlock.gotPairAt
        rw [show off - 4 + 4 = off by omega, h1]
        split
        · rename_i q1 q2 e1 e2
          cases e2
          simp [k1]
        · rfl
      simp [this]
    · simp [h4]
  have gprev' : (decide (4 ≤ off) && T.gotPairAt (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · have : T.gotPairAt (off - 4) = false := by
        unfold CodeBlock.gotPairAt
        rw [show off - 4 + 4 = off by omega, h1]
        split
        · rename_i q1 q2 e1 e2
          cases e2
          simp [k1]
        · rfl
      simp [this]
    · simp [h4]
  have g1 : r1.kind.isGotOrTlsIe = true := by rw [k1]; rfl
  have g2 : r2.kind.isGotOrTlsIe = true := by rw [k2]; rfl
  have pw1 : T.patchedWord pl off = if pl.relax off then nopWord
      else adrpWord w1 (pl.base + BitVec.ofNat 64 off) (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h1]
    simp only [x1, hprev, g1, hnu, ht1, hw1, hg, Bool.and_assoc, gprev, gprev', Bool.true_and,
      Bool.false_eq_true, if_false, Bool.true_or, Bool.or_false]
    cases pl.relax off
    · simp only [Bool.false_eq_true, if_false]; rw [k1]; rfl
    · simp only [if_true]; rw [k1]; rfl
  have pw2 : T.patchedWord pl (off + 4) =
      if pl.relax off then
        adrWord (adrTemplate w2) (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1)
      else if pl.relax (off + 4) then lo12Word 0 (ldrToAddWord w2) (T.target pl r1)
      else lo12Word 3 w2 (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h2]
    have e4 : off + 4 - 4 = off := by omega
    have d4 : decide (4 ≤ off + 4) = true := by simp
    simp only [x2, e4, d4, x1, g2, hnu, ht2, tt, hw2, hg, Bool.false_and, Bool.true_and,
      Bool.and_false, Bool.false_eq_true, if_false, Bool.or_true]
    cases pl.relax off
    · cases pl.relax (off + 4)
      · simp only [Bool.false_eq_true, if_false]; rw [k2]; rfl
      · simp only [Bool.false_eq_true, if_false, if_true]; rw [k2]; rfl
    · simp only [if_true]
  have f1 := fetch_word hP hCL hal1 hlen1
  have f2 := fetch_word hP hCL hal2 hlen2
  rw [pw1] at f1
  rw [pw2] at f2
  refine ⟨hn, fun c1 => ?_, fun c1 => ?_, fun c1 c2 => ?_, fun c1 c2 => ?_⟩
  · simp only [c1, if_true] at f1 f2
    rw [decode_nopWord] at f1
    have hrg : AdrInRange (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1) := by
      rw [ht2, k2, tt] at hr2
      simp only [CodeBlock.relocInRange, show off + 4 - 4 = off by omega, show decide (4 ≤ off + 4) = true by simp, hg, c1, Bool.and_self, if_true] at hr2
      exact hr2
    rw [decode_adrRelaxed _ hrg, rd2, fromZR_ne hn] at f2
    exact ⟨f1, f2⟩
  · simp only [c1, Bool.false_eq_true, if_false] at f1
    have hrg : AdrpInRange (pl.base + BitVec.ofNat 64 off) (T.target pl r1) := by
      rw [ht1, k1] at hr1
      simp only [CodeBlock.relocInRange, c1, Bool.and_false, Bool.false_eq_true, if_false] at hr1
      exact hr1
    rw [f1, decode_adrp cA hrg, hrd, fromZR_ne hn]
  · simp only [c1, c2, Bool.false_eq_true, if_false, if_true] at f2
    obtain ⟨q1, q2, q3⟩ := ldrToAdd_class w2
    rw [f2, decode_addLo12 q1, q2, q3, rd2, rn2, fromSP_ne hn]
  · simp only [c1, c2, Bool.false_eq_true, if_false] at f2
    have hrg : Lo12Aligned 3 (T.target pl r1) := by
      rw [ht2, k2, tt] at hr2
      simp only [CodeBlock.relocInRange, show off + 4 - 4 = off by omega, show decide (4 ≤ off + 4) = true by simp, hg, c1, c2, Bool.and_false,
        Bool.false_eq_true, if_false] at hr2
      exact hr2
    rw [f2, decode_ldrLo12 cB _ hrg, rd2, rn2, fromZR_ne hn, fromSP_ne hn]

/-- A GOT access that the linker relaxed (`gotDirect`, for a function of the block always, by
`GotLocalRelaxed`) puts the symbol's address into `xN`. -/
theorem got_direct {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) {off : Nat}
    {r1 r2 : RelocEntry} (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.gotPairAt off = true) (hd : gotDirect pl off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8))
      (upd r n (T.target pl r1)) sp ps m v) Q) :
    Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  obtain ⟨hn, s1, s2, s3, _⟩ := got_site hP hCL h1 h2 hg hw1 hw2 hrd
  cases c1 : pl.relax off
  · have c2 : pl.relax (off + 4) = true := by
      simpa [gotDirect, c1] using hd
    refine Reach.mk hrun (s2 c1) ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_pos rfl, pc4]
    refine Reach.mk hrun (s3 c1 c2) ?_
    rw [ex_add_imm _ _ hn hn, upd_upd, upd_same, pc4]
    have e : pageOf (pl.base + BitVec.ofNat 64 off) +
        (pageOf (T.target pl r1) - pageOf (pl.base + BitVec.ofNat 64 off)) +
        ((T.target pl r1).extractLsb' 0 12).zeroExtend 64 = T.target pl r1 := by
      rw [BitVec.add_comm (pageOf _), BitVec.sub_add_cancel]
      exact page_add_lo _
    rw [e]
    exact h
  · obtain ⟨f1, f2⟩ := s1 c1
    refine Reach.mk hrun f1 ?_
    rw [ex_nop, pc4]
    refine Reach.mk hrun f2 ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_neg (by decide), pc4,
      BitVec.add_comm (pl.base + _), BitVec.sub_add_cancel]
    exact h

/-- An unrelaxed GOT access puts the 8 bytes of the GOT slot (at `pl.ρ sym`) into `xN`. -/
theorem got_load {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) {off : Nat}
    {r1 r2 : RelocEntry} (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.gotPairAt off = true) (hd : gotDirect pl off = false) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m) (hc : m.canRead (T.target pl r1) 8 = true)
    (h : Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8))
      (upd r n (m.read64 (T.target pl r1))) sp ps m v) Q) :
    Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  obtain ⟨hn, _, s2, _, s4⟩ := got_site hP hCL h1 h2 hg hw1 hw2 hrd
  simp only [gotDirect, Bool.or_eq_false_iff] at hd
  obtain ⟨c1, c2⟩ := hd
  have e : pageOf (pl.base + BitVec.ofNat 64 off) +
      (pageOf (T.target pl r1) - pageOf (pl.base + BitVec.ofNat 64 off)) = pageOf (T.target pl r1) := by
    rw [BitVec.add_comm (pageOf _), BitVec.sub_add_cancel]
  have e2 : pageOf (T.target pl r1) + (T.target pl r1 &&& 0xfff#64) = T.target pl r1 :=
    pageOf_add_lo _
  refine Reach.mk hrun (s2 c1) ?_
  rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_pos rfl, pc4, e]
  refine Reach.mk hrun (s4 c1 c2) ?_
  rw [ex_ldr64_gpr _ _ hn hn _ (by rw [upd_same, e2]; exact hc), upd_upd, upd_same, e2, pc4]
  exact h

end AesGcmFw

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

namespace AesGcmFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

theorem memRegion_split (a : BitVec 64) (n k : Nat) (hnk : n + k < 2 ^ 64) :
    memRegion a (n + k) ⊢ memRegion a n ∗ memRegion (a + BitVec.ofNat 64 n) k := by
  intro h hh
  obtain ⟨bs, hb⟩ := memRegion_entails_bytes a (n + k) hnk h hh
  obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hb
  rw [pointsToBytes_split a bs n (by omega)] at hb
  have e1 : (bs.take n).length = n := by simp [hl]
  have e2 : (bs.drop n).length = k := by simp [hl]
  have m1 := bytes_entails_memRegion a (bs.take n)
  have m2 := bytes_entails_memRegion (a + BitVec.ofNat 64 n) (bs.drop n)
  rw [e1] at m1
  rw [e2] at m2
  exact sepConj_mono m1 m2 h hb

theorem memRegion_merge (a b : BitVec 64) (n k : Nat) (hb : b = a + BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) :
    memRegion a n ∗ memRegion b k ⊢ memRegion a (n + k) := by
  subst hb
  intro h hh
  have h2 := sepConj_mono (memRegion_entails_bytes a n hn)
    (memRegion_entails_bytes (a + BitVec.ofNat 64 n) k hk) h hh
  rw [sepExists_sepConj] at h2
  obtain ⟨bs1, h2⟩ := h2
  dsimp only at h2
  rw [sepConj_comm, sepExists_sepConj] at h2
  obtain ⟨bs2, h2⟩ := h2
  dsimp only at h2
  have h3 : (⌜bs1.length = n⌝ ∗ ⌜bs2.length = k⌝ ∗ (a ↦ₛ bs1) ∗
      ((a + BitVec.ofNat 64 n) ↦ₛ bs2)).holds h := by
    have := Entails.of_eq (P := (⌜bs2.length = k⌝ ∗ ((a + BitVec.ofNat 64 n) ↦ₛ bs2)) ∗
      (⌜bs1.length = n⌝ ∗ (a ↦ₛ bs1)))
      (Q := ⌜bs1.length = n⌝ ∗ ⌜bs2.length = k⌝ ∗ (a ↦ₛ bs1) ∗
      ((a + BitVec.ofNat 64 n) ↦ₛ bs2))
    exact this h h2
  obtain ⟨hl1, h3⟩ := pure_sepConj_holds.mp h3
  obtain ⟨hl2, h3⟩ := pure_sepConj_holds.mp h3
  have := bytes_entails_memRegion a (bs1 ++ bs2)
  rw [pointsToBytes_append, hl1, List.length_append, hl1, hl2] at this
  exact this h h3

/-! ## Reading -/

/-- The bytes at `a` are `bs`, readable and not lazily freed. -/
def Readable (m : Memory) (a : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ (j : Nat) (hj : j < bs.length), m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧
    (m.perm (a + BitVec.ofNat 64 j)).r = true ∧ m.isLazyFree (a + BitVec.ofNat 64 j) = false

theorem readable_of_ro {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) : Readable m a bs :=
  fun j hj => sat_bytesRO_read hs j hj

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem canRead_slice {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true := by
  refine canRead_of fun i hi => ?_
  rw [add_add_ofNat]
  exact (h (off + i) (by omega)).2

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

theorem read32_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 4 ≤ bs.length) (j : Nat) (hj : j < 4) :
    (m.read32 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  have e : (m.read32 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 =
      m.read8 (a + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    simp only [Memory.read32]
    rw [show ∀ b : BitVec 64, b + 0#64 = b + BitVec.ofNat 64 0 by intro b; rfl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp
  rw [e, add_add_ofNat]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

theorem unpack64_eq_leBytes (v : BitVec 64) : unpack64 v = leBytes 8 v := by
  simp [unpack64, leBytes, List.range_succ]

theorem leBytes_length {w : Nat} (n : Nat) (v : BitVec w) : (leBytes n v).length = n := by
  simp [leBytes]

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

end AesGcmFw

end
end

section
section
/-! # Entering a contract, calls, and returning

* `internalOk_of` / `publicOk_of`: reduce a judgment to a run from an entry state, with `EnvOk`
  unpacked and the library's data objects (`dataInit`) held beside the frame.
* `done_of_mkS`: the final state of a run satisfies the judgment.
* `call_entry` / `call_internal`: a call (`bl`, `blr`, or a tail `b`) to a function through its
  contract is one step of the caller.
* `hook_entry`, `call_memcpy`/`call_memset`/`call_memcmp` specs: the same for a hooked external
  function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebian VerifiedLibraries.Musl

theorem ex_blr (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (n : BitVec 5)
    (hn : n ≠ 31#5) :
    execInstWithSvc svc (.blr (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r n) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc, hn]

theorem ex_br (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (n : BitVec 5)
    (hn : n ≠ 31#5) :
    execInstWithSvc svc (.br (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r n) r sp ps m v := by
  simp [execInstWithSvc, hn]

/-! ## Judgments -/

/-- The goal of a run: the final state of the subroutine entered at `s0`. -/
def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ opensslDebianAesGcmLib.dataInit pl ∗ R)

theorem internalOk_of {α : Type} {name : String} {spec : Placement → Spec α} (off : Nat)
    (hsym : lookup name opensslDebianAesGcmText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmText.symbols.map Prod.fst)
    (h : ∀ (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ (spec pl).pre x s0 ∗ opensslDebianAesGcmLib.dataInit pl ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach (P pl ex) s0 (Done pl (spec pl) x R s0)) :
    internalOk name spec := by
  refine ⟨hmem, fun pl ex hE => ?_⟩
  unfold subroutine_ok
  intro x R s0 hpc hrun hpre hal
  unfold reaches_outcome
  intro hCL
  have hpre' : s0.mem ⊨ (spec pl).pre x s0 ∗ opensslDebianAesGcmLib.dataInit pl ∗ R :=
    Satisfies.of_eq hpre (by simp only [withData, sepConj_assoc])
  obtain ⟨sf, hst, hr, hcc, hpost⟩ := h pl ex hE x R s0 (by rw [hpc, fnAddr_of hsym]) hrun hpre'
    (by simpa [State.spAligned] using hal) hCL
  exact ⟨sf, hst, Or.inl ⟨hr, hcc, Satisfies.of_eq hpost (by simp only [withData, sepConj_assoc])⟩⟩

theorem publicOk_of {α : Type} {name : String} {spec : Placement → Spec α} (off : Nat)
    (hexp : name ∈ opensslDebianAesGcmLib.exports)
    (hsym : lookup name opensslDebianAesGcmText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmText.symbols.map Prod.fst)
    (h : ∀ (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ (spec pl).pre x s0 ∗ opensslDebianAesGcmLib.dataInit pl ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach (P pl ex) s0 (Done pl (spec pl) x R s0)) :
    publicOk name spec :=
  ⟨hexp, internalOk_of off hsym hmem h⟩

/-- A return from an abstract state: `pc` the entry `x30`, `sp` and the callee-saved registers
those of entry, and the postcondition in memory. -/
theorem done_of_mkS {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 s1 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hrun : s1.status = .Running)
    (hpc : pc = s0.regs.regs 30#5) (hsp : sp = s0.sp)
    (hr : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : m ⊨ spec.post x s0 (mkS s1 pc r sp ps m v) ∗ opensslDebianAesGcmLib.dataInit pl ∗ R) :
    Done pl spec x R s0 (mkS s1 pc r sp ps m v) := by
  refine ⟨⟨?_, hsp, hrun⟩, ⟨hsp, ?_⟩, hpost⟩
  · rw [mkS_pc, hpc]; rfl
  · have g : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 →
        (mkS s1 pc r sp ps m v).readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
      intro k h1 h2
      have hk : k ≠ 31#5 := by intro e; subst e; simp at h2
      rw [mkS_readGpr, if_neg hk, readGpr_eq s0 k hk, hr k h1 h2]
    have w : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        ((mkS s1 pc r sp ps m v).vregs.read k).truncate 64 = (s0.vregs.read k).truncate 64 :=
      fun k h1 h2 => hv k h1 h2
    refine ⟨g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g 29#5 (by decide) (by decide), ?_⟩
    simp only [calleeSavedVRegs, VRegFile.calleeSaved]
    rw [w 8#5 (by decide) (by decide), w 9#5 (by decide) (by decide),
      w 10#5 (by decide) (by decide), w 11#5 (by decide) (by decide),
      w 12#5 (by decide) (by decide), w 13#5 (by decide) (by decide),
      w 14#5 (by decide) (by decide), w 15#5 (by decide) (by decide)]

/-! ## Calls -/

/-- The callee-saved registers `x19`–`x29` of `sf` are those of `r`. -/
def KeptRegs (sf : State) (r : BitVec 5 → BitVec 64) : Prop :=
  ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → sf.regs.regs k = r k

theorem kept_of_cs {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {sf : State}
    (h : CalleeSavedPreserved (mkS s0 pc r sp ps m v) sf) : KeptRegs sf r := by
  intro k hk1 hk2
  obtain ⟨a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, -⟩ := h
  have g : ∀ j : BitVec 5, j ≠ 31#5 → sf.readReg64 (.gpr j) =
      (mkS s0 pc r sp ps m v).readReg64 (.gpr j) → sf.regs.regs j = r j := by
    intro j hj e
    rw [readGpr_eq sf j hj, mkS_readGpr, if_neg hj] at e
    exact e
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  generalize hj : k.toNat = j at hk hk1 hk2
  subst hk
  interval_cases j
  · exact g _ (by decide) a19
  · exact g _ (by decide) a20
  · exact g _ (by decide) a21
  · exact g _ (by decide) a22
  · exact g _ (by decide) a23
  · exact g _ (by decide) a24
  · exact g _ (by decide) a25
  · exact g _ (by decide) a26
  · exact g _ (by decide) a27
  · exact g _ (by decide) a28
  · exact g 29#5 (by decide) a29

/-- What a caller knows after a call from the registers `r`, `sp`, `v` with return address
`r 30`: the state `sf` is running at the return address with the callee-saved state restored,
the code still loaded. -/
structure Ret (p : Program) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (v : BitVec 5 → BitVec 128) (sf : State) : Prop where
  running : sf.status = .Running
  pc : sf.pc = r 30#5
  sp : sf.sp = sp
  kept : KeptRegs sf r
  vkept : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
    (sf.vregs.regs k).truncate 64 = (v k).truncate 64
  code : p.CodeLoaded sf.mem

theorem ret_of_outcome {p : Program} {α : Type} {spec : Spec α} {x : α} {F : SepProp}
    {sb : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {sf : State}
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    (hout : SubroutineOutcome spec x F (mkS sb pc r sp ps m v) sf)
    (hCL : p.CodeLoaded sf.mem) :
    Ret p r sp v sf ∧ (sf.mem ⊨ spec.post x (mkS sb pc r sp ps m v) sf ∗ F) := by
  rcases hout with ⟨⟨hpcf, hspf, hrunf⟩, ⟨_, hcs⟩, hpost⟩ | ⟨_, hpanc⟩ | ⟨code, _, hex⟩ | ⟨_, hoomc⟩
  rotate_left
  · rw [hpan] at hpanc; exact (sat_false hpanc).elim
  · rw [hexit] at hex; exact (sat_false hex).elim
  · rw [hoom] at hoomc; exact (sat_false hoomc).elim
  refine ⟨⟨hrunf, ?_, hspf, kept_of_cs hcs, ?_, hCL⟩, hpost⟩
  · rw [hpcf]
    show (mkS sb pc r sp ps m v).readReg64 (.gpr 30#5) = r 30#5
    rw [mkS_readGpr, if_neg (by decide)]
  · intro k h1 h2
    have hv := hcs.2.2.2.2.2.2.2.2.2.2.2
    simp only [calleeSavedVRegs, VRegFile.calleeSaved, Prod.mk.injEq] at hv
    obtain ⟨a8, a9, a10, a11, a12, a13, a14, a15⟩ := hv
    have hk : k = BitVec.ofNat 5 k.toNat := by simp
    generalize hj : k.toNat = j at hk h1 h2
    subst hk
    interval_cases j
    · exact a8
    · exact a9
    · exact a10
    · exact a11
    · exact a12
    · exact a13
    · exact a14
    · exact a15

/-- At the entry `tgt` of a function with contract `spec`, with the return address in `r 30` and
caller frame `F`: the callee runs and returns. -/
theorem call_entry {α : Type} {p : Program} (spec : Spec α) {tgt : BitVec 64} (x : α)
    (hOk : subroutine_ok p tgt spec)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (hCL : p.CodeLoaded m)
    (hpre : m ⊨ spec.pre x (mkS sb tgt r sp ps m v) ∗ F)
    (hcont : ∀ sf : State, Ret p r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach p sf Q) :
    Reach p (mkS sb tgt r sp ps m v) Q := by
  unfold subroutine_ok at hOk
  have h := hOk x F (mkS sb tgt r sp ps m v) rfl hrun hpre
    (by simpa [State.spAligned] using hal)
  unfold reaches_outcome at h
  obtain ⟨sf, hsteps, hout⟩ := h hCL
  refine Reach.steps hsteps ?_
  obtain ⟨h1, h2⟩ := ret_of_outcome hpan hexit hoom hout (codeLoaded_steps hsteps hCL)
  exact hcont sf h1 h2

/-- A call to a function of the library through its `internalOk` judgment, at its entry: the
callee's precondition and the data objects, with caller frame `F`. -/
theorem call_internal {α : Type} {name : String} {spec : Placement → Spec α} (x : α)
    (hI : internalOk name spec) {pl : Placement} {ex : String → Option (State → State)}
    (hE : EnvOk pl ex) {off : Nat} (hsym : lookup name opensslDebianAesGcmText.symbols = some off)
    (hpan : ∀ x s s', (spec pl).onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', (spec pl).onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', (spec pl).onOom x s s' = ⌜False⌝)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = pl.base + BitVec.ofNat 64 off)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P pl ex).CodeLoaded m)
    (hpre : m ⊨ (spec pl).pre x (mkS sb tgt r sp ps m v) ∗
      opensslDebianAesGcmLib.dataInit pl ∗ F)
    (hcont : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ (spec pl).post x (mkS sb tgt r sp ps m v) sf ∗
        opensslDebianAesGcmLib.dataInit pl ∗ F) → Reach (P pl ex) sf Q) :
    Reach (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hOk := hI.2 pl ex hE
  rw [fnAddr_of hsym, ← htgt] at hOk
  refine call_entry (withData pl (spec pl)) x hOk hpan hexit hoom F hrun hal hCL
    (Satisfies.of_eq hpre (by simp only [withData, sepConj_assoc])) fun sf h1 h2 => ?_
  exact hcont sf h1 (Satisfies.of_eq h2 (by simp only [withData, sepConj_assoc]))

/-! ## Hooks -/

/-- At the address of the external function `e`, with the return address in `r 30`: the hook runs
and returns through its contract `spec`. -/
theorem hook_entry {α : Type} {pl : Placement} {ex : String → Option (State → State)}
    (hE : EnvOk pl ex) {e : String} (he : e ∈ opensslDebianAesGcmText.externs)
    (spec : Spec α) (x : α) (hs : HookSat ex e spec)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = pl.ρ e)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P pl ex).CodeLoaded m)
    (hpre : m ⊨ spec.pre x (mkS sb tgt r sp ps m v) ∗ F)
    (hcont : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach (P pl ex) sf Q) :
    Reach (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  obtain ⟨f, hf, hok⟩ := hs
  obtain ⟨hkf, hsym, hout⟩ := hok x F (mkS sb tgt r sp ps m v) hrun hpre
    (by simpa [State.spAligned] using hal)
  have hat : (P pl ex).externAt? (mkS sb tgt r sp ps m v).pc = some f := by
    rw [mkS_pc, htgt, hook_extern (linkOk hE) e he, hf]
  have hst : Steps (P pl ex) (mkS sb tgt r sp ps m v) (f (mkS sb tgt r sp ps m v)) :=
    Steps.step (Step.externHook (by simpa using hrun) hat hkf hsym) (Steps.refl _)
  refine Reach.steps hst ?_
  obtain ⟨h1, h2⟩ := ret_of_outcome hpan hexit hoom hout (codeLoaded_steps hst hCL)
  exact hcont _ h1 h2

theorem memset_hook {ex : String → Option (State → State)} (h : HooksOk ex) :
    HookSat ex "memset" cryptoMemsetSpec := h.2.1
theorem memset_mem : "memset" ∈ opensslDebianAesGcmText.externs := by rw [text_externs]; decide

end AesGcmFw

end
end

section
section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

end exec

end AesGcmFw

end
end

section
section
/-! # The three input/output modes of the contracts (`ioPre`, `ioPost`) -/

set_option autoImplicit false

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebian

end AesGcmFw

end
end

section
section
/-! # The shared stepping library for Debian's AArch64 AES-GCM (everything)

Import this module, or the parts: `MkS` (abstract states), `Exec` (`Reach`, loop rules),
`Program` (environment, hooks, fetch through code slices), `Int` / `Vec` (instruction lemmas),
`Reloc` (relocated instructions), `Mem` (loads and stores in owned bytes), `Call` (judgments,
calls, hooks). Namespace `AesGcmFw` (heap and separation-logic lemmas are in `Arm64`). -/

end
end

section
section
/-! # Helpers for the `gcm128.c` proofs (prover A): stack cells, fields, extra instructions -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcm128.A

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw

/-! ## Stack cells (copied from `AesGcmDebianUpdate/Sep`) -/

theorem eight_bytes (l : List (BitVec 8)) (hl : l.length = 8) : ∃ v : BitVec 64, unpack64 v = l := by
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
    simp only [unpack64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      interval_cases i <;> simp

theorem region_cell (a : BitVec 64) : memRegion a 8 ⊢ ∃∗ v : BitVec 64, a ↦₆₄ v := by
  intro h hh
  obtain ⟨bs, hb⟩ := memRegion_entails_bytes a 8 (by omega) h hh
  obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hb
  obtain ⟨v, hv⟩ := eight_bytes bs hl
  refine ⟨v, ?_⟩
  show (a ↦₆₄ v).holds h
  rw [pointsTo64_eq_bytes, hv]; exact hb

theorem cell_region (a v : BitVec 64) : (a ↦₆₄ v) ⊢ memRegion a 8 := by
  rw [pointsTo64_eq_bytes]
  have := bytes_entails_memRegion a (unpack64 v)
  rwa [unpack64_length] at this

/-- Take the first 8 bytes of a region as a cell. -/
theorem sat_cell {m : Memory} {a b : BitVec 64} {n k : Nat} {F : SepProp}
    (h : m ⊨ memRegion a n ∗ F) (hn : n = 8 + k) (hk : n < 2 ^ 64) (hb : b = a + 8#64) :
    ∃ v : BitVec 64, m ⊨ memRegion b k ∗ (a ↦₆₄ v) ∗ F := by
  subst hn hb
  have h1 := sat_sep_mono h (memRegion_split a 8 k hk)
  have h2 := sat_sep_mono (Satisfies.of_eq h1
    (Q := memRegion a 8 ∗ (memRegion (a + BitVec.ofNat 64 8) k ∗ F)) (by ac_rfl)) (region_cell a)
  rw [sepExists_sepConj, sat_sepExists] at h2
  obtain ⟨v, h2⟩ := h2
  exact ⟨v, Satisfies.of_eq h2 (by ac_rfl)⟩


/-! ## Stores to pairs of cells -/

theorem sat_stp {m : Memory} {a b u w : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u) ∗ (b ↦₆₄ w) ∗ F) (x y : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite b 8 = true ∧
      (m.write64 a x).write64 b y ⊨ (a ↦₆₄ x) ∗ (b ↦₆₄ y) ∗ F := by
  have h2 : m ⊨ (b ↦₆₄ w) ∗ ((a ↦₆₄ u) ∗ F) := Satisfies.of_eq h (by ac_rfl)
  refine ⟨(sat64_read h).2.2, (sat64_read h2).2.2, ?_⟩
  have h3 := sat64_write h x
  have h4 := sat64_write (Satisfies.of_eq h3 (Q := (b ↦₆₄ w) ∗ ((a ↦₆₄ x) ∗ F)) (by ac_rfl)) y
  exact Satisfies.of_eq h4 (by ac_rfl)

theorem sat_ldp {m : Memory} {a b u w : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u) ∗ (b ↦₆₄ w) ∗ F) :
    m.canRead a 8 = true ∧ m.canRead b 8 = true ∧ m.read64 a = u ∧ m.read64 b = w := by
  have h2 : m ⊨ (b ↦₆₄ w) ∗ ((a ↦₆₄ u) ∗ F) := Satisfies.of_eq h (by ac_rfl)
  exact ⟨(sat64_read h).2.1, (sat64_read h2).2.1, (sat64_read h).1, (sat64_read h2).1⟩


/-! ## Little-endian fields and slices -/

theorem uAt8_unpack (v : BitVec 64) : uAt 8 (unpack64 v) 0 = v.toNat := by
  have e : ∀ j < 8, ((unpack64 v).getD (0 + j) 0).toNat = v.toNat / 2 ^ (8 * j) % 256 := by
    intro j hj
    rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj),
      Option.getD_some, unpack64_getElem v j hj, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hlt := v.isLt
  simp only [uAt, List.range, List.range.loop, List.foldr_cons, List.foldr_nil]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega),
    e 5 (by omega), e 6 (by omega), e 7 (by omega)]
  simp only [Nat.reduceMul, Nat.reducePow]
  omega

theorem uAt_take_drop (n : Nat) (bs : List (BitVec 8)) (off k : Nat) (hk : n ≤ k) :
    uAt n ((bs.drop off).take k) 0 = uAt n bs off := by
  have : ∀ i < n, ((bs.drop off).take k).getD (0 + i) 0 = bs.getD (off + i) 0 := by
    intro i hi
    simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_take,
      if_pos (show i < k by omega), List.getElem?_drop]
  unfold uAt
  suffices ∀ l : List Nat, (∀ i ∈ l, i < n) →
      l.foldr (fun i acc => acc * 256 + (((bs.drop off).take k).getD (0 + i) 0).toNat) 0 =
      l.foldr (fun i acc => acc * 256 + (bs.getD (off + i) 0).toNat) 0 from
    this _ (fun i hi => List.mem_range.mp hi)
  intro l
  induction l with
  | nil => intro _; rfl
  | cons c l ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)), this c (hl c (by simp))]

/-! ## Carving a slice out of owned bytes -/


/-! ## Narrow stores -/

/-! ## Extra instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldrw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_tbz32 (t : BitVec 5) (ht : t ≠ 31#5) (bit : Nat) (off : BitVec 64) :
    execInstWithSvc svc (.tbz .W32 false (.gpr t) bit off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).getLsbD bit = false then pc + off else pc + 4#64) r sp ps m v := by
  cases h : (r t).getLsbD bit <;> simp [execInstWithSvc, ht, h]

end exec

/-! ## Runs of `mov xk, #0` -/

/-! ## Saved register pairs in a stack region -/

theorem memRegion_zero (a : BitVec 64) : memRegion a 0 = emp := by
  have h1 : memRegion a 0 ⊢ emp := by
    intro h hh
    obtain ⟨bs, hb⟩ := memRegion_entails_bytes a 0 (by omega) h hh
    obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hb
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    exact hb
  have h2 : emp ⊢ memRegion a 0 := fun h hh => bytes_entails_memRegion a [] h hh
  ext h
  exact ⟨h1 h, h2 h⟩

theorem carve_pair {m : Memory} {a : BitVec 64} {n : Nat} {F : SepProp}
    (h : m ⊨ memRegion a n ∗ F) (off k : Nat) (hn : n = off + 16 + k) (hk : n < 2 ^ 64) :
    ∃ u w : BitVec 64, m ⊨ ((a + BitVec.ofNat 64 off) ↦₆₄ u) ∗
      ((a + BitVec.ofNat 64 (off + 8)) ↦₆₄ w) ∗ memRegion a off ∗
      memRegion (a + BitVec.ofNat 64 (off + 16)) k ∗ F := by
  subst hn
  have h1 := sat_sep_mono h (show memRegion a (off + 16 + k) ⊢ _ from by
    rw [show off + 16 + k = off + (16 + k) by omega]
    exact memRegion_split a off (16 + k) (by omega))
  have h2 : m ⊨ memRegion (a + BitVec.ofNat 64 off) (16 + k) ∗ (memRegion a off ∗ F) :=
    Satisfies.of_eq h1 (by ac_rfl)
  obtain ⟨u, h3⟩ := sat_cell (b := a + BitVec.ofNat 64 (off + 8)) (k := 8 + k) h2
    (by omega) (by omega) (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      add_add_ofNat])
  obtain ⟨w, h4⟩ := sat_cell (b := a + BitVec.ofNat 64 (off + 16)) (k := k) h3
    (by omega) (by omega) (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      add_add_ofNat])
  exact ⟨u, w, Satisfies.of_eq h4 (by ac_rfl)⟩

theorem uncarve_pair (a u w : BitVec 64) (off k n : Nat) (hn : n = off + 16 + k)
    (hk : n < 2 ^ 64) :
    ((a + BitVec.ofNat 64 off) ↦₆₄ u) ∗ ((a + BitVec.ofNat 64 (off + 8)) ↦₆₄ w) ∗
      memRegion a off ∗ memRegion (a + BitVec.ofNat 64 (off + 16)) k ⊢ memRegion a n := by
  subst hn
  have s1 : memRegion a off ∗ ((a + BitVec.ofNat 64 off) ↦₆₄ u) ⊢ memRegion a (off + 8) :=
    Entails.trans (sepConj_mono (Entails.refl _) (cell_region _ u))
      (memRegion_merge _ _ off 8 rfl (by omega) (by omega))
  have s2 : memRegion a (off + 8) ∗ ((a + BitVec.ofNat 64 (off + 8)) ↦₆₄ w) ⊢
      memRegion a (off + 16) :=
    Entails.trans (sepConj_mono (Entails.refl _) (cell_region _ w))
      (memRegion_merge _ _ (off + 8) 8 rfl (by omega) (by omega))
  have s3 := memRegion_merge a (a + BitVec.ofNat 64 (off + 16)) (off + 16) k rfl (by omega)
    (by omega)
  refine Entails.trans (Entails.of_eq (Q := (((memRegion a off ∗ ((a + BitVec.ofNat 64 off) ↦₆₄ u)) ∗
      ((a + BitVec.ofNat 64 (off + 8)) ↦₆₄ w)) ∗
      memRegion (a + BitVec.ofNat 64 (off + 16)) k)) (by ac_rfl)) ?_
  exact Entails.trans (sepConj_mono (Entails.trans (sepConj_mono s1 (Entails.refl _)) s2)
    (Entails.refl _)) s3

/-- `sat_stp` at a pair `a`, `a + 8`. -/
theorem stp_pair {m : Memory} {a b u w : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u) ∗ (b ↦₆₄ w) ∗ F) (hb : b = a + 8#64) (x y : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite (a + 8#64) 8 = true ∧
      (m.write64 a x).write64 (a + 8#64) y ⊨ (a ↦₆₄ x) ∗ (b ↦₆₄ y) ∗ F := by
  subst hb; exact sat_stp h x y

theorem ldp_pair {m : Memory} {a b u w : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u) ∗ (b ↦₆₄ w) ∗ F) (hb : b = a + 8#64) :
    m.canRead a 8 = true ∧ m.canRead (a + 8#64) 8 = true ∧ m.read64 a = u ∧
      m.read64 (a + 8#64) = w := by
  subst hb; exact sat_ldp h

/-! ## Callee-saved registers -/

/-! ## The carry chain `adds; ccmp …, #2, lo; b.hi` -/

/-! ## Fetch inside a relocation-free slice -/

def noRel (F len : Nat) : Bool :=
  opensslDebianAesGcmText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)

/-! ## Fetch from a decoded segment -/

theorem mem_of_lookup {n : String} {o : Nat}
    (h : lookup n opensslDebianAesGcmText.symbols = some o) :
    n ∈ opensslDebianAesGcmText.symbols.map Prod.fst := by
  have : ∀ l : List (String × Nat), lookup n l = some o → n ∈ l.map Prod.fst := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons a l ih =>
      obtain ⟨k, v⟩ := a
      intro h
      unfold lookup at h
      rw [List.find?_cons] at h
      split at h
      · rename_i e; simp only [beq_iff_eq] at e; simp [e]
      · exact List.mem_cons_of_mem _ (ih h)
  exact this _ h

/-- Start a run from the entry state as an abstract state. -/
theorem reach_entry {p : Program} {s0 : State} {Q : State → Prop} {a : BitVec 64} (h : s0.pc = a)
    (hr : Reach p (mkS s0 a s0.regs.regs s0.sp s0.pstate s0.mem s0.vregs.regs) Q) : Reach p s0 Q := by
  subst h; exact hr

end AesGcm128.A

end
end

section
section
/-! # Code words of the functions proved by prover A -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcm128.A

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw

def W_init : List (BitVec 32) :=
  [0xd503233f, 0xa9bd7bfd, 0x910003fd, 0xa90153f3, 0xaa0003f3, 0xaa0203f4, 0xd2803802, 0xa9025bf5,
   0xaa0103f5, 0x52800001, 0x94000000, 0xa9185674, 0x91014276, 0xaa1503e2, 0xaa1603e1, 0xaa1603e0,
   0xd63f0280, 0x90000000, 0xf9400000, 0x91058263, 0x90000002, 0x91000042, 0xf900b262, 0xb9400004,
   0xa9450660, 0xdac00c00, 0xdac00c21, 0xa9050660, 0x90000001, 0x90000000, 0x91000021, 0x91000000,
   0xa9008460, 0x36280124, 0x90000002, 0xf9400042, 0xf900b262, 0x90000000, 0xf9400000, 0x90000001,
   0xf9400021, 0xa9008061, 0xaa1603e1, 0x91018260, 0xaa0203f0, 0xa94153f3, 0xa9425bf5, 0xa8c37bfd,
   0xd50323bf, 0xd61f0200]

theorem sl_init : Slice 58912 W_init := by unfold Slice W_init; decide +kernel

end AesGcm128.A

end
end

section
section
/-! # `CRYPTO_gcm128_aad`: prologue and epilogue -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcm128.A

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw

/-- The six saved cells of the frame at `T`. -/
def SavA (T : BitVec 64) (r : BitVec 5 → BitVec 64) : SepProp :=
  (T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5) ∗ ((T + 16#64) ↦₆₄ r 19#5) ∗
  ((T + 24#64) ↦₆₄ r 20#5) ∗ ((T + 32#64) ↦₆₄ r 21#5) ∗ ((T + 40#64) ↦₆₄ r 22#5)

section
variable {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
  (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
include hP hCL

end

end AesGcm128.A

end
end

section
section
/-! Byte-string GHASH facts used by the representation `gcmRep`. -/

namespace AesGcm128

open AesGcmDebian Sp80038D Fips197

end AesGcm128

end
end

section
section
/-! # `CRYPTO_gcm128_init` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcm128.A

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw Sp80038D Fips197

/-! ## Math: `H` in host order -/

theorem ex_rev {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.dataProc1 .W64 .REV (.gpr d) (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (Arm64.rev64 (r n))) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

theorem blockOfBytes_unpack (a b : BitVec 64) :
    blockOfBytes (unpack64 a ++ unpack64 b) = Arm64.rev64 a ++ Arm64.rev64 b := by
  simp only [unpack64, List.cons_append, List.nil_append]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [blockOfBytes, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, Arm64.rev64,
    BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem hNative_eq (a b : BitVec 64) (e : List (BitVec 8)) (he : unpack64 a ++ unpack64 b = e) :
    unpack64 (Arm64.rev64 a) ++ unpack64 (Arm64.rev64 b) = hNative (blockOfBytes e) := by
  have h := blockOfBytes_unpack a b
  rw [he] at h
  have h1 : (blockOfBytes e).extractLsb' 64 64 = Arm64.rev64 a := by
    rw [h]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi, -BitVec.getLsbD_eq_getElem]
  have h2 : (blockOfBytes e).extractLsb' 0 64 = Arm64.rev64 b := by
    rw [h]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi, -BitVec.getLsbD_eq_getElem]
  unfold hNative
  rw [h1, h2, unpack64_eq_leBytes, unpack64_eq_leBytes]

/-! ## Code -/

theorem nr_init1 : noRel 58912 40 = true := by unfold noRel; decide +kernel

theorem wi (i off : Nat) (w : BitVec 32) (hw : W_init[i]? = some w) (hoff : off = 58912 + 4 * i) :
    T.wordAt off = w := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp hw
  rw [hoff]; show opensslDebianAesGcmText.wordAt (58912 + 4 * i) = w
  rw [wordAt_of_slice sl_init i hi, e]

section
variable {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
  (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
include hP hCL

/-- Fetch of an unrelocated instruction of the function, in the relocation-free segment
`[F, F + len)`. -/
theorem fni {F len : Nat} (h : noRel F len = true) (i off : Nat) (w : BitVec 32) (ins : Instr)
    (hw : W_init[i]? = some w)
    (hoff : off = 58912 + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 66656 ∧ F ≤ off ∧ off < F + len)
    (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins :=
  fetch_slice hP hCL sl_init i off hw ⟨hoff.1, hoff.2.1, hoff.2.2.1⟩
    (relocAt_none_of_range h hoff.2.2.2.1 hoff.2.2.2.2) hd

end

theorem nr_init2 : noRel 58956 24 = true := by unfold noRel; decide +kernel
theorem nr_init3 : noRel 58988 4 = true := by unfold noRel; decide +kernel
theorem nr_init4 : noRel 59000 24 = true := by unfold noRel; decide +kernel
theorem nr_init5 : noRel 59040 8 = true := by unfold noRel; decide +kernel
theorem nr_init6 : noRel 59056 4 = true := by unfold noRel; decide +kernel
theorem nr_init7 : noRel 59076 36 = true := by unfold noRel; decide +kernel

/-! ## Relocated instructions -/

def gotChkI (off : Nat) (sym : String) : Bool :=
  match T.relocAt? off, T.relocAt? (off + 4) with
  | some r1, some _ => (r1.kind == .adrGotPage) && (r1.sym == sym) && (r1.addend == 0)
  | _, _ => false

theorem gotPair_words (off : Nat) {w1 w2 : BitVec 32} (h1 : T.wordAt off = w1)
    (h2 : T.wordAt (off + 4) = w2)
    (h : (match T.relocAt? off, T.relocAt? (off + 4) with
      | some r1, some r2 =>
        r1.kind == .adrGotPage && r2.kind == .ld64GotLo12Nc &&
        r1.sym == r2.sym && r1.addend == 0 && r2.addend == 0 &&
        isAdrpWord w1 && isLdr64UnsignedWord w2 &&
        (w1 &&& 0x1f#32) == (w2 &&& 0x1f#32) &&
        ((w2 >>> 5) &&& 0x1f#32) == (w1 &&& 0x1f#32) &&
        (w1 &&& 0x1f#32) != 0x1f#32
      | _, _ => false) = true) : T.gotPairAt off = true := by
  unfold CodeBlock.gotPairAt
  rw [h1, h2]
  exact h

theorem relaxable_words (off : Nat) {w1 w2 : BitVec 32} (h1 : T.wordAt off = w1)
    (h2 : T.wordAt (off + 4) = w2)
    (h : (match T.relocAt? off, T.relocAt? (off + 4) with
      | some r1, some r2 =>
        r1.kind == .adrpHi21 && r2.kind == .addLo12 && r1.sym == r2.sym && r1.addend == r2.addend &&
        isAdrpWord w1 && isAddImm64Word w2 &&
        (w1 &&& 0x1f#32) == (w2 &&& 0x1f#32) &&
        ((w2 >>> 5) &&& 0x1f#32) == (w1 &&& 0x1f#32) &&
        (w1 &&& 0x1f#32) != 0x1f#32
      | _, _ => false) = true) : T.relaxableAt off = true := by
  unfold CodeBlock.relaxableAt
  rw [h1, h2]
  exact h

/-- A GOT access to a function of the block. -/
theorem got_fnI {pl : Placement} {ex : String → Option (State → State)}
    (hE : EnvOk pl ex) {off o i : Nat} {sym : String} {n : BitVec 5} {w1 w2 : BitVec 32}
    (hc : gotChkI off sym = true) (hg : T.gotPairAt off = true)
    (hsym : lookup sym opensslDebianAesGcmText.symbols = some o)
    (hw1 : W_init[i]? = some w1) (hw2 : W_init[i + 1]? = some w2) (hoff : off = 58912 + 4 * i)
    (hrd : w1.extractLsb' 0 5 = n)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8))
      (upd r n (pl.base + BitVec.ofNat 64 o)) sp ps m v) Q) :
    Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  unfold gotChkI at hc
  split at hc
  · rename_i r1 r2 h1 h2
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨k, es⟩, ea⟩ := hc
    have hd : gotDirect pl off = true := by
      have := gotLocal hE r1 (reloc_mem h1) k (by rw [es]; exact mem_of_lookup hsym)
      rwa [reloc_off h1] at this
    refine got_direct (placeable hE) h1 h2 hg hd (wi i off w1 hw1 hoff)
      (wi (i + 1) (off + 4) w2 hw2 (by omega)) hrd hrun hCL ?_
    rw [target_symbol es ea hsym]
    exact h
  · cases hc

/-- The GOT access to `OPENSSL_armcap_P`: `x0` gets the address of the capability word. -/
theorem got_cap {pl : Placement} {ex : String → Option (State → State)}
    (hE : EnvOk pl ex) {cap : BitVec 32} {F : SepProp}
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m) (hm : m ⊨ armcapRes pl cap ∗ F)
    (hcont : ∀ (x : BitVec 64) (H : SepProp), (H ⊢ armcapRes pl cap) → (m ⊨ H ∗ F) →
      (∀ (m' : Memory) (G : SepProp), m' ⊨ H ∗ G → m'.canRead x 4 = true ∧ m'.read32 x = cap) →
      Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 58988) (upd r 0#5 x) sp ps m v) Q) :
    Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 58980) r sp ps m v) Q := by
  have hc : gotChkI 58980 "OPENSSL_armcap_P" = true := by unfold gotChkI; decide +kernel
  have hg : T.gotPairAt 58980 = true := (gotPair_words 58980 (wordAt_of_slice sl_init 17 (by decide)) (wordAt_of_slice sl_init 18 (by decide)) (by decide +kernel))
  have hmem : 58980 ∈ armcapSites := by unfold armcapSites gotSites; decide +kernel
  have hx : lookup "OPENSSL_armcap_P" T.symbols = none := by decide +kernel
  have hdir : gotDirect pl (armcapSites.headD 0) = gotDirect pl 58980 :=
    (armcapUniform hE _ hmem).symm
  have rd : ∀ (m : Memory) (a : BitVec 64) (G : SepProp), m ⊨ (a ↦ᵣ leBytes 4 cap) ∗ G →
      m.canRead a 4 = true ∧ m.read32 a = cap := by
    intro m a G h
    have hr := readable_of_ro h
    have e0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
    refine ⟨?_, ?_⟩
    · have := canRead_slice hr 0 4 (by simp [leBytes_length])
      rwa [e0] at this
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := read32_of hr 0 (by simp [leBytes_length]) (i / 8) (by omega)
      rw [e0, leBytes_getElem] at this
      have := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) this
      simp only [BitVec.getLsbD_extractLsb', Nat.zero_add,
        show i % 8 < 8 by omega, decide_true, Bool.true_and] at this
      rwa [show 8 * (i / 8) + i % 8 = i by omega] at this
  unfold gotChkI at hc
  split at hc
  rotate_left
  · cases hc
  rename_i r1 r2 h1 h2
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨k, es⟩, ea⟩ := hc
  have ht : T.target pl r1 = pl.ρ "OPENSSL_armcap_P" := target_extern es ea hx
  have w1 := wi 17 58980 _ (show W_init[17]? = some 0x90000000#32 from rfl) rfl
  have w2 := wi 18 58984 _ (show W_init[18]? = some 0xf9400000#32 from rfl) rfl
  unfold armcapRes at hm
  rw [hdir] at hm
  cases hd : gotDirect pl 58980
  · rw [hd] at hm
    simp only [Bool.false_eq_true, if_false] at hm
    rw [sepExists_sepConj, sat_sepExists] at hm
    obtain ⟨a, hm⟩ := hm
    rw [sepConj_assoc] at hm
    have hr := readable_of_ro hm
    have e0 : pl.ρ "OPENSSL_armcap_P" + BitVec.ofNat 64 0 = pl.ρ "OPENSSL_armcap_P" :=
      BitVec.add_zero _
    have hlen : (bytesLE 8 a).length = 8 := by simp [bytesLE]
    have hcr : m.canRead (pl.ρ "OPENSSL_armcap_P") 8 = true := by
      have := canRead_slice hr 0 8 (by omega)
      rwa [e0] at this
    have hrd : m.read64 (pl.ρ "OPENSSL_armcap_P") = a := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := read64_of hr 0 (by omega) (i / 8) (by omega)
      rw [e0] at this
      have e : (bytesLE 8 a)[0 + i / 8]'(by omega) = a.extractLsb' (8 * (i / 8)) 8 := by
        simp only [bytesLE, List.getElem_map, List.getElem_range, Nat.zero_add]
        try (apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj])
      rw [e] at this
      have := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) this
      simp only [BitVec.getLsbD_extractLsb',
        show i % 8 < 8 by omega, decide_true, Bool.true_and] at this
      rwa [show 8 * (i / 8) + i % 8 = i by omega] at this
    have hH : (pl.ρ "OPENSSL_armcap_P" ↦ᵣ bytesLE 8 a) ∗ (a ↦ᵣ leBytes 4 cap) ⊢
        armcapRes pl cap := by
      unfold armcapRes
      rw [hdir, hd]
      simp only [Bool.false_eq_true, if_false]
      intro h hh
      exact ⟨a, hh⟩
    have hmH : m ⊨ ((pl.ρ "OPENSSL_armcap_P" ↦ᵣ bytesLE 8 a) ∗ (a ↦ᵣ leBytes 4 cap)) ∗ F :=
      Satisfies.of_eq hm (sepConj_assoc _ _ _).symm
    have h4 : ∀ (m' : Memory) (G : SepProp), m' ⊨ ((pl.ρ "OPENSSL_armcap_P" ↦ᵣ bytesLE 8 a) ∗
        (a ↦ᵣ leBytes 4 cap)) ∗ G → m'.canRead a 4 = true ∧ m'.read32 a = cap := fun m' G h =>
      rd m' a _ (Satisfies.of_eq h
        (Q := (a ↦ᵣ leBytes 4 cap) ∗ ((pl.ρ "OPENSSL_armcap_P" ↦ᵣ bytesLE 8 a) ∗ G))
        (by rw [sepConj_assoc]; exact sepConj_left_comm _ _ _))
    refine got_load (placeable hE) h1 h2 hg hd w1 w2 (n := 0#5) (by decide) hrun hCL
      (by rw [ht]; exact hcr) ?_
    rw [ht, hrd]
    exact hcont a _ hH hmH h4
  · rw [hd, if_pos rfl] at hm
    have hH : (pl.ρ "OPENSSL_armcap_P" ↦ᵣ leBytes 4 cap) ⊢ armcapRes pl cap := by
      unfold armcapRes
      rw [hdir, hd, if_pos rfl]
      exact Entails.refl _
    refine got_direct (placeable hE) h1 h2 hg hd w1 w2 (n := 0#5) (by decide) hrun hCL ?_
    rw [ht]
    exact hcont _ _ hH hm (fun m' G h => rd m' _ G h)

/-- The adjacent `adrp x2; add x2` pair at `58992`: some address. -/
theorem init_adrp {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (hcont : ∀ x : BitVec 64,
      Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 59000) (upd r 2#5 x) sp ps m v) Q) :
    Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 58992) r sp ps m v) Q := by
  have hg : T.relaxableAt 58992 = true := (relaxable_words 58992 (wordAt_of_slice sl_init 20 (by decide)) (wordAt_of_slice sl_init 21 (by decide)) (by decide +kernel))
  have hc : ((T.relocAt? 58992).isSome && (T.relocAt? 58996).isSome) = true := by decide +kernel
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hc
  obtain ⟨⟨r1, h1⟩, ⟨r2, h2⟩⟩ := hc
  have w1 := wi 20 58992 _ (show W_init[20]? = some 0x90000002#32 from rfl) rfl
  have w2 := wi 21 58996 _ (show W_init[21]? = some 0x91000042#32 from rfl) rfl
  exact adrp_add hP h1 h2 hg w1 w2 (n := 2#5) (by decide) hrun hCL (hcont _)

/-- The interleaved `adrp x1; adrp x0; add x1; add x0` at `59024`: two addresses. -/
theorem init_adrp2 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (hcont : ∀ x y : BitVec 64,
      Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 59040)
        (upd (upd r 1#5 x) 0#5 y) sp ps m v) Q) :
    Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 59024) r sp ps m v) Q := by
  have hc : (((T.relocAt? 59024).map (·.kind) == some .adrpHi21) &&
      ((T.relocAt? 59028).map (·.kind) == some .adrpHi21) &&
      ((T.relocAt? 59032).map (·.kind) == some .addLo12) &&
      ((T.relocAt? 59036).map (·.kind) == some .addLo12) &&
      ((T.relocAt? 59024).map (fun r => (r.sym, r.addend)) ==
        (T.relocAt? 59032).map (fun r => (r.sym, r.addend))) &&
      ((T.relocAt? 59028).map (fun r => (r.sym, r.addend)) ==
        (T.relocAt? 59036).map (fun r => (r.sym, r.addend)))) = true := by decide +kernel
  have nr1 : T.relaxableAt 59024 = false := by decide +kernel
  have nr2 : T.relaxableAt 59028 = false := by decide +kernel
  have nr3 : (decide (4 ≤ 59032) && T.relaxableAt (59032 - 4)) = false := by decide +kernel
  have nr4 : (decide (4 ≤ 59036) && T.relaxableAt (59036 - 4)) = false := by decide +kernel
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, s13⟩, s24⟩ := hc
  obtain ⟨r1, h1, k1⟩ := Option.map_eq_some_iff.mp k1
  obtain ⟨r2, h2, k2⟩ := Option.map_eq_some_iff.mp k2
  obtain ⟨r3, h3, k3⟩ := Option.map_eq_some_iff.mp k3
  obtain ⟨r4, h4, k4⟩ := Option.map_eq_some_iff.mp k4
  rw [h1, h3] at s13
  rw [h2, h4] at s24
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at s13 s24
  have t13 : T.target pl r3 = T.target pl r1 := by unfold CodeBlock.target; rw [s13.1, s13.2]
  have t24 : T.target pl r4 = T.target pl r2 := by unfold CodeBlock.target; rw [s24.1, s24.2]
  have w1 := wi 28 59024 _ (show W_init[28]? = some 0x90000001#32 from rfl) rfl
  have w2 := wi 29 59028 _ (show W_init[29]? = some 0x90000000#32 from rfl) rfl
  have w3 := wi 30 59032 _ (show W_init[30]? = some 0x91000021#32 from rfl) rfl
  have w4 := wi 31 59036 _ (show W_init[31]? = some 0x91000000#32 from rfl) rfl
  refine Reach.mk hrun (fetch_adrp hP hCL h1 k1 nr1 w1 (by decide)) ?_
  rw [show Reg.fromZRBits ((0x90000001#32).extractLsb' 0 5) = .gpr 1#5 by decide,
    ex_adr _ _ _ _ _ _ _ _ _ _ (by decide), if_pos rfl, pc4]
  refine Reach.mk hrun (fetch_adrp hP hCL h2 k2 nr2 w2 (by decide)) ?_
  rw [show Reg.fromZRBits ((0x90000000#32).extractLsb' 0 5) = .gpr 0#5 by decide,
    ex_adr _ _ _ _ _ _ _ _ _ _ (by decide), if_pos rfl, pc4]
  refine Reach.mk hrun (fetch_addlo hP hCL h3 k3 nr3 w3 (by decide)) ?_
  rw [show Reg.fromSPBits ((0x91000021#32).extractLsb' 0 5) = .gpr 1#5 by decide,
    show Reg.fromSPBits ((0x91000021#32).extractLsb' 5 5) = .gpr 1#5 by decide,
    ex_add_imm _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetch_addlo hP hCL h4 k4 nr4 w4 (by decide)) ?_
  rw [show Reg.fromSPBits ((0x91000000#32).extractLsb' 0 5) = .gpr 0#5 by decide,
    show Reg.fromSPBits ((0x91000000#32).extractLsb' 5 5) = .gpr 0#5 by decide,
    ex_add_imm _ _ (by decide) (by decide), pc4]
  refine Reach.congr ?_ (hcont (pageOf (pl.base + BitVec.ofNat 64 59024) +
      (pageOf (T.target pl r1) - pageOf (pl.base + BitVec.ofNat 64 59024)) +
      ((T.target pl r3).extractLsb' 0 12).zeroExtend 64)
    (pageOf (pl.base + BitVec.ofNat 64 (59024 + 4)) +
      (pageOf (T.target pl r2) - pageOf (pl.base + BitVec.ofNat 64 (59024 + 4))) +
      ((T.target pl r4).extractLsb' 0 12).zeroExtend 64))
  congr 1
  funext j
  by_cases h0 : j = 0#5
  · subst h0; simp (config := { decide := true }) [upd_apply]
  by_cases h1' : j = 1#5
  · subst h1'; simp (config := { decide := true }) [upd_apply]
  simp only [upd_apply, if_neg h0, if_neg h1']

/-- `bl memset`. -/
theorem init_bl {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (hcont : Reach (P pl ex) (mkS s0 (pl.ρ "memset")
      (upd r 30#5 (pl.base + BitVec.ofNat 64 58956)) sp ps m v) Q) :
    Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 58952) r sp ps m v) Q := by
  have hc : (match T.relocAt? 58952 with
      | some r => (r.kind == .call26) && (r.sym == "memset") && (r.addend == 0) &&
          (T.b2bNext? r).isNone
      | none => false) = true := by decide +kernel
  have hx : lookup "memset" T.symbols = none := by decide +kernel
  split at hc
  rotate_left
  · cases hc
  rename_i r1 h1
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
  obtain ⟨⟨⟨k, es⟩, ea⟩, hb⟩ := hc
  have f := fetch_bl hP hCL h1 k hb
    (wi 10 58952 _ (show W_init[10]? = some 0x94000000#32 from rfl) rfl)
  refine Reach.mk hrun f ?_
  rw [ex_bl, target_extern es ea hx, pc4,
    show pl.base + BitVec.ofNat 64 58952 + (pl.ρ "memset" - (pl.base + BitVec.ofNat 64 58952)) =
      pl.ρ "memset" by rw [BitVec.add_comm, BitVec.sub_add_cancel]]
  exact hcont

/-! ## The walk -/

theorem sav3_region (T : BitVec 64) (r : BitVec 5 → BitVec 64) : SavA T r ⊢ memRegion T 48 := by
  have p0 := uncarve_pair T (r 29#5) (r 30#5) 0 0 16 rfl (by omega)
  have p1 := uncarve_pair T (r 19#5) (r 20#5) 16 0 32 rfl (by omega)
  have p2 := uncarve_pair T (r 21#5) (r 22#5) 32 0 48 rfl (by omega)
  simp only [memRegion_zero, emp_sepConj, sepConj_emp,
    show T + BitVec.ofNat 64 0 = T from BitVec.add_zero T, Nat.zero_add, Nat.reduceAdd] at p0 p1 p2
  unfold SavA
  refine Entails.trans (Entails.of_eq (Q := (((T + 32#64) ↦₆₄ r 21#5) ∗ ((T + 40#64) ↦₆₄ r 22#5) ∗
    (((T + 16#64) ↦₆₄ r 19#5) ∗ ((T + 24#64) ↦₆₄ r 20#5) ∗
    ((T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5))))) (by ac_rfl)) ?_
  exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) p0)) p1))) p2

theorem enc_len {key ks p : List (BitVec 8)} (h : KeySchedOk key ks) :
    (Fips197.encrypt key p).length = 16 := by
  have e : (expandedKey key).length = 16 * (rounds key.length + 1) := by
    rw [← h.2.2.1, List.length_take, h.2.1]
    rcases h.1 with h | h | h <;> simp [rounds, h]
  simp only [Fips197.encrypt, cipher, Fips197.xorBytes, shiftRows, List.length_zipWith,
    List.length_map, List.length_range, List.length_take, List.length_drop, e]
  omega

theorem htable_length (H : BitVec 128) : (htable H).length = 192 := by
  simp [htable, leBytes_length, List.range_succ]

/-- The context after `memset`, cut at the fields the code writes. -/
theorem ctx_split (c : BitVec 64) :
    (c ↦ₛ List.replicate 448 (0#8)) =
      (c ↦ₛ List.replicate 80 0#8) ∗ (((c + 80#64) ↦ₛ List.replicate 16 0#8) ∗
      (((c + 96#64) ↦ₛ List.replicate 192 0#8) ∗ (((c + 288#64) ↦ₛ List.replicate 64 0#8) ∗
      (((c + 352#64) ↦₆₄ 0#64) ∗ (((c + 360#64) ↦₆₄ 0#64) ∗ (((c + 368#64) ↦₆₄ 0#64) ∗
      (((c + 376#64) ↦₆₄ 0#64) ∗ (((c + 384#64) ↦₆₄ 0#64) ∗ (((c + 392#64) ↦₆₄ 0#64) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8)))))))))) := by
  have e : List.replicate 448 (0#8) = List.replicate 80 0#8 ++ (List.replicate 16 0#8 ++
      (List.replicate 192 0#8 ++ (List.replicate 64 0#8 ++ (unpack64 0#64 ++ (unpack64 0#64 ++
      (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64 ++
      List.replicate 48 0#8))))))))) := by decide +kernel
  rw [e]
  simp only [pointsToBytes_append, pointsTo64_eq_bytes, List.length_replicate, unpack64_length,
    BitVec.add_assoc, BitVec.reduceOfNat, BitVec.reduceAdd]

end AesGcm128.A

open AesGcmDebian AesGcm128.A Arm64 Arm64.Obj AesGcmFw Fips197 Sp80038D in
theorem AesGcmDebian.gcm_init_ok_dev : publicOk "CRYPTO_gcm128_init" (gcmInitSpec gcmRep) := by
  have hsym : lookup "CRYPTO_gcm128_init" opensslDebianAesGcmText.symbols = some 58912 := by
    decide +kernel
  have saes : lookup "aes_v8_encrypt" opensslDebianAesGcmText.symbols = some 672 := by
    decide +kernel
  have sinit : lookup "gcm_init_v8" opensslDebianAesGcmText.symbols = some 13648 := by
    decide +kernel
  have sgm : lookup "gcm_gmult_v8" opensslDebianAesGcmText.symbols = some 14256 := by
    decide +kernel
  have sgh : lookup "gcm_ghash_v8" opensslDebianAesGcmText.symbols = some 14368 := by
    decide +kernel
  refine publicOk_of 58912 (by unfold opensslDebianAesGcmLib; decide +kernel) hsym
    (mem_of_lookup hsym) ?_
  intro pl ex hE x R s0 hpc hrun hpre hal hCL
  obtain ⟨roK, cb, key, ks, cap⟩ := x
  have e0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  have e1 : s0.readReg64 .x1 = s0.regs.regs 1#5 := rfl
  have e2 : s0.readReg64 .x2 = s0.regs.regs 2#5 := rfl
  simp only [gcmInitSpec, e0, e1, e2, sepConj_assoc] at hpre
  rw [sat_pure_sep] at hpre
  obtain ⟨⟨hcb, hks, hcap, haes⟩, hpre⟩ := hpre
  have hP := placeable hE
  refine reach_entry hpc ?_
  generalize hr : s0.regs.regs = r at *
  generalize hsp : s0.sp = sp at *
  generalize hvr : s0.vregs.regs = v0 at *
  generalize s0.pstate = ps0
  obtain ⟨T, hT⟩ : ∃ T : BitVec 64, T = sp - 48#64 := ⟨_, rfl⟩
  have hTal : T &&& 0b1111#64 = 0#64 := by rw [hT]; exact al16_sub _ 48 (by decide) (by decide) hal
  generalize hc : r 0#5 = c at *
  generalize hkp : r 1#5 = kp at *
  obtain ⟨D, hD⟩ : ∃ D, D = opensslDebianAesGcmLib.dataInit pl := ⟨_, rfl⟩
  rw [← hD] at hpre
  -- the frame
  have hm0 : s0.mem ⊨ memRegion (sp - 4144#64) 4144 ∗ ((c ↦ₛ cb) ∗ bytesIn roK kp ks ∗
      armcapRes pl cap ∗ D ∗ R) :=
    Satisfies.of_eq hpre (by
      simp only [stackFrame, hsp, show (BitVec.ofNat 64 4144 : BitVec 64) = 4144#64 from rfl]
      ac_rfl)
  have eT : sp - 4144#64 + BitVec.ofNat 64 4096 = T := by rw [hT]; bv_omega
  have hm1 := sat_sep_mono hm0 (memRegion_split (sp - 4144#64) 4096 48 (by omega))
  rw [eT, sepConj_assoc] at hm1
  generalize hF0 : memRegion (sp - 4144#64) 4096 ∗ (c ↦ₛ cb) ∗ bytesIn roK kp ks ∗
      armcapRes pl cap ∗ D ∗ R = F0
  have hm2 : s0.mem ⊨ memRegion T 48 ∗ F0 := Satisfies.of_eq hm1 (by rw [← hF0]; ac_rfl)
  obtain ⟨a, b, h1⟩ := carve_pair hm2 32 0 rfl (by omega)
  rw [memRegion_zero, emp_sepConj] at h1
  obtain ⟨c', d, h2⟩ := carve_pair (a := T) (n := 32)
    (F := ((T + BitVec.ofNat 64 32) ↦₆₄ a) ∗ ((T + BitVec.ofNat 64 (32 + 8)) ↦₆₄ b) ∗ F0)
    (Satisfies.of_eq h1 (by ac_rfl)) 16 0 rfl (by omega)
  rw [memRegion_zero, emp_sepConj] at h2
  obtain ⟨e, f, h3⟩ := carve_pair (a := T) (n := 16)
    (F := ((T + BitVec.ofNat 64 16) ↦₆₄ c') ∗ ((T + BitVec.ofNat 64 (16 + 8)) ↦₆₄ d) ∗
      ((T + BitVec.ofNat 64 32) ↦₆₄ a) ∗ ((T + BitVec.ofNat 64 (32 + 8)) ↦₆₄ b) ∗ F0)
    (Satisfies.of_eq h2 (by ac_rfl)) 0 0 rfl (by omega)
  rw [memRegion_zero, emp_sepConj, memRegion_zero, emp_sepConj] at h3
  simp only [show T + BitVec.ofNat 64 0 = T from BitVec.add_zero T, Nat.zero_add,
    Nat.reduceAdd, BitVec.reduceOfNat] at h3
  -- paciasp
  refine Reach.mk hrun (fni hP hCL nr_init1 0 58912 _ (.hint 0x19#7) rfl (by decide) rfl) ?_
  rw [ex_hint, pc4]
  -- stp x29, x30, [sp, #-48]!
  have s1 := stp_pair (a := T) (b := T + 8#64) (u := e) (w := f)
    (F := ((T + 16#64) ↦₆₄ c') ∗ ((T + 24#64) ↦₆₄ d) ∗ ((T + 32#64) ↦₆₄ a) ∗
      ((T + 40#64) ↦₆₄ b) ∗ F0) (Satisfies.of_eq h3 (by ac_rfl)) rfl (r 29#5) (r 30#5)
  have eP : sp + 0xffffffffffffffd0#64 = T := by rw [hT]; bv_omega
  refine Reach.mkC hrun hCL (fni hP hCL nr_init1 1 _ _
    (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffd0#64)) rfl (by decide) rfl) ?_
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal (by rw [eP]; exact s1.1)
    (by rw [eP]; exact s1.2.1), eP, pc4]
  intro hCL1; simp only [mkS_mem] at hCL1
  have h4 := s1.2.2
  generalize (s0.mem.write64 T (r 29#5)).write64 (T + 8#64) (r 30#5) = m1 at h4 hCL1 ⊢
  refine Reach.mk hrun (fni hP hCL1 nr_init1 2 _ _
    (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false) rfl (by decide) rfl) ?_
  rw [ex_add_gpr_sp _ (by decide), pc4]
  -- stp x19, x20, [sp, #16]
  have s2 := stp_pair (a := T + 16#64) (b := T + 24#64) (u := c') (w := d)
    (F := (T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5) ∗ ((T + 32#64) ↦₆₄ a) ∗
      ((T + 40#64) ↦₆₄ b) ∗ F0) (Satisfies.of_eq h4 (by ac_rfl))
    (by rw [BitVec.add_assoc]; rfl) (r 19#5) (r 20#5)
  refine Reach.mkC hrun hCL1 (fni hP hCL1 nr_init1 3 _ _
    (.stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) rfl (by decide) rfl) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s2.1 s2.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL2; simp only [mkS_mem] at hCL2
  have h5 := s2.2.2
  generalize (m1.write64 (T + 16#64) (r 19#5)).write64 (T + 16#64 + 8#64) (r 20#5) = m2 at h5 hCL2 ⊢
  refine Reach.mk hrun (fni hP hCL2 nr_init1 4 _ _
    (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fni hP hCL2 nr_init1 5 _ _
    (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 2#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fni hP hCL2 nr_init1 6 _ _
    (.moveWide .W64 .MOVZ (.gpr 2#5) 0x01c0#16 0) rfl (by decide) rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hc]
  -- stp x21, x22, [sp, #32]
  have s3 := stp_pair (a := T + 32#64) (b := T + 40#64) (u := a) (w := b)
    (F := (T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5) ∗ ((T + 16#64) ↦₆₄ r 19#5) ∗
      ((T + 24#64) ↦₆₄ r 20#5) ∗ F0) (Satisfies.of_eq h5 (by ac_rfl))
    (by rw [BitVec.add_assoc]; rfl) (r 21#5) (r 22#5)
  refine Reach.mkC hrun hCL2 (fni hP hCL2 nr_init1 7 _ _
    (.stp .W64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)) rfl (by decide) rfl) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s3.1 s3.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL3; simp only [mkS_mem] at hCL3
  have h6 := s3.2.2
  generalize (m2.write64 (T + 32#64) (r 21#5)).write64 (T + 32#64 + 8#64) (r 22#5) = m3 at h6 hCL3 ⊢
  refine Reach.mk hrun (fni hP hCL3 nr_init1 8 _ _
    (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 1#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fni hP hCL3 nr_init1 9 _ _
    (.moveWide .W32 .MOVZ (.gpr 1#5) 0x0000#16 0) rfl (by decide) rfl) ?_
  rw [ex_movz32 _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hkp]
  -- bl memset
  refine init_bl hP hrun hCL3 ?_
  have hm4 : m3 ⊨ memRegion c 448 ∗ memRegion (sp - 4144#64) 4096 ∗ (SavA T r ∗
      bytesIn roK kp ks ∗ armcapRes pl cap ∗ D ∗ R) := by
    have h7 : m3 ⊨ (c ↦ₛ cb) ∗ (memRegion (sp - 4144#64) 4096 ∗ (SavA T r ∗
        bytesIn roK kp ks ∗ armcapRes pl cap ∗ D ∗ R)) :=
      Satisfies.of_eq h6 (by
        rw [← hF0]
        unfold SavA; simp only [sepConj_assoc]; ac_rfl)
    have := sat_sep_mono h7 (bytes_entails_memRegion c cb)
    rwa [hcb] at this
  have estk : T - BitVec.ofNat 64 4096 = sp - 4144#64 := by rw [hT]; bv_omega
  refine hook_entry hE memset_mem VerifiedLibraries.Musl.cryptoMemsetSpec (c, 0#8, 448)
    (memset_hook (hooksOk hE)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (SavA T r ∗ bytesIn roK kp ks ∗ armcapRes pl cap ∗ D ∗ R) hrun hTal hCL3 ?_ ?_
  · simp only [VerifiedLibraries.Musl.cryptoMemsetSpec, VerifiedLibraries.Musl.cExtern,
      sepConj_assoc]
    rw [sat_pure_sep]
    refine ⟨?_, ?_⟩
    · simp (config := { decide := true }) [State.readReg64, State.readReg32, Reg.x0, Reg.x1, Reg.x2,
        mkS, RegFile.read, upd_apply, hc]
    · simp only [VerifiedLibraries.Musl.externStack, ProofLib.stackAt, mkS_sp, estk]
      exact Satisfies.of_eq hm4 (by ac_rfl)
  intro sf1 ret1 hp1
  simp only [VerifiedLibraries.Musl.cryptoMemsetSpec, VerifiedLibraries.Musl.cExtern,
    VerifiedLibraries.Musl.externStack, ProofLib.stackAt, mkS_sp, estk, sepConj_assoc] at hp1
  rw [sat_pure_sep] at hp1
  obtain ⟨_, hp1⟩ := hp1
  rw [ctx_split] at hp1
  simp only [sepConj_assoc] at hp1
  refine reach_entry (a := pl.base + BitVec.ofNat 64 58956)
    (by rw [ret1.pc]; simp only [upd_same]) ?_
  have k19 : sf1.regs.regs 19#5 = c := by
    rw [ret1.kept 19#5 (by decide) (by decide)]; simp (config := { decide := true }) [upd_apply]
  have k20 : sf1.regs.regs 20#5 = r 2#5 := by
    rw [ret1.kept 20#5 (by decide) (by decide)]; simp (config := { decide := true }) [upd_apply]
  have k21 : sf1.regs.regs 21#5 = kp := by
    rw [ret1.kept 21#5 (by decide) (by decide)]; simp (config := { decide := true }) [upd_apply]
  have kk1 : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → sf1.regs.regs k = r k := by
    intro k h1 h2
    rw [ret1.kept k (by omega) (by omega)]
    have ne : ∀ j : BitVec 5, j.toNat < 23 ∨ 29 ≤ j.toNat → k ≠ j := by
      intro j hj e; subst e; omega
    simp only [upd_apply, if_neg (ne 29#5 (by decide)), if_neg (ne 19#5 (by decide)),
      if_neg (ne 20#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 21#5 (by decide)),
      if_neg (ne 1#5 (by decide)), if_neg (ne 30#5 (by decide))]
  have run1 := ret1.running
  have hsp1 := ret1.sp
  have hv1 := ret1.vkept
  have hCL4 := ret1.code
  rw [hsp1]
  generalize sf1.regs.regs = r1 at *
  generalize sf1.vregs.regs = v1 at *
  generalize sf1.pstate = ps1
  generalize sf1.mem = m4 at *
  -- stp x20, x21, [x19, #0x180]
  have e392 : c + 384#64 + 8#64 = c + 392#64 := by rw [BitVec.add_assoc]; rfl
  have s4 := stp_pair (m := m4) (a := c + 384#64) (b := c + 392#64) (u := 0#64) (w := 0#64)
    (F := memRegion (sp - 4144#64) 4096 ∗ (c ↦ₛ List.replicate 80 0#8) ∗
      ((c + 80#64) ↦ₛ List.replicate 16 0#8) ∗ ((c + 96#64) ↦ₛ List.replicate 192 0#8) ∗
      ((c + 288#64) ↦ₛ List.replicate 64 0#8) ∗ ((c + 352#64) ↦₆₄ 0#64) ∗
      ((c + 360#64) ↦₆₄ 0#64) ∗ ((c + 368#64) ↦₆₄ 0#64) ∗ ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗ SavA T r ∗ bytesIn roK kp ks ∗
      armcapRes pl cap ∗ D ∗ R)
    (Satisfies.of_eq hp1 (by ac_rfl)) e392.symm (r 2#5) kp
  refine Reach.mkC run1 hCL4 (fni hP hCL4 nr_init2 11 _ _
    (.stp .W64 (.gpr 20#5) (.gpr 21#5) (.Offset (.gpr 19#5) 0x180#64)) rfl (by decide) rfl) ?_
  rw [ex_stp64_gpr _ _ _ (by decide) (by decide) (by decide) _ (by rw [k19]; exact s4.1)
    (by rw [k19]; exact s4.2.1), k19, k20, k21, pc4]
  intro hCL5; simp only [mkS_mem] at hCL5
  have h8 := s4.2.2
  generalize (m4.write64 (c + 384#64) (r 2#5)).write64 (c + 384#64 + 8#64) kp = m5 at h8 hCL5 ⊢
  refine Reach.mk run1 (fni hP hCL5 nr_init2 12 _ _
    (.addSubImm .W64 .ADD (.gpr 22#5) (.gpr 19#5) 0x050#12 false) rfl (by decide) rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4, k19,
    show (0x050#12).zeroExtend 64 = 80#64 from rfl]
  refine Reach.mk run1 (fni hP hCL5 nr_init2 13 _ _
    (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 21#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk run1 (fni hP hCL5 nr_init2 14 _ _
    (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 22#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk run1 (fni hP hCL5 nr_init2 15 _ _
    (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 22#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk run1 (fni hP hCL5 nr_init2 16 _ _ (.blr (.gpr 20#5)) rfl (by decide) rfl) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, k20, k21]
  -- aes_v8_encrypt(H, H, key)
  have hz : (List.replicate 16 (0#8)).length = 16 := by simp
  refine call_internal (none, roK, key, ks, List.replicate 16 0#8, List.replicate 16 0#8)
    publicOk_aes_v8_encrypt.2 hE saes (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
    (by rw [haes, fnAddr_of saes])
    (memRegion (sp - 4144#64) 4096 ∗ (c ↦ₛ List.replicate 80 0#8) ∗
      ((c + 96#64) ↦ₛ List.replicate 192 0#8) ∗
      ((c + 288#64) ↦ₛ List.replicate 64 0#8) ∗ ((c + 352#64) ↦₆₄ 0#64) ∗
      ((c + 360#64) ↦₆₄ 0#64) ∗ ((c + 368#64) ↦₆₄ 0#64) ∗ ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 384#64) ↦₆₄ r 2#5) ∗ ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗ SavA T r ∗
      armcapRes pl cap ∗ R) run1 hTal hCL5 ?_ ?_
  · simp only [encryptSpec, ioPre, sepConj_assoc, State.readReg64, Reg.x0, Reg.x1, Reg.x2, mkS,
      RegFile.read]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    refine sat_pure_sep.mpr ⟨by first | exact ⟨hks, hz, hz⟩ | trivial, ?_⟩
    refine sat_pure_sep.mpr ⟨by first | exact ⟨hks, hz, hz⟩ | trivial, ?_⟩
    rw [← hD]
    exact Satisfies.of_eq h8 (by ac_rfl)
  intro sf2 ret2 hp2
  simp only [encryptSpec, ioPost, sepConj_assoc, State.readReg64, Reg.x0, Reg.x1, Reg.x2, mkS,
    RegFile.read] at hp2
  simp (config := { decide := true }) only [upd_apply, if_false, if_true] at hp2
  rw [← hD] at hp2
  obtain ⟨en, hen⟩ : ∃ en, en = Fips197.encrypt key (List.replicate 16 0#8) := ⟨_, rfl⟩
  rw [← hen] at hp2
  have lenl : en.length = 16 := by rw [hen]; exact enc_len hks
  obtain ⟨a0, ha0⟩ := AesGcm128.A.eight_bytes (en.take 8) (by simp [lenl])
  obtain ⟨a1, ha1⟩ := AesGcm128.A.eight_bytes (en.drop 8) (by simp [lenl])
  have hen2 : unpack64 a0 ++ unpack64 a1 = en := by rw [ha0, ha1, List.take_append_drop]
  have hsplit : ((c + 80#64) ↦ₛ en) = ((c + 80#64) ↦₆₄ a0) ∗ ((c + 88#64) ↦₆₄ a1) := by
    rw [← hen2, pointsToBytes_append, pointsTo64_eq_bytes, pointsTo64_eq_bytes, unpack64_length,
      BitVec.add_assoc]
    rfl
  rw [hsplit] at hp2
  simp only [sepConj_assoc] at hp2
  refine reach_entry (a := pl.base + BitVec.ofNat 64 58980)
    (by rw [ret2.pc]; simp only [upd_same]) ?_
  have q19 : sf2.regs.regs 19#5 = c := by
    rw [ret2.kept 19#5 (by decide) (by decide)]
    simp (config := { decide := true }) [upd_apply, k19]
  have q22 : sf2.regs.regs 22#5 = c + 80#64 := by
    rw [ret2.kept 22#5 (by decide) (by decide)]; simp (config := { decide := true }) [upd_apply]
  have kk2 : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → sf2.regs.regs k = r k := by
    intro k h1 h2
    rw [ret2.kept k (by omega) (by omega)]
    have ne : ∀ j : BitVec 5, j.toNat < 23 ∨ 29 ≤ j.toNat → k ≠ j := by
      intro j hj e; subst e; omega
    simp only [upd_apply, if_neg (ne 22#5 (by decide)), if_neg (ne 2#5 (by decide)),
      if_neg (ne 1#5 (by decide)), if_neg (ne 0#5 (by decide)), if_neg (ne 30#5 (by decide))]
    exact kk1 k h1 h2
  have run2 := ret2.running
  have hv2 : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (sf2.vregs.regs k).truncate 64 = (v0 k).truncate 64 :=
    fun k h1 h2 => (ret2.vkept k h1 h2).trans (hv1 k h1 h2)
  have hCL6 := ret2.code
  rw [ret2.sp]
  generalize sf2.regs.regs = r2 at *
  generalize sf2.vregs.regs = v2 at *
  generalize sf2.pstate = ps2
  generalize sf2.mem = m6 at *
  -- the capability word
  refine got_cap hE run2 hCL6 (cap := cap)
    (F := memRegion (sp - 4144#64) 4096 ∗ (c ↦ₛ List.replicate 80 0#8) ∗
      ((c + 80#64) ↦₆₄ a0) ∗ ((c + 88#64) ↦₆₄ a1) ∗ ((c + 96#64) ↦ₛ List.replicate 192 0#8) ∗
      ((c + 288#64) ↦ₛ List.replicate 64 0#8) ∗ ((c + 352#64) ↦₆₄ 0#64) ∗
      ((c + 360#64) ↦₆₄ 0#64) ∗ ((c + 368#64) ↦₆₄ 0#64) ∗ ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 384#64) ↦₆₄ r 2#5) ∗ ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗ SavA T r ∗ bytesIn roK kp ks ∗ D ∗ R)
    (Satisfies.of_eq hp2 (by ac_rfl)) (fun xc H hH h9 hrd => ?_)
  refine Reach.mk run2 (fni hP hCL6 nr_init3 19 58988 _
    (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 19#5) 0x160#12 false) rfl (by decide) rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19,
    show (0x160#12).zeroExtend 64 = 352#64 from rfl]
  refine init_adrp hP run2 hCL6 (fun y2 => ?_)
  -- str x2, [x19, #0x160]
  have w1 := sat64_write (m := m6) (a := c + 352#64) (v := 0#64)
    (F := H ∗ memRegion (sp - 4144#64) 4096 ∗ (c ↦ₛ List.replicate 80 0#8) ∗
      ((c + 80#64) ↦₆₄ a0) ∗ ((c + 88#64) ↦₆₄ a1) ∗ ((c + 96#64) ↦ₛ List.replicate 192 0#8) ∗
      ((c + 288#64) ↦ₛ List.replicate 64 0#8) ∗
      ((c + 360#64) ↦₆₄ 0#64) ∗ ((c + 368#64) ↦₆₄ 0#64) ∗ ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 384#64) ↦₆₄ r 2#5) ∗ ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗ SavA T r ∗ bytesIn roK kp ks ∗ D ∗ R)
    (Satisfies.of_eq h9 (by ac_rfl)) y2
  have cw1 := (sat64_read w1).2.2
  have cw0 : m6.canWrite (c + 352#64) 8 = true :=
    (sat64_read (m := m6) (a := c + 352#64) (v := 0#64)
      (F := H ∗ memRegion (sp - 4144#64) 4096 ∗ (c ↦ₛ List.replicate 80 0#8) ∗
        ((c + 80#64) ↦₆₄ a0) ∗ ((c + 88#64) ↦₆₄ a1) ∗ ((c + 96#64) ↦ₛ List.replicate 192 0#8) ∗
        ((c + 288#64) ↦ₛ List.replicate 64 0#8) ∗
        ((c + 360#64) ↦₆₄ 0#64) ∗ ((c + 368#64) ↦₆₄ 0#64) ∗ ((c + 376#64) ↦₆₄ 0#64) ∗
        ((c + 384#64) ↦₆₄ r 2#5) ∗ ((c + 392#64) ↦₆₄ kp) ∗
        ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗ SavA T r ∗ bytesIn roK kp ks ∗ D ∗ R)
      (Satisfies.of_eq h9 (by ac_rfl))).2.2
  refine Reach.mkC run2 hCL6 (fni hP hCL6 nr_init4 22 59000 _
    (.str .X64 (.gpr 2#5) (.Offset (.gpr 19#5) 0x160#64)) rfl (by decide) rfl) ?_
  rw [ex_str64_gpr _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19]
    exact cw0), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19,
    show c + 0x160#64 = c + 352#64 from rfl]
  intro hCL7; simp only [mkS_mem] at hCL7
  generalize m6.write64 (c + 352#64) y2 = m7 at w1 hCL7 ⊢
  -- ldr w4, [x0]
  have rc := hrd m7 _ (Satisfies.of_eq w1 (sepConj_left_comm _ _ _))
  refine Reach.mk run2 (fni hP hCL7 nr_init4 23 _ _
    (.ldr .W32 .W32 false (.gpr 4#5) (.Offset (.gpr 0#5) 0x0#64)) rfl (by decide) rfl) ?_
  have ea0 : xc + 0x0#64 = xc := BitVec.add_zero _
  rw [ex_ldrw _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, ea0]; exact rc.1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, ea0, rc.2]
  -- ldp x0, x1, [x19, #0x50]
  have e88 : c + 80#64 + 8#64 = c + 88#64 := by rw [BitVec.add_assoc]; rfl
  have l1 := ldp_pair (m := m7) (a := c + 80#64) (b := c + 88#64) (u := a0) (w := a1)
    (F := ((c + 352#64) ↦₆₄ y2) ∗ H ∗ memRegion (sp - 4144#64) 4096 ∗
      (c ↦ₛ List.replicate 80 0#8) ∗ ((c + 96#64) ↦ₛ List.replicate 192 0#8) ∗
      ((c + 288#64) ↦ₛ List.replicate 64 0#8) ∗
      ((c + 360#64) ↦₆₄ 0#64) ∗ ((c + 368#64) ↦₆₄ 0#64) ∗ ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 384#64) ↦₆₄ r 2#5) ∗ ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗ SavA T r ∗ bytesIn roK kp ks ∗ D ∗ R)
    (Satisfies.of_eq w1 (by ac_rfl)) e88.symm
  refine Reach.mk run2 (fni hP hCL7 nr_init4 24 _ _
    (.ldp .W64 false (.gpr 0#5) (.gpr 1#5) (.Offset (.gpr 19#5) 0x50#64)) rfl (by decide) rfl) ?_
  rw [ex_ldp64_gpr _ _ _ (by decide) (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19]; exact l1.1)
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19]; exact l1.2.1),
    pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19,
    show c + 0x50#64 = c + 80#64 from rfl, l1.2.2.1, l1.2.2.2]
  refine Reach.mk run2 (fni hP hCL7 nr_init4 25 _ _
    (.dataProc1 .W64 .REV (.gpr 0#5) (.gpr 0#5)) rfl (by decide) rfl) ?_
  rw [ex_rev _ _ (by decide) (by decide), pc4]
  refine Reach.mk run2 (fni hP hCL7 nr_init4 26 _ _
    (.dataProc1 .W64 .REV (.gpr 1#5) (.gpr 1#5)) rfl (by decide) rfl) ?_
  rw [ex_rev _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have s5 := stp_pair (m := m7) (a := c + 80#64) (b := c + 88#64) (u := a0) (w := a1)
    (F := ((c + 352#64) ↦₆₄ y2) ∗ H ∗ memRegion (sp - 4144#64) 4096 ∗
      (c ↦ₛ List.replicate 80 0#8) ∗ ((c + 96#64) ↦ₛ List.replicate 192 0#8) ∗
      ((c + 288#64) ↦ₛ List.replicate 64 0#8) ∗
      ((c + 360#64) ↦₆₄ 0#64) ∗ ((c + 368#64) ↦₆₄ 0#64) ∗ ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 384#64) ↦₆₄ r 2#5) ∗ ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗ SavA T r ∗ bytesIn roK kp ks ∗ D ∗ R)
    (Satisfies.of_eq w1 (by ac_rfl)) e88.symm (Arm64.rev64 a0) (Arm64.rev64 a1)
  refine Reach.mkC run2 hCL7 (fni hP hCL7 nr_init4 27 _ _
    (.stp .W64 (.gpr 0#5) (.gpr 1#5) (.Offset (.gpr 19#5) 0x50#64)) rfl (by decide) rfl) ?_
  rw [ex_stp64_gpr _ _ _ (by decide) (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19]; exact s5.1)
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19]; exact s5.2.1),
    pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19,
    show c + 0x50#64 = c + 80#64 from rfl]
  intro hCL8; simp only [mkS_mem] at hCL8
  have h10 := s5.2.2
  generalize (m7.write64 (c + 80#64) (Arm64.rev64 a0)).write64 (c + 80#64 + 8#64)
    (Arm64.rev64 a1) = m8 at h10 hCL8 ⊢
  refine init_adrp2 hP run2 hCL8 (fun y1 y0 => ?_)
  have e368 : c + 360#64 + 8#64 = c + 368#64 := by rw [BitVec.add_assoc]; rfl
  have s6 := stp_pair (m := m8) (a := c + 360#64) (b := c + 368#64) (u := 0#64) (w := 0#64)
    (F := ((c + 80#64) ↦₆₄ Arm64.rev64 a0) ∗ ((c + 88#64) ↦₆₄ Arm64.rev64 a1) ∗
      ((c + 352#64) ↦₆₄ y2) ∗ H ∗ memRegion (sp - 4144#64) 4096 ∗
      (c ↦ₛ List.replicate 80 0#8) ∗ ((c + 96#64) ↦ₛ List.replicate 192 0#8) ∗
      ((c + 288#64) ↦ₛ List.replicate 64 0#8) ∗ ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 384#64) ↦₆₄ r 2#5) ∗ ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗ SavA T r ∗ bytesIn roK kp ks ∗ D ∗ R)
    (Satisfies.of_eq h10 (by ac_rfl)) e368.symm y0 y1
  have e3a : c + 352#64 + 0x8#64 = c + 360#64 := by rw [BitVec.add_assoc]; rfl
  refine Reach.mkC run2 hCL8 (fni hP hCL8 nr_init5 32 59040 _
    (.stp .W64 (.gpr 0#5) (.gpr 1#5) (.Offset (.gpr 3#5) 0x8#64)) rfl (by decide) rfl) ?_
  rw [ex_stp64_gpr _ _ _ (by decide) (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, e3a]; exact s6.1)
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true, e3a]
        exact s6.2.1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, e3a]
  intro hCL9; simp only [mkS_mem] at hCL9
  have h11 := s6.2.2
  generalize (m8.write64 (c + 360#64) y0).write64 (c + 360#64 + 8#64) y1 = m9 at h11 hCL9 ⊢
  -- tbz w4, #5
  refine Reach.mk run2 (fni hP hCL9 nr_init5 33 _ _
    (.tbz .W32 false (.gpr 4#5) 5 0x24#64) rfl (by decide) rfl) ?_
  rw [ex_tbz32 _ (by decide), pc4, if_neg (by
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    simp [BitVec.getLsbD_setWidth, hcap.2.1])]
  refine got_fnI hE (off := 59048) (o := 13648) (i := 34) (sym := "gcm_init_v8") (n := 2#5)
    (by unfold gotChkI; decide +kernel) (gotPair_words 59048 (wordAt_of_slice sl_init 34 (by decide)) (wordAt_of_slice sl_init 35 (by decide)) (by decide +kernel)) sinit rfl rfl rfl (by decide) run2
    hCL9 ?_
  have w2 := sat64_write (m := m9) (a := c + 352#64) (v := y2)
    (F := ((c + 360#64) ↦₆₄ y0) ∗ ((c + 368#64) ↦₆₄ y1) ∗
      ((c + 80#64) ↦₆₄ Arm64.rev64 a0) ∗ ((c + 88#64) ↦₆₄ Arm64.rev64 a1) ∗
      H ∗ memRegion (sp - 4144#64) 4096 ∗
      (c ↦ₛ List.replicate 80 0#8) ∗ ((c + 96#64) ↦ₛ List.replicate 192 0#8) ∗
      ((c + 288#64) ↦ₛ List.replicate 64 0#8) ∗ ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 384#64) ↦₆₄ r 2#5) ∗ ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗ SavA T r ∗ bytesIn roK kp ks ∗ D ∗ R)
    (Satisfies.of_eq h11 (by ac_rfl)) (pl.base + BitVec.ofNat 64 13648)
  have cw2 : m9.canWrite (c + 352#64) 8 = true :=
    (sat64_read (m := m9) (a := c + 352#64) (v := y2)
      (F := ((c + 360#64) ↦₆₄ y0) ∗ ((c + 368#64) ↦₆₄ y1) ∗
        ((c + 80#64) ↦₆₄ Arm64.rev64 a0) ∗ ((c + 88#64) ↦₆₄ Arm64.rev64 a1) ∗
        H ∗ memRegion (sp - 4144#64) 4096 ∗
        (c ↦ₛ List.replicate 80 0#8) ∗ ((c + 96#64) ↦ₛ List.replicate 192 0#8) ∗
        ((c + 288#64) ↦ₛ List.replicate 64 0#8) ∗ ((c + 376#64) ↦₆₄ 0#64) ∗
        ((c + 384#64) ↦₆₄ r 2#5) ∗ ((c + 392#64) ↦₆₄ kp) ∗
        ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗ SavA T r ∗ bytesIn roK kp ks ∗ D ∗ R)
      (Satisfies.of_eq h11 (by ac_rfl))).2.2
  refine Reach.mkC run2 hCL9 (fni hP hCL9 nr_init6 36 _ _
    (.str .X64 (.gpr 2#5) (.Offset (.gpr 19#5) 0x160#64)) rfl (by decide) rfl) ?_
  rw [ex_str64_gpr _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19]
    exact cw2), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19,
    show c + 0x160#64 = c + 352#64 from rfl]
  intro hCL10; simp only [mkS_mem] at hCL10
  generalize m9.write64 (c + 352#64) (pl.base + BitVec.ofNat 64 13648) = m10 at w2 hCL10 ⊢
  refine got_fnI hE (off := 59060) (o := 14256) (i := 37) (sym := "gcm_gmult_v8") (n := 0#5)
    (by unfold gotChkI; decide +kernel) (gotPair_words 59060 (wordAt_of_slice sl_init 37 (by decide)) (wordAt_of_slice sl_init 38 (by decide)) (by decide +kernel)) sgm rfl rfl rfl (by decide) run2
    hCL10 ?_
  refine got_fnI hE (off := 59068) (o := 14368) (i := 39) (sym := "gcm_ghash_v8") (n := 1#5)
    (by unfold gotChkI; decide +kernel) (gotPair_words 59068 (wordAt_of_slice sl_init 39 (by decide)) (wordAt_of_slice sl_init 40 (by decide)) (by decide +kernel)) sgh rfl rfl rfl (by decide) run2
    hCL10 ?_
  have s7 := stp_pair (m := m10) (a := c + 360#64) (b := c + 368#64) (u := y0) (w := y1)
    (F := ((c + 352#64) ↦₆₄ (pl.base + BitVec.ofNat 64 13648)) ∗
      ((c + 80#64) ↦₆₄ Arm64.rev64 a0) ∗ ((c + 88#64) ↦₆₄ Arm64.rev64 a1) ∗
      H ∗ memRegion (sp - 4144#64) 4096 ∗
      (c ↦ₛ List.replicate 80 0#8) ∗ ((c + 96#64) ↦ₛ List.replicate 192 0#8) ∗
      ((c + 288#64) ↦ₛ List.replicate 64 0#8) ∗ ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 384#64) ↦₆₄ r 2#5) ∗ ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗ SavA T r ∗ bytesIn roK kp ks ∗ D ∗ R)
    (Satisfies.of_eq w2 (by ac_rfl)) e368.symm (pl.base + BitVec.ofNat 64 14368)
    (pl.base + BitVec.ofNat 64 14256)
  refine Reach.mkC run2 hCL10 (fni hP hCL10 nr_init7 41 59076 _
    (.stp .W64 (.gpr 1#5) (.gpr 0#5) (.Offset (.gpr 3#5) 0x8#64)) rfl (by decide) rfl) ?_
  rw [ex_stp64_gpr _ _ _ (by decide) (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, e3a]; exact s7.1)
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true, e3a]
        exact s7.2.1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, e3a]
  intro hCL11; simp only [mkS_mem] at hCL11
  have h12 := s7.2.2
  generalize (m10.write64 (c + 360#64) (pl.base + BitVec.ofNat 64 14368)).write64
    (c + 360#64 + 8#64) (pl.base + BitVec.ofNat 64 14256) = m11 at h12 hCL11 ⊢
  refine Reach.mk run2 (fni hP hCL11 nr_init7 42 _ _
    (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 22#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk run2 (fni hP hCL11 nr_init7 43 _ _
    (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 19#5) 0x060#12 false) rfl (by decide) rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  refine Reach.mk run2 (fni hP hCL11 nr_init7 44 _ _
    (.logicalShift .W64 .ORR (.gpr 16#5) .xzr (.gpr 2#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19, q22,
    show (0x060#12).zeroExtend 64 = 96#64 from rfl]
  -- restore
  obtain ⟨Rst, hRst⟩ : ∃ Rst : SepProp, Rst = ((c + 352#64) ↦₆₄ (pl.base + BitVec.ofNat 64 13648)) ∗
      ((c + 80#64) ↦₆₄ Arm64.rev64 a0) ∗ ((c + 88#64) ↦₆₄ Arm64.rev64 a1) ∗
      H ∗ memRegion (sp - 4144#64) 4096 ∗
      (c ↦ₛ List.replicate 80 0#8) ∗ ((c + 96#64) ↦ₛ List.replicate 192 0#8) ∗
      ((c + 288#64) ↦ₛ List.replicate 64 0#8) ∗ ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 384#64) ↦₆₄ r 2#5) ∗ ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗ bytesIn roK kp ks ∗ D ∗ R ∗
      ((c + 360#64) ↦₆₄ (pl.base + BitVec.ofNat 64 14368)) ∗
      ((c + 368#64) ↦₆₄ (pl.base + BitVec.ofNat 64 14256)) := ⟨_, rfl⟩
  have h13 : m11 ⊨ SavA T r ∗ Rst := Satisfies.of_eq h12 (by rw [hRst]; ac_rfl)
  have hm := h13
  unfold SavA at hm
  simp only [sepConj_assoc] at hm
  have p1 := ldp_pair (a := T + 16#64) (b := T + 24#64) (u := r 19#5) (w := r 20#5)
    (F := (T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5) ∗ ((T + 32#64) ↦₆₄ r 21#5) ∗
      ((T + 40#64) ↦₆₄ r 22#5) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
    (by rw [BitVec.add_assoc]; rfl)
  have p2 := ldp_pair (a := T + 32#64) (b := T + 40#64) (u := r 21#5) (w := r 22#5)
    (F := (T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5) ∗ ((T + 16#64) ↦₆₄ r 19#5) ∗
      ((T + 24#64) ↦₆₄ r 20#5) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
    (by rw [BitVec.add_assoc]; rfl)
  have p3 := ldp_pair (a := T) (b := T + 8#64) (u := r 29#5) (w := r 30#5)
    (F := ((T + 16#64) ↦₆₄ r 19#5) ∗ ((T + 24#64) ↦₆₄ r 20#5) ∗ ((T + 32#64) ↦₆₄ r 21#5) ∗
      ((T + 40#64) ↦₆₄ r 22#5) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl)) rfl
  refine Reach.mk run2 (fni hP hCL11 nr_init7 45 _ _
    (.ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) rfl (by decide) rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal p1.1 p1.2.1, p1.2.2.1, p1.2.2.2, pc4]
  refine Reach.mk run2 (fni hP hCL11 nr_init7 46 _ _
    (.ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)) rfl (by decide) rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal p2.1 p2.2.1, p2.2.2.1, p2.2.2.2, pc4]
  refine Reach.mk run2 (fni hP hCL11 nr_init7 47 _ _
    (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x30#64)) rfl (by decide) rfl) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hTal p3.1 p3.2.1, p3.2.2.1, p3.2.2.2, pc4,
    show T + 0x30#64 = sp by rw [hT]; exact BitVec.sub_add_cancel _ _]
  refine Reach.mk run2 (fni hP hCL11 nr_init7 48 _ _ (.hint 0x1d#7) rfl (by decide) rfl) ?_
  rw [ex_hint, pc4]
  refine Reach.mk run2 (fni hP hCL11 nr_init7 49 _ _ (.br (.gpr 16#5)) rfl (by decide) rfl) ?_
  rw [ex_br _ _ _ _ _ _ _ _ _ (by decide)]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  -- tail call gcm_init_v8(Htable, H)
  have hH2 : unpack64 (Arm64.rev64 a0) ++ unpack64 (Arm64.rev64 a1) = hNative (hashKey key) := by
    rw [show hashKey key = blockOfBytes en by rw [hen]; rfl]
    exact hNative_eq a0 a1 en hen2
  have hsplit2 : ((c + 80#64) ↦ₛ hNative (hashKey key)) =
      ((c + 80#64) ↦₆₄ Arm64.rev64 a0) ∗ ((c + 88#64) ↦₆₄ Arm64.rev64 a1) := by
    rw [← hH2, pointsToBytes_append, pointsTo64_eq_bytes, pointsTo64_eq_bytes, unpack64_length,
      BitVec.add_assoc]
    rfl
  refine call_internal (false, hashKey key, List.replicate 192 0#8) publicOk_gcm_init_v8.2 hE sinit
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (SavA T r ∗ ((c + 352#64) ↦₆₄ (pl.base + BitVec.ofNat 64 13648)) ∗
      H ∗ memRegion (sp - 4144#64) 4096 ∗
      (c ↦ₛ List.replicate 80 0#8) ∗
      ((c + 288#64) ↦ₛ List.replicate 64 0#8) ∗ ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 384#64) ↦₆₄ r 2#5) ∗ ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗ bytesIn roK kp ks ∗ R ∗
      ((c + 360#64) ↦₆₄ (pl.base + BitVec.ofNat 64 14368)) ∗
      ((c + 368#64) ↦₆₄ (pl.base + BitVec.ofNat 64 14256))) run2 hal hCL11 ?_ ?_
  · simp only [initV8Spec, bytesIn, Bool.false_eq_true, if_false, sepConj_assoc, State.readReg64,
      Reg.x0, Reg.x1, mkS, RegFile.read]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [sat_pure_sep]
    refine ⟨by simp, ?_⟩
    rw [← hD, hsplit2]
    exact Satisfies.of_eq h13 (by rw [hRst]; simp only [bytesIn, sepConj_assoc]; ac_rfl)
  intro sf3 ret3 hp3
  simp only [initV8Spec, bytesIn, Bool.false_eq_true, if_false, sepConj_assoc, State.readReg64,
    Reg.x0, Reg.x1, mkS, RegFile.read] at hp3
  simp (config := { decide := true }) only [upd_apply, if_false, if_true] at hp3
  rw [← hD] at hp3
  refine reach_entry (a := r 30#5) (by rw [ret3.pc]; simp (config := { decide := true }) [upd_apply]) ?_
  rw [ret3.sp]
  refine Reach.done (done_of_mkS ret3.running (by rw [hr]) hsp.symm ?_ ?_ ?_)
  · intro k h1 h2
    rw [hr, ret3.kept k h1 h2]
    by_cases hk : 23 ≤ k.toNat ∧ k.toNat < 29
    · have ne : ∀ j : BitVec 5, j.toNat < 23 ∨ 29 ≤ j.toNat → k ≠ j := by
        intro j hj e; subst e; omega
      simp only [upd_apply, if_neg (ne 30#5 (by decide)), if_neg (ne 29#5 (by decide)),
        if_neg (ne 22#5 (by decide)), if_neg (ne 21#5 (by decide)),
        if_neg (ne 20#5 (by decide)), if_neg (ne 19#5 (by decide)),
        if_neg (ne 16#5 (by decide)), if_neg (ne 0#5 (by decide)),
        if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide)),
        if_neg (ne 3#5 (by decide)), if_neg (ne 4#5 (by decide))]
      exact kk2 k hk.1 hk.2
    · have : k = 19#5 ∨ k = 20#5 ∨ k = 21#5 ∨ k = 22#5 ∨ k = 29#5 := by
        simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
      rcases this with e | e | e | e | e <;> subst e <;>
        simp (config := { decide := true }) [upd_apply]
  · intro k h1 h2
    rw [hvr]
    exact (ret3.vkept k h1 h2).trans (hv2 k h1 h2)
  · have estk2 : sp - 4144#64 + BitVec.ofNat 64 4096 = T := eT
    have e0' : s0.readReg64 .x0 = c := e0
    have e1' : s0.readReg64 .x1 = kp := e1
    simp only [gcmInitSpec, e0', e1', sepConj_assoc, mkS_mem]
    obtain ⟨cb', hcb'⟩ : ∃ cb' : List (BitVec 8), cb' = List.replicate 80 0#8 ++
        (hNative (hashKey key) ++ (htable (hashKey key) ++ (List.replicate 64 0#8 ++
        (unpack64 (pl.base + BitVec.ofNat 64 13648) ++
        (unpack64 (pl.base + BitVec.ofNat 64 14368) ++
        (unpack64 (pl.base + BitVec.ofNat 64 14256) ++ (unpack64 0#64 ++ (unpack64 (r 2#5) ++
        (unpack64 kp ++ List.replicate 48 0#8))))))))) := ⟨_, rfl⟩
    have lN : (hNative (hashKey key)).length = 16 := by simp [hNative, leBytes_length]
    have lH := htable_length (hashKey key)
    have lcb : cb'.length = 448 := by
      rw [hcb']; simp only [List.length_append, List.length_replicate, unpack64_length, lN, lH]
    have hsl : ∀ (A B C : List (BitVec 8)) (off n : Nat), A.length = off → B.length = n →
        ((A ++ (B ++ C)).drop off).take n = B := by
      intro A B C off n h1 h2
      rw [List.drop_left' h1, List.take_left' h2]
    have u8 : ∀ (A C : List (BitVec 8)) (w : BitVec 64) (off : Nat), A.length = off →
        uAt 8 (A ++ (unpack64 w ++ C)) off = w.toNat := by
      intro A C w off h
      rw [← AesGcm128.A.uAt_take_drop 8 _ off 8 (Nat.le_refl _), hsl A _ C off 8 h (unpack64_length _),
        AesGcm128.A.uAt8_unpack]
    have hRep : gcmRep pl c kp cb' (GcmAbs.keyed key) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
      · show (cb'.drop 96).take 192 = htable (hashKey key)
        rw [hcb', ← List.append_assoc]
        exact hsl _ _ _ 96 192 (by simp [lN]) lH
      · rw [hcb', fnAddr_of sgh]
        simp only [← List.append_assoc (List.replicate 80 0#8)]
        rw [show ∀ (A B C D E F : List (BitVec 8)), A ++ B ++ (C ++ (D ++ (E ++ (F)))) =
          (A ++ B ++ C ++ D ++ E) ++ F by intros; simp only [List.append_assoc]]
        exact u8 _ _ _ 360 (by simp [lN, lH])
      · rw [hcb', fnAddr_of sgm]
        rw [show ∀ (A B C D E F G : List (BitVec 8)),
          A ++ (B ++ (C ++ (D ++ (E ++ (F ++ G))))) = (A ++ B ++ C ++ D ++ E ++ F) ++ G by
            intros; simp only [List.append_assoc]]
        exact u8 _ _ _ 368 (by simp [lN, lH])
      · rw [hcb', ← haes]
        rw [show ∀ (A B C D E F G H I : List (BitVec 8)),
          A ++ (B ++ (C ++ (D ++ (E ++ (F ++ (G ++ (H ++ I))))))) =
            (A ++ B ++ C ++ D ++ E ++ F ++ G ++ H) ++ I by intros; simp only [List.append_assoc]]
        exact u8 _ _ _ 384 (by simp [lN, lH])
      · rw [hcb']
        rw [show ∀ (A B C D E F G H I J : List (BitVec 8)),
          A ++ (B ++ (C ++ (D ++ (E ++ (F ++ (G ++ (H ++ (I ++ J)))))))) =
            (A ++ B ++ C ++ D ++ E ++ F ++ G ++ H ++ I) ++ J by
            intros; simp only [List.append_assoc]]
        exact u8 _ _ _ 392 (by simp [lN, lH])
    have hctx : (c ↦ₛ cb') = (c ↦ₛ List.replicate 80 0#8) ∗
        (((c + 80#64) ↦ₛ hNative (hashKey key)) ∗ (((c + 96#64) ↦ₛ htable (hashKey key)) ∗
        (((c + 288#64) ↦ₛ List.replicate 64 0#8) ∗
        (((c + 352#64) ↦₆₄ (pl.base + BitVec.ofNat 64 13648)) ∗
        (((c + 360#64) ↦₆₄ (pl.base + BitVec.ofNat 64 14368)) ∗
        (((c + 368#64) ↦₆₄ (pl.base + BitVec.ofNat 64 14256)) ∗
        (((c + 376#64) ↦₆₄ 0#64) ∗ (((c + 384#64) ↦₆₄ r 2#5) ∗ (((c + 392#64) ↦₆₄ kp) ∗
        ((c + 400#64) ↦ₛ List.replicate 48 0#8)))))))))) := by
      rw [hcb']
      simp only [pointsToBytes_append, pointsTo64_eq_bytes, List.length_replicate, unpack64_length,
        lN, lH, BitVec.add_assoc, BitVec.reduceOfNat, BitVec.reduceAdd]
    have hfr : memRegion (sp - 4144#64) 4096 ∗ SavA T r ⊢ memRegion (sp - 4144#64) 4144 :=
      Entails.trans (sepConj_mono (Entails.refl _) (sav3_region T r))
        (memRegion_merge _ _ 4096 48 eT.symm (by omega) (by omega))
    have hfin : sf3.mem ⊨ (memRegion (sp - 4144#64) 4096 ∗ SavA T r) ∗
        ((c ↦ₛ cb') ∗ bytesIn roK kp ks ∗ H ∗ D ∗ R) :=
      Satisfies.of_eq hp3 (by rw [hctx, hsplit2]; simp only [bytesIn, sepConj_assoc]; ac_rfl)
    have hfin2 := sat_sep_mono hfin hfr
    have hfin3 : sf3.mem ⊨ H ∗ (memRegion (sp - 4144#64) 4144 ∗ (c ↦ₛ cb') ∗ bytesIn roK kp ks ∗
        D ∗ R) := Satisfies.of_eq hfin2 (by ac_rfl)
    have hfin4 := sat_sep_mono hfin3 hH
    unfold gcmCtx
    rw [sepExists_sepConj, sat_sepExists]
    refine ⟨cb', ?_⟩
    simp only [sepConj_assoc]
    rw [sat_pure_sep]
    refine ⟨⟨lcb, hRep⟩, ?_⟩
    rw [← hD]
    exact Satisfies.of_eq hfin4 (by
      simp only [stackFrame, hsp, show (BitVec.ofNat 64 4144 : BitVec 64) = 4144#64 from rfl]
      ac_rfl)

end
end

section
open AesGcmDebian

theorem solution :
    publicOk "CRYPTO_gcm128_init" (gcmInitSpec gcmRep) := by
  apply AesGcmDebian.gcm_init_ok_dev <;> assumption

end
