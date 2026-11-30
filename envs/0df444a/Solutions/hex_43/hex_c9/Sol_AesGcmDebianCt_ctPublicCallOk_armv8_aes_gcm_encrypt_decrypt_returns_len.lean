-- Prove2me | solution 1 for AesGcmDebianCt.ctPublicCallOk_armv8_aes_gcm_encrypt_decrypt_returns_len
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T01:51:05.711003+00:00
-- url     : https://prove2.me/submissions/6b2d272b-38d2-446b-a940-09d533ac930c

import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls
import Theorems.hex_ca.hex_67.Thm_AesGcmDebianCt_ctPublicCallOk_unroll8_eor3_aes_gcm_enc_128_kernel
import Theorems.hex_07.hex_47.Thm_AesGcmDebianCt_ctPublicCallOk_unroll8_eor3_aes_gcm_enc_192_kernel
import Theorems.hex_2a.hex_6a.Thm_AesGcmDebianCt_ctPublicCallOk_unroll8_eor3_aes_gcm_enc_256_kernel
import Theorems.hex_c5.hex_3b.Thm_AesGcmDebianCt_ctPublicCallOk_unroll8_eor3_aes_gcm_dec_128_kernel
import Theorems.hex_3e.hex_1f.Thm_AesGcmDebianCt_ctPublicCallOk_unroll8_eor3_aes_gcm_dec_192_kernel
import Theorems.hex_9f.hex_5e.Thm_AesGcmDebianCt_ctPublicCallOk_unroll8_eor3_aes_gcm_dec_256_kernel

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

section
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmCtFw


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

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

end AesGcmCtFw
end

section
/-! # Execution by backward chaining, and the loop rules

`Reach p s Q`: from `s` the program `p` reaches a state satisfying `Q`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmCtFw

open Arm64 Arm64.Obj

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

end AesGcmCtFw
end

section
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmCtLib.program pl ex`. No hook has its entry point inside the text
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

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  opensslDebianAesGcmCtLib.program pl ex

abbrev T : CodeBlock := opensslDebianAesGcmCtText

theorem lib_text : opensslDebianAesGcmCtLib.text = opensslDebianAesGcmCtText := by
  unfold opensslDebianAesGcmCtLib; rfl

theorem text_code : opensslDebianAesGcmCtText.code = opensslDebianAesGcmCtPlacedCode := by
  unfold opensslDebianAesGcmCtText; rfl

theorem code_length : opensslDebianAesGcmCtPlacedCode.length = 67272 := by decide +kernel

theorem text_length : opensslDebianAesGcmCtLib.text.code.length = 67272 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmCtText.align = 32 := by unfold opensslDebianAesGcmCtText; rfl

theorem text_weak : opensslDebianAesGcmCtText.weakRefs = [] := by unfold opensslDebianAesGcmCtText; rfl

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
    (opensslDebianAesGcmCtLib.text.patched pl).length = 67272 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = opensslDebianAesGcmCtLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

theorem placeable {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    opensslDebianAesGcmCtLib.Placeable pl := h.1
theorem armcapUniform {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    ArmcapUniform pl := h.2.2.1

theorem textPlaceable {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) :
    opensslDebianAesGcmCtText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) :
    pl.base.toNat + 67272 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) (e : String)
    (he : e ∈ opensslDebianAesGcmCtText.externs) : 67272 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((opensslDebianAesGcmCtText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (opensslDebianAesGcmCtText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 67272) :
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
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 67272) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (opensslDebianAesGcmCtLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 67272 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := opensslDebianAesGcmCtLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((opensslDebianAesGcmCtLib.text.patched pl).drop off).take 4)[k]'(by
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
    (hP : opensslDebianAesGcmCtLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 67272) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (opensslDebianAesGcmCtText.patchedWord pl off) := by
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
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 67272 by omega), Option.isSome_none,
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
    (h : opensslDebianAesGcmCtText.relocAt? off = none) :
    opensslDebianAesGcmCtText.patchedWord pl off = opensslDebianAesGcmCtText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (opensslDebianAesGcmCtPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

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
    (hi : i < W.length) : opensslDebianAesGcmCtText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 67272)
    (hr : opensslDebianAesGcmCtText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmCtText.symbols = some off) :
    opensslDebianAesGcmCtLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AesGcmCtFw
end

section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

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

theorem ex_ldp64_post_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead sp 8 = true)
    (hr2 : m.canRead (sp + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex .sp off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 sp)) b (m.read64 (sp + 8#64)))
        (sp + off) ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr1, hr2, ha, hb,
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

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_bitfield (op : BitfieldOp) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (immr imms : Nat) :
    execInstWithSvc svc (.bitfield .W64 op (.gpr d) (.gpr n) immr imms) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (evalBitfield .W64 op (r d) (r n) immr imms)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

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

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_movz64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

theorem ex_str64_sp (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw : m.canWrite (sp + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (sp + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw, ha,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldr64_sp (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr : m.canRead (sp + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 (sp + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr, ha,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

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

end AesGcmCtFw
end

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

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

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

theorem reloc_range {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) :
    off % 4 = 0 ∧ off + 4 ≤ 67272 ∧
      T.relocInRange pl r.kind off (pl.base + BitVec.ofNat 64 off) (T.relocTarget pl off r) := by
  have := (textPlaceable hP).relocs_ok r (reloc_mem h)
  rw [reloc_off h, show T.code = opensslDebianAesGcmCtPlacedCode from text_code, code_length] at this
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
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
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
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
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

/-! ## GOT accesses -/

/-- The two relocated instructions of a GOT access, in the linker's three shapes. -/
theorem got_site {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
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

end AesGcmCtFw
end

section
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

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
    {F : SepProp} (hs : m ⊨ AesGcmDebian.bytesIn ro a bs ∗ F) : Readable m a bs := by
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

theorem leBytes_length {w : Nat} (n : Nat) (v : BitVec w) : (leBytes n v).length = n := by
  simp [leBytes]

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

end AesGcmCtFw
end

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

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt VerifiedLibraries.Musl
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

end AesGcmCtFw
end

section
/-! # The three input/output modes of the contracts (`ioPre`, `ioPost`) -/

set_option autoImplicit false

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

end AesGcmCtFw
end

section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

end exec

end AesGcmCtFw
end

section
/-! # Shared lemmas of the provider-function proofs

Stack frames as byte slices, reads of words inside owned bytes, the provider table in the data
object, and the instruction shapes the C code of the provider uses that `AesGcmDebianFw` lacks. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-! ## Stack frames -/

theorem bytes8_word (l : List (BitVec 8)) (hl : l.length = 8) : ∃ v : BitVec 64, unpack64 v = l := by
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
    simp only [unpack64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      interval_cases i <;> simp

theorem sub_add8 (sp : BitVec 64) (a : Nat) :
    sp - BitVec.ofNat 64 (a + 8) + 8#64 = sp - BitVec.ofNat 64 a := by
  rw [show BitVec.ofNat 64 (a + 8) = BitVec.ofNat 64 a + 8#64 by rw [BitVec.ofNat_add]]
  generalize BitVec.ofNat 64 a = x
  bv_omega

theorem slots_eq (sp : BitVec 64) (k : Nat) : ∀ (n : Nat) (cont : SepProp → SepProp),
    stackFrameSlotsCont sp k (n + 1) cont =
      ∃∗ bs : List (BitVec 8), ⌜bs.length = 8 * (n + 1)⌝ ∗
        cont ((sp - BitVec.ofNat 64 (8 * (k + n + 1))) ↦ₛ bs) := by
  intro n
  induction n with
  | zero =>
    intro cont
    ext h
    simp only [stackFrameSlotsCont, SepProp.holds_sepExists_iff, pure_sepConj_holds]
    have e : (k + 1) * 8 = 8 * (k + 0 + 1) := by omega
    rw [e]
    constructor
    · rintro ⟨v, hv⟩
      rw [pointsTo64_eq_bytes] at hv
      exact ⟨unpack64 v, rfl, hv⟩
    · rintro ⟨bs, hl, hb⟩
      obtain ⟨v, rfl⟩ := bytes8_word bs hl
      exact ⟨v, by rw [pointsTo64_eq_bytes]; exact hb⟩
  | succ n ih =>
    intro cont
    ext h
    rw [stackFrameSlotsCont]
    simp only [SepProp.holds_sepExists_iff, ih, pure_sepConj_holds]
    have e1 : (k + n + 2) * 8 = 8 * (k + n + 1) + 8 := by omega
    have e2 : 8 * (k + (n + 1) + 1) = 8 * (k + n + 1) + 8 := by omega
    have key : ∀ (v : BitVec 64) (bs : List (BitVec 8)),
        ((sp - BitVec.ofNat 64 ((k + n + 2) * 8)) ↦₆₄ v) ∗
          ((sp - BitVec.ofNat 64 (8 * (k + n + 1))) ↦ₛ bs) =
        ((sp - BitVec.ofNat 64 (8 * (k + (n + 1) + 1))) ↦ₛ (unpack64 v ++ bs)) := by
      intro v bs
      rw [e1, e2, pointsToBytes_append, pointsTo64_eq_bytes, unpack64_length,
        show BitVec.ofNat 64 8 = 8#64 from rfl, sub_add8]
    constructor
    · rintro ⟨v, bs, hl, hb⟩
      rw [key] at hb
      exact ⟨_, by simp [hl]; omega, hb⟩
    · rintro ⟨bs, hl, hb⟩
      obtain ⟨v, hv⟩ := bytes8_word (bs.take 8) (by simp; omega)
      refine ⟨v, bs.drop 8, by simp; omega, ?_⟩
      rw [key, hv, List.take_append_drop]
      exact hb

theorem frame_eq (sp : BitVec 64) (N : Nat) (h8 : N % 8 = 0) (h0 : 0 < N) :
    stackFrameAt sp N = ∃∗ bs : List (BitVec 8), ⌜bs.length = N⌝ ∗ ((sp - BitVec.ofNat 64 N) ↦ₛ bs) := by
  obtain ⟨n, hn⟩ : ∃ n, N = 8 * (n + 1) := ⟨N / 8 - 1, by omega⟩
  unfold stackFrameAt
  rw [if_neg (by simp; omega), if_pos (by simpa using h8)]
  unfold stackFrameSlotsFrom
  rw [show N / 8 = n + 1 by omega, slots_eq]
  simp only [Nat.zero_add, ← hn]

/-- The contracts' `stackFrame s N` (a region) as stack slots. -/
theorem region_frame (s : State) (N : Nat) (h8 : N % 8 = 0) (h0 : 0 < N) (hN : N < 2 ^ 64) :
    stackFrame s N = stackFrameAt s.sp N := by
  rw [frame_eq _ N h8 h0]
  unfold stackFrame
  ext h
  constructor
  · intro hh
    obtain ⟨bs, hb⟩ := memRegion_entails_bytes _ N hN h hh
    exact ⟨bs, hb⟩
  · rintro ⟨bs, hb⟩
    obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hb
    have := bytes_entails_memRegion (s.sp - BitVec.ofNat 64 N) bs h hb
    rwa [hl] at this

/-- The top `a` bytes and the `b` bytes below them. -/
theorem frame_split (sp : BitVec 64) (a b N : Nat) (hN : N = a + b) (ha : a % 8 = 0) (ha0 : 0 < a)
    (hb : b % 8 = 0) (hb0 : 0 < b) :
    stackFrameAt sp N = stackFrameAt (sp - BitVec.ofNat 64 a) b ∗ stackFrameAt sp a := by
  subst hN
  rw [frame_eq sp (a + b) (by omega) (by omega), frame_eq _ b hb hb0, frame_eq sp a ha ha0]
  have e1 : sp - BitVec.ofNat 64 a - BitVec.ofNat 64 b = sp - BitVec.ofNat 64 (a + b) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 a = x; generalize BitVec.ofNat 64 b = y
    bv_omega
  have e2 : sp - BitVec.ofNat 64 (a + b) + BitVec.ofNat 64 b = sp - BitVec.ofNat 64 a := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 a = x; generalize BitVec.ofNat 64 b = y
    bv_omega
  ext h
  simp only [sepExists_sepConj, SepProp.holds_sepExists_iff]
  constructor
  · rintro ⟨bs, hh⟩
    obtain ⟨hl, hh⟩ := pure_sepConj_holds.mp hh
    rw [pointsToBytes_split _ bs b (by omega), e2] at hh
    refine ⟨bs.take b, ?_⟩
    rw [sepConj_assoc, pure_sepConj_holds]
    refine ⟨by simp; omega, ?_⟩
    rw [e1, sepConj_comm, sepExists_sepConj, SepProp.holds_sepExists_iff]
    refine ⟨bs.drop b, ?_⟩
    rw [sepConj_assoc, pure_sepConj_holds]
    refine ⟨by simp; omega, ?_⟩
    rw [sepConj_comm]; exact hh
  · rintro ⟨l, hh⟩
    rw [sepConj_assoc, pure_sepConj_holds] at hh
    obtain ⟨hl, hh⟩ := hh
    rw [sepConj_comm, sepExists_sepConj, SepProp.holds_sepExists_iff] at hh
    obtain ⟨u, hh⟩ := hh
    rw [sepConj_assoc, pure_sepConj_holds] at hh
    obtain ⟨hu, hh⟩ := hh
    refine ⟨l ++ u, ?_⟩
    rw [pure_sepConj_holds, pointsToBytes_append, hl, e2, ← e1, sepConj_comm]
    exact ⟨by simp; omega, hh⟩

theorem frame32 (sp : BitVec 64) :
    stackFrameAt sp 32 = ∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
      ((sp - 32#64) ↦₆₄ v0) ∗ ((sp - 24#64) ↦₆₄ v1) ∗ ((sp - 16#64) ↦₆₄ v2) ∗ ((sp - 8#64) ↦₆₄ v3) :=
  rfl

/-! ## Stores and loads of single cells -/

/-! ## Words inside readable bytes -/

theorem eq_of_bytes64 {x y : BitVec 64}
    (h : ∀ j, j < 8 → x.extractLsb' (8 * j) 8 = y.extractLsb' (8 * j) 8) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  simpa [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod] using this

theorem eq_of_bytes32 {x y : BitVec 32}
    (h : ∀ j, j < 4 → x.extractLsb' (8 * j) 8 = y.extractLsb' (8 * j) 8) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  simpa [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod] using this

theorem read64_word {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (w : BitVec 64) (hn : off + 8 ≤ bs.length) (e : (bs.drop off).take 8 = leBytes 8 w) :
    m.read64 (a + BitVec.ofNat 64 off) = w := by
  apply eq_of_bytes64; intro j hj
  rw [read64_of h off hn j hj]
  have := congrArg (fun l : List (BitVec 8) => l[j]?) e
  simp only [List.getElem?_take, if_pos hj, List.getElem?_drop] at this
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by rw [leBytes_length]; omega),
    Option.some.injEq, leBytes_getElem] at this
  exact this

theorem read32_word {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (w : BitVec 32) (hn : off + 4 ≤ bs.length) (e : (bs.drop off).take 4 = leBytes 4 w) :
    m.read32 (a + BitVec.ofNat 64 off) = w := by
  apply eq_of_bytes32; intro j hj
  rw [read32_of h off hn j hj]
  have := congrArg (fun l : List (BitVec 8) => l[j]?) e
  simp only [List.getElem?_take, if_pos hj, List.getElem?_drop] at this
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by rw [leBytes_length]; omega),
    Option.some.injEq, leBytes_getElem] at this
  exact this

/-! ## Instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldrw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

end exec

end AesGcmCtFw

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_tbz' (t : BitVec 5) (ht : t ≠ 31#5) (b : Nat) (off : BitVec 64) :
    execInstWithSvc svc (.tbz .W32 false (.gpr t) b off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).getLsbD b = false then pc + off else pc + 4#64) r sp ps m v := by
  cases h : (r t).getLsbD b <;> simp [execInstWithSvc, ht, h]

end exec

/-! ## Relocation pairs, through the words -/

/-! ## The engine of the provider context -/

theorem uAt_congr (n : Nat) (a b : List (BitVec 8)) (i j : Nat)
    (h : ∀ k, k < n → a.getD (i + k) 0 = b.getD (j + k) 0) : uAt n a i = uAt n b j := by
  unfold uAt
  suffices ∀ l : List Nat, (∀ k ∈ l, k < n) →
      l.foldr (fun i_1 acc => acc * 256 + (a.getD (i + i_1) 0).toNat) 0 =
      l.foldr (fun i_1 acc => acc * 256 + (b.getD (j + i_1) 0).toNat) 0 from
    this _ (fun k hk => List.mem_range.mp hk)
  intro l hl
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldr_cons]
    rw [ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)), h x (hl x (by simp))]


theorem add_sub_self' (a t : BitVec 64) : a + (t - a) = t := by
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

/-! ## The provider table in the data object -/

theorem two_write {m : Memory} {a b x y : BitVec 64} {F : SepProp}
    (hs : m ⊨ (a ↦₆₄ x) ∗ (b ↦₆₄ y) ∗ F) (x' y' : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite b 8 = true ∧
      ((m.write64 a x').write64 b y' ⊨ (a ↦₆₄ x') ∗ (b ↦₆₄ y') ∗ F) := by
  have h1 := sat64_read hs
  have hb : m ⊨ (b ↦₆₄ y) ∗ ((a ↦₆₄ x) ∗ F) := Satisfies.of_eq hs (by ac_rfl)
  have h2 := sat64_read hb
  have w1 := sat64_write hs x'
  have w1' : m.write64 a x' ⊨ (b ↦₆₄ y) ∗ ((a ↦₆₄ x') ∗ F) := Satisfies.of_eq w1 (by ac_rfl)
  have w2 := sat64_write w1' y'
  exact ⟨h1.2.2, h2.2.2, Satisfies.of_eq w2 (by ac_rfl)⟩

end AesGcmCtFw
end

section
/-! # Memory facts of the two dispatch functions: the round count, the capability word, the 32 bytes
pushed on the stack -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtArmv8

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk)

/-- The four cells of the stack frame the function pushes, below the entry stack pointer `sp`. -/
def Cells (sp a b d e : BitVec 64) : SepProp :=
  ((sp - 32#64) ↦₆₄ a) ∗ ((sp - 24#64) ↦₆₄ b) ∗ ((sp - 16#64) ↦₆₄ d) ∗ ((sp - 8#64) ↦₆₄ e)

theorem cells_frame (sp a b d e : BitVec 64) : Cells sp a b d e ⊢ stackFrameAt sp 32 := by
  intro h hh
  rw [frame32]
  exact SepProp.holds_sepExists_iff.mpr ⟨a, SepProp.holds_sepExists_iff.mpr ⟨b,
    SepProp.holds_sepExists_iff.mpr ⟨d, SepProp.holds_sepExists_iff.mpr ⟨e, hh⟩⟩⟩⟩

theorem cells_read {m : Memory} {sp a b d e : BitVec 64} {F : SepProp}
    (h : m ⊨ Cells sp a b d e ∗ F) :
    (m.read64 (sp - 32#64) = a ∧ m.canRead (sp - 32#64) 8 = true) ∧
    (m.read64 (sp - 24#64) = b ∧ m.canRead (sp - 24#64) 8 = true) ∧
    (m.read64 (sp - 16#64) = d ∧ m.canRead (sp - 16#64) 8 = true) := by
  unfold Cells at h
  have d0 := sat64_read (show m ⊨ ((sp - 32#64) ↦₆₄ a) ∗ (((sp - 24#64) ↦₆₄ b) ∗
    ((sp - 16#64) ↦₆₄ d) ∗ ((sp - 8#64) ↦₆₄ e) ∗ F) from Satisfies.of_eq h (by ac_rfl))
  have d1 := sat64_read (show m ⊨ ((sp - 24#64) ↦₆₄ b) ∗ (((sp - 32#64) ↦₆₄ a) ∗
    ((sp - 16#64) ↦₆₄ d) ∗ ((sp - 8#64) ↦₆₄ e) ∗ F) from Satisfies.of_eq h (by ac_rfl))
  have d2 := sat64_read (show m ⊨ ((sp - 16#64) ↦₆₄ d) ∗ (((sp - 32#64) ↦₆₄ a) ∗
    ((sp - 24#64) ↦₆₄ b) ∗ ((sp - 8#64) ↦₆₄ e) ∗ F) from Satisfies.of_eq h (by ac_rfl))
  exact ⟨⟨d0.1, d0.2.1⟩, ⟨d1.1, d1.2.1⟩, ⟨d2.1, d2.2.1⟩⟩

/-! ## The round count -/

theorem bytes4_word (l : List (BitVec 8)) (hl : l.length = 4) :
    ∃ w : BitVec 32, l = leBytes 4 w ∧ uAt 4 l 0 = w.toNat := by
  match l, hl with
  | [b0, b1, b2, b3], _ =>
    refine ⟨b3 ++ b2 ++ b1 ++ b0, ?_, ?_⟩
    · have : ∀ w : BitVec 32, leBytes 4 w =
          [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8] :=
        fun _ => rfl
      rw [this]
      simp only [List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
        interval_cases i <;> simp
    · simp only [uAt, List.range, List.range.loop, List.foldr_cons, List.foldr_nil,
        Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ]
      have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
      simp only [BitVec.toNat_append]
      rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega), ← Nat.shiftLeft_add_eq_or_of_lt (by omega),
        ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
      simp only [Nat.shiftLeft_eq]
      omega

/-- A load of the round count of an `AES_KEY` at `a + 240`. -/
theorem rounds_read {m : Memory} {a : BitVec 64} {ks : List (BitVec 8)} (h : Readable m a ks)
    (hk : KsOk ks) :
    m.canRead (a + 240#64) 4 = true ∧ ∃ w : BitVec 32, m.read32 (a + 240#64) = w ∧
      w.toNat = roundsOf ks := by
  have hl : ks.length = 244 := hk.1
  obtain ⟨w, e, u⟩ := bytes4_word ((ks.drop 240).take 4) (by simp [hl])
  refine ⟨canRead_slice h 240 4 (by omega), w, read32_word h 240 w (by omega) e, ?_⟩
  rw [← u]
  refine uAt_congr 4 _ _ _ _ (fun k hk => ?_) |>.symm
  simp only [List.getD_eq_getElem?_getD, Nat.zero_add, List.getElem?_take, if_pos hk,
    List.getElem?_drop]

/-! ## The capability word -/

/-- Where the code reads `OPENSSL_armcap_P` from: its own address when the GOT access is direct,
else the address `ca` in the GOT slot. -/
def capAddr (pl : Placement) (ca : BitVec 64) : BitVec 64 :=
  if gotDirect pl (armcapSites.headD 0) then pl.ρ "OPENSSL_armcap_P" else ca

theorem cap_read {m : Memory} {pl : Placement} {ca : BitVec 64} {cap : BitVec 32} {R : SepProp}
    (h : m ⊨ armcapRes pl ca cap ∗ R) :
    (m.canRead (capAddr pl ca) 4 = true ∧ m.read32 (capAddr pl ca) = cap) ∧
    (gotDirect pl (armcapSites.headD 0) = false →
      m.canRead (pl.ρ "OPENSSL_armcap_P") 8 = true ∧
        m.read64 (pl.ρ "OPENSSL_armcap_P") = ca) := by
  have e0 : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x => BitVec.add_zero x
  have rd32 : ∀ a : BitVec 64, Readable m a (leBytes 4 cap) →
      m.canRead a 4 = true ∧ m.read32 a = cap := by
    intro a hr
    have c := canRead_slice hr 0 4 (by simp [leBytes])
    have r := read32_word hr 0 cap (by simp [leBytes]) (by
      rw [List.drop_zero, List.take_of_length_le (by simp [leBytes])])
    rw [e0] at c r
    exact ⟨c, r⟩
  unfold armcapRes at h
  unfold capAddr
  cases hd : gotDirect pl (armcapSites.headD 0)
  · rw [hd] at h
    simp only [Bool.false_eq_true, if_false] at h ⊢
    rw [sepConj_assoc] at h
    have h1 := readable_of_ro h
    have h2 : m ⊨ (ca ↦ᵣ leBytes 4 cap) ∗
        ((pl.ρ "OPENSSL_armcap_P" ↦ᵣ bytesLE 8 ca) ∗ R) := Satisfies.of_eq h (by ac_rfl)
    refine ⟨rd32 ca (readable_of_ro h2), fun _ => ?_⟩
    have c := canRead_slice h1 0 8 (by simp [bytesLE])
    have r := read64_word h1 0 ca (by simp [bytesLE]) (by
      rw [List.drop_zero, List.take_of_length_le (by simp [bytesLE])]; rfl)
    rw [e0] at c r
    exact ⟨c, r⟩
  · rw [hd] at h
    simp only [if_true] at h ⊢
    exact ⟨rd32 _ (readable_of_ro h), fun x => absurd x (by simp)⟩

end AesGcmCtArmv8
end

section
/-! # Two runs in lock step: the rules behind every constant-time proof of this mission

`Leakage.ObsEquiv prog arity stop₁ stop₂ s₁ s₂` says the runs from `s₁` and `s₂` reveal the same
observations and stop together. It is proved backwards, one step of both runs at a time:

* `oe_stop`: both runs have stopped;
* `oe_exec`: both runs fetch the same instruction at the same `pc`, it reveals the same values in
  both (`leakedValues`), and the successors are again observationally equivalent;
* `oe_hook`: both runs enter the same hooked function with the same revealed arguments, and the
  hook's results are observationally equivalent;
* `ct_of_rel`: a lemma of the shape "for every pair of related entry states and every continuation
  that is fine on related return states, the pair is fine" gives `ct_subroutine_ok`.

Stop conditions only need to agree on states with equal `pc`, `sp` and status (`StopCompat`);
`SubroutineStop a₁`, `SubroutineStop a₂` do when `a₁`, `a₂` agree on `lr` and `sp`
(`stopCompat_sub`). Loops are plain induction over the iteration index, and a call to a function of
the library is the callee's relational lemma applied with the caller's continuation. -/

set_option autoImplicit false

namespace AesGcmCtFw

open Arm64 Leakage

export AesGcmDebianCt (StopCompat)

/-! ## Determinism of a step -/

theorem externAt_none_of_fetch {p : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : p.fetchMem m pc = some i) : p.externAt? pc = none := by
  unfold Program.fetchMem at h
  cases hx : p.externAt? pc with
  | none => rfl
  | some f => simp [hx] at h

theorem step_exec_eq {p : Program} {s s' : State} {i : Instr}
    (hf : p.fetchMem s.mem s.pc = some i) (hs : Step p s s') : s' = p.evalInst i s := by
  cases hs with
  | exec _ h_fetch => rw [hf] at h_fetch; cases h_fetch; rfl
  | halt_unmapped _ h_fetch => rw [hf] at h_fetch; cases h_fetch
  | externHook _ h_ext => rw [externAt_none_of_fetch hf] at h_ext; cases h_ext
  | extern_fault _ h_ext => rw [externAt_none_of_fetch hf] at h_ext; cases h_ext

/-! ## The observation of one step -/

theorem hookName_none {p : Program} {pc : BitVec 64} (h : p.externAt? pc = none) :
    hookName? p pc = none := by
  unfold Program.externAt? Program.hookAtOff? at h
  rw [Option.or_eq_none_iff] at h
  obtain ⟨h1, h2⟩ := h
  rw [List.findSome?_eq_none_iff] at h1 h2
  unfold hookName?
  rw [Option.or_eq_none_iff, List.findSome?_eq_none_iff, List.findSome?_eq_none_iff]
  constructor
  · rintro ⟨n, o⟩ hx
    have := h1 ⟨n, o⟩ hx
    by_cases ho : o = (pc - p.base).toNat <;> simp_all
  · rintro ⟨n, o⟩ hx
    have := h2 ⟨n, o⟩ hx
    by_cases ho : o = (pc - p.base).toNat <;> simp_all

theorem stepObs_exec {p : Program} {ar : String → Nat} {s : State} {i : Instr}
    (hf : p.fetchMem s.mem s.pc = some i) : stepObs p ar s = (s.pc, leakedValues i s) := by
  unfold stepObs
  rw [hookName_none (externAt_none_of_fetch hf), hf]

/-! ## Stop conditions -/

/-! ## Observational equivalence, backwards -/

section rules
variable {p : Program} {ar : String → Nat} {stop₁ stop₂ : State → Prop}


/-- One step of the simulation: the stops agree, the observations agree, and each step of the
first run is matched by a step of the second to states again included. -/
theorem obsIncluded_of_step {s₁ s₂ : State} (hstop : stop₁ s₁ ↔ stop₂ s₂)
    (hobs : stepObs p ar s₁ = stepObs p ar s₂)
    (hstep : ∀ s₁', Step p s₁ s₁' → ∃ s₂', Step p s₂ s₂' ∧ ObsIncluded p ar stop₁ stop₂ s₁' s₂') :
    ObsIncluded p ar stop₁ stop₂ s₁ s₂ := by
  intro t f₁ hr
  cases hr with
  | refl => exact ⟨s₂, ObsUntil.refl s₂, hstop⟩
  | @step _ s₁' _ t' hc hs hrest =>
    obtain ⟨s₂', hs₂, hinc⟩ := hstep s₁' hs
    obtain ⟨f₂, hr₂, hiff⟩ := hinc t' f₁ hrest
    refine ⟨f₂, ?_, hiff⟩
    rw [hobs]
    exact ObsUntil.step (fun h => hc (hstop.mpr h)) hs₂ hr₂

/-- Both runs execute instruction `i`, fetched at the same `pc`, revealing the same values. -/
theorem oe_exec (hc : StopCompat stop₁ stop₂) {s₁ s₂ : State} {i : Instr}
    (hpc : s₁.pc = s₂.pc) (hsp : s₁.sp = s₂.sp)
    (hr1 : s₁.status = .Running) (hr2 : s₂.status = .Running)
    (hf1 : p.fetchMem s₁.mem s₁.pc = some i) (hf2 : p.fetchMem s₂.mem s₂.pc = some i)
    (hl : leakedValues i s₁ = leakedValues i s₂)
    (h : ObsEquiv p ar stop₁ stop₂ (p.evalInst i s₁) (p.evalInst i s₂)) :
    ObsEquiv p ar stop₁ stop₂ s₁ s₂ := by
  have hstop := hc s₁ s₂ hpc hsp (hr1.trans hr2.symm)
  have hobs : stepObs p ar s₁ = stepObs p ar s₂ := by
    rw [stepObs_exec hf1, stepObs_exec hf2, hpc, hl]
  refine ⟨obsIncluded_of_step hstop hobs ?_, obsIncluded_of_step hstop.symm hobs.symm ?_⟩
  · intro s₁' hs
    rw [step_exec_eq hf1 hs]
    exact ⟨_, Step.exec hr2 hf2, h.1⟩
  · intro s₂' hs
    rw [step_exec_eq hf2 hs]
    exact ⟨_, Step.exec hr1 hf1, h.2⟩

end rules

/-! ## Observation sequences compose -/

/-! ## From a relational lemma to `ct_subroutine_ok` -/

end AesGcmCtFw
end

section
/-! # Contracts, calls and hooks on two runs

The mission's judgment is `ctCallOk` / `ctPublicCallOk` (bundle `AesGcmDebianCt_Calls`).

**Proving one**: `publicCallOk_intro name off` / `callOk_intro` leave `CallCT` at the address
`pl.base + off`, with `EnvOk`; then `intro stop₁ stop₂ hc c₁ c₂ x₁ x₂ F₁ F₂ he ha hpub hp₁ hp₂ hk`,
rewrite each state as `mkS …` (`mkS_self`) and step both runs (`rstep`, `rstepS`, `rstepC`,
`oe_chain`); at the return use `ret_of` and `hk`.

**Using one** (a call site): `call_of h name off` turns the callee's published theorem into `CallCT`
at its offset; `rstep` the `bl` (or `b`, a tail call) with `fetch_bl` / `fetch_b`, and apply the
`CallCT` with the caller's frames: its continuation receives `Ret` and the callee's post.

**`memcpy` / `memset`**: `oe_extern` runs both states through the hook, which reveals only its
three arguments. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj Leakage AesGcmDebianCt VerifiedLibraries.Musl
open AesGcmDebian (MemcpyOk MemsetOk)

/-! ## Contracts -/

theorem symbol_mem {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmCtText.symbols = some off) :
    name ∈ opensslDebianAesGcmCtText.symbols.map Prod.fst := by
  unfold lookup at h
  cases e : opensslDebianAesGcmCtText.symbols.find? (fun p => p.1 == name) with
  | none =>
    first
    | (simp [e] at h; done)
    | exact absurd h (by simp_all)
  | some p =>
    have h1 := List.mem_of_find?_eq_some e
    have h2 := List.find?_some e
    exact List.mem_map.mpr ⟨p, h1, by simpa using h2⟩

/-- A published contract, as `CallCT` at the function's offset in the text block. -/
theorem call_of {α : Type} {name : String} {n : Nat} {pre : Placement → α → State → SepProp}
    {Pub : α → α → Prop} {Post : Placement → CallPost α} (h : ctCallOk name n pre Pub Post)
    (off : Nat) (hsym : lookup name opensslDebianAesGcmCtText.symbols = some off)
    {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex) :
    CallCT pl ex (pl.base + BitVec.ofNat 64 off) n pre Pub (Post pl) := by
  have := h.2 pl ex hE
  rwa [show lib.fnAddr pl name = pl.base + BitVec.ofNat 64 off from fnAddr_of hsym] at this

/-- To prove an internal contract: prove `CallCT` at the function's offset. -/
theorem callOk_intro {α : Type} {name : String} {n : Nat} {pre : Placement → α → State → SepProp}
    {Pub : α → α → Prop} {Post : Placement → CallPost α} (off : Nat)
    (hsym : lookup name opensslDebianAesGcmCtText.symbols = some off)
    (h : ∀ pl ex, EnvOk pl ex →
      CallCT pl ex (pl.base + BitVec.ofNat 64 off) n pre Pub (Post pl)) :
    ctCallOk name n pre Pub Post := by
  refine ⟨symbol_mem hsym, fun pl ex hE => ?_⟩
  rw [show lib.fnAddr pl name = pl.base + BitVec.ofNat 64 off from fnAddr_of hsym]
  exact h pl ex hE

/-- To prove an exported function's contract. -/
theorem publicCallOk_intro {α : Type} {name : String} {n : Nat}
    {pre : Placement → α → State → SepProp} {Pub : α → α → Prop} {Post : Placement → CallPost α}
    (off : Nat) (hx : name ∈ lib.exports)
    (hsym : lookup name opensslDebianAesGcmCtText.symbols = some off)
    (h : ∀ pl ex, EnvOk pl ex →
      CallCT pl ex (pl.base + BitVec.ofNat 64 off) n pre Pub (Post pl)) :
    ctPublicCallOk name n pre Pub Post :=
  ⟨hx, callOk_intro off hsym h⟩

/-! ## Stepping both runs -/

section step
variable {pl : Placement} {ex : String → Option (State → State)} {stop₁ stop₂ : State → Prop}

/-- Both runs execute instruction `i` at the same `pc`, revealing the same values. -/
theorem rstep (hc : StopCompat stop₁ stop₂) {s1 s2 : State} {pc sp : BitVec 64}
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} {i : Instr}
    (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (hf1 : (P pl ex).fetchMem m1 pc = some i) (hf2 : (P pl ex).fetchMem m2 pc = some i)
    (hl : leakedValues i (mkS s1 pc r1 sp ps1 m1 v1) = leakedValues i (mkS s2 pc r2 sp ps2 m2 v2))
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (execInstWithSvc (evalSvc (P pl ex).svc) i (mkS s1 pc r1 sp ps1 m1 v1))
      (execInstWithSvc (evalSvc (P pl ex).svc) i (mkS s2 pc r2 sp ps2 m2 v2))) :
    ObsEquiv (P pl ex) arity stop₁ stop₂ (mkS s1 pc r1 sp ps1 m1 v1) (mkS s2 pc r2 sp ps2 m2 v2) :=
  oe_exec (i := i) hc rfl rfl h1 h2 hf1 hf2 hl h

/-! ## Hooked external functions -/

end step

end AesGcmCtFw
end

section
/-! `armv8_aes_gcm_encrypt`: text offsets `0xfb24`–`0xfd2c`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

def w_armv8_aes_gcm_encrypt : List (BitVec 32) := [0xd503245f#32, 0xaa0303e6#32, 0xd503233f#32, 0xa9be7bfd#32, 0xaa0103e7#32, 0x910003fd#32,
  0xaa0503e3#32, 0xb940f0c1#32, 0xf9000bf3#32, 0x927cec53#32, 0x7100303f#32, 0x54000620#32,
  0x7100383f#32, 0x54000320#32, 0x7100283f#32, 0x54000121#32, 0x90000002#32, 0xf9400042#32,
  0xd37df261#32, 0xaa0603e5#32, 0xb9400042#32, 0x36600ba2#32, 0xaa0703e2#32, 0x94000000#32,
  0xaa1303e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd50323bf#32, 0xd2800001#32, 0xd2800002#32,
  0xd2800003#32, 0xd2800004#32, 0xd2800005#32, 0xd2800006#32, 0xd2800007#32, 0xd2800010#32,
  0xd2800011#32, 0xd65f03c0#32, 0x90000002#32, 0xf9400042#32, 0xd37df261#32, 0xaa0603e5#32,
  0xb9400042#32, 0x366006e2#32, 0xaa0703e2#32, 0x94000000#32, 0xaa1303e0#32, 0xf9400bf3#32,
  0xa8c27bfd#32, 0xd50323bf#32, 0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32,
  0xd2800005#32, 0xd2800006#32, 0xd2800007#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32,
  0x90000002#32, 0xf9400042#32, 0xd37df261#32, 0xaa0603e5#32, 0xb9400042#32, 0x36600222#32,
  0xaa0703e2#32, 0x94000000#32, 0xaa1303e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd50323bf#32,
  0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32, 0xd2800005#32, 0xd2800006#32,
  0xd2800007#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32, 0xaa0703e2#32, 0x94000000#32,
  0xaa1303e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd50323bf#32, 0xd2800001#32, 0xd2800002#32,
  0xd2800003#32, 0xd2800004#32, 0xd2800005#32, 0xd2800006#32, 0xd2800007#32, 0xd2800010#32,
  0xd2800011#32, 0xd65f03c0#32, 0xaa0703e2#32, 0x94000000#32, 0xaa1303e0#32, 0xf9400bf3#32,
  0xa8c27bfd#32, 0xd50323bf#32, 0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32,
  0xd2800005#32, 0xd2800006#32, 0xd2800007#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32,
  0xaa0703e2#32, 0x94000000#32, 0xaa1303e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd50323bf#32,
  0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32, 0xd2800005#32, 0xd2800006#32,
  0xd2800007#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32]

theorem s_armv8_aes_gcm_encrypt : Slice 0xfb24 w_armv8_aes_gcm_encrypt := by unfold Slice w_armv8_aes_gcm_encrypt; decide +kernel

end AesGcmCtFw
end

section
/-! # `armv8_aes_gcm_encrypt` and `armv8_aes_gcm_decrypt` on two runs: prologue, switch on the round
count, GOT load of the capability word, call of an `unroll8_eor3` kernel through its contract,
epilogue -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtArmv8

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk)

/-- The words of either function. -/
abbrev W : List (BitVec 32) := w_armv8_aes_gcm_encrypt

theorem sl_dec : Slice 0xfd2c W := by unfold Slice W w_armv8_aes_gcm_encrypt; decide +kernel

/-- The text offsets of the two functions. -/
def IsF (F : Nat) : Prop := F = 0xfb24 ∨ F = 0xfd2c

theorem sl {F : Nat} (h : IsF F) : Slice F W := by
  rcases h with rfl | rfl
  · exact s_armv8_aes_gcm_encrypt
  · exact sl_dec

/-- Instruction indices that carry a relocation. -/
def relIdx : List Nat := [16, 17, 23, 38, 39, 45, 60, 61, 67, 83, 99, 115]

theorem reloc_free_enc : ∀ i < 130, i ∉ relIdx → T.relocAt? (0xfb24 + 4 * i) = none := by
  decide +kernel
theorem reloc_free_dec : ∀ i < 130, i ∉ relIdx → T.relocAt? (0xfd2c + 4 * i) = none := by
  decide +kernel

/-- Fetch of the unrelocated instruction `i` of either function, at text offset `off`. -/
theorem fe {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {F : Nat}
    (hF : IsF F) (i off : Nat) {w : BitVec 32} {ins : Instr} (hw : W[i]? = some w)
    (hoff : off = F + 4 * i) (hr : i ∉ relIdx) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  have hi : i < 130 := (List.getElem?_eq_some_iff.mp hw).1
  refine fetch_slice hP hCL (sl hF) i off hw ⟨hoff, ?_, ?_⟩ ?_ hd
  · rcases hF with rfl | rfl <;> omega
  · rcases hF with rfl | rfl <;> omega
  · rw [hoff]
    rcases hF with rfl | rfl
    exacts [reloc_free_enc i hi hr, reloc_free_dec i hi hr]

/-- The relocations of the case of the switch at instruction `j`, calling `sym` at text offset
`tgt`: the GOT load of `OPENSSL_armcap_P` at `o` and the `bl` at `o + 28`. -/
structure Site (o tgt : Nat) (sym : String) : Prop where
  ga : ∃ r1 r2, T.relocAt? o = some r1 ∧ T.relocAt? (o + 4) = some r2 ∧
    r1.sym = "OPENSSL_armcap_P" ∧ r1.addend = 0
  gp : T.gotPairAt o = true
  w1 : T.wordAt o = 0x90000002#32
  w2 : T.wordAt (o + 4) = 0xf9400042#32
  site : o ∈ armcapSites
  bl : T.relocAt? (o + 28) = some { off := o + 28, kind := .call26, sym := sym }
  b2b : T.b2bNext? { off := o + 28, kind := .call26, sym := sym } = none
  blw : T.wordAt (o + 28) = 0x94000000#32
  lk : lookup sym T.symbols = some tgt

theorem arm_lookup : lookup "OPENSSL_armcap_P" T.symbols = none := by decide +kernel

/-! ## The GOT load on two runs -/

theorem oe_got {pl : Placement} {ex : String → Option (State → State)}
    {stop₁ stop₂ : State → Prop} (hc : StopCompat stop₁ stop₂) (hE : EnvOk pl ex)
    {o tgt : Nat} {sym : String} (hS : Site o tgt sym) {s1 s2 : State} {sp : BitVec 64}
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} {ca : BitVec 64} (h1 : s1.status = .Running)
    (h2 : s2.status = .Running) (hC1 : (P pl ex).CodeLoaded m1) (hC2 : (P pl ex).CodeLoaded m2)
    (q1 : gotDirect pl (armcapSites.headD 0) = false →
      m1.canRead (pl.ρ "OPENSSL_armcap_P") 8 = true ∧
        m1.read64 (pl.ρ "OPENSSL_armcap_P") = ca)
    (q2 : gotDirect pl (armcapSites.headD 0) = false →
      m2.canRead (pl.ρ "OPENSSL_armcap_P") 8 = true ∧
        m2.read64 (pl.ρ "OPENSSL_armcap_P") = ca)
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (pl.base + BitVec.ofNat 64 (o + 8)) (upd r1 2#5 (capAddr pl ca)) sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 (o + 8)) (upd r2 2#5 (capAddr pl ca)) sp ps2 m2 v2)) :
    ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (pl.base + BitVec.ofNat 64 o) r1 sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 o) r2 sp ps2 m2 v2) := by
  have hP := placeable hE
  obtain ⟨e1, e2, g1, g2, gs, ga⟩ := hS.ga
  have tg : T.target pl e1 = pl.ρ "OPENSSL_armcap_P" := target_extern gs ga arm_lookup
  have G1 := got_site (ex := ex) hP hC1 g1 g2 hS.gp (n := 2#5) hS.w1 hS.w2 (by decide)
  have G2 := got_site (ex := ex) hP hC2 g1 g2 hS.gp (n := 2#5) hS.w1 hS.w2 (by decide)
  obtain ⟨hn, a1, b1, c1, d1⟩ := G1
  obtain ⟨-, a2, b2, c2, d2⟩ := G2
  have hu : gotDirect pl o = gotDirect pl (armcapSites.headD 0) := armcapUniform hE o hS.site
  have pg : ∀ x : BitVec 64, x + (pageOf (pl.ρ "OPENSSL_armcap_P") - x) =
      pageOf (pl.ρ "OPENSSL_armcap_P") := fun x => add_sub_self' _ _
  cases hd : gotDirect pl (armcapSites.headD 0)
  · have hd' : gotDirect pl o = false := hu.trans hd
    simp only [gotDirect, Bool.or_eq_false_iff] at hd'
    obtain ⟨x1, x2⟩ := hd'
    have Q1 := q1 hd
    have Q2 := q2 hd
    have ca' : capAddr pl ca = ca := by unfold capAddr; rw [hd]; rfl
    refine rstep hc h1 h2 (b1 x1) (b2 x1) rfl ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, ex_adr _ _ _ _ _ _ _ _ _ _ hn]
    simp only [if_true, tg, pg]
    have A : pageOf (pl.ρ "OPENSSL_armcap_P") + (pl.ρ "OPENSSL_armcap_P" &&& 0xfff#64) =
        pl.ρ "OPENSSL_armcap_P" := pageOf_add_lo _
    have f1 := d1 x1 x2
    have f2 := d2 x1 x2
    rw [tg] at f1 f2
    rw [pc4] at ⊢
    refine rstep hc h1 h2 f1 f2 (by simp [leakedValues, evalAddrMode, mkS, upd, State.readReg64,
      RegFile.read]) ?_
    rw [ex_ldr64_gpr _ _ hn hn _ (by rw [upd_same, A]; exact Q1.1),
      ex_ldr64_gpr _ _ hn hn _ (by rw [upd_same, A]; exact Q2.1)]
    simp only [upd_upd, upd_same, A, Q1.2, Q2.2]
    rw [ca'] at h
    rw [pc4]
    exact h
  · have hd' : gotDirect pl o = true := hu.trans hd
    have ca' : capAddr pl ca = pl.ρ "OPENSSL_armcap_P" := by unfold capAddr; rw [hd]; rfl
    rw [ca'] at h
    cases x1 : pl.relax o
    · have x2 : pl.relax (o + 4) = true := by simpa [gotDirect, x1] using hd'
      refine rstep hc h1 h2 (b1 x1) (b2 x1) rfl ?_
      rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, ex_adr _ _ _ _ _ _ _ _ _ _ hn]
      simp only [if_true, tg, pg]
      have f1 := c1 x1 x2
      have f2 := c2 x1 x2
      rw [tg] at f1 f2
      rw [pc4]
      refine rstep hc h1 h2 f1 f2 rfl ?_
      have A : pageOf (pl.ρ "OPENSSL_armcap_P") +
          ((pl.ρ "OPENSSL_armcap_P").extractLsb' 0 12).zeroExtend 64 =
          pl.ρ "OPENSSL_armcap_P" := page_add_lo _
      rw [ex_add_imm _ _ hn hn, ex_add_imm _ _ hn hn]
      simp only [upd_upd, upd_same, A]
      rw [pc4]
      exact h
    · obtain ⟨f1, f2⟩ := a1 x1
      obtain ⟨f3, f4⟩ := a2 x1
      refine rstep hc h1 h2 f1 f3 rfl ?_
      rw [ex_nop, ex_nop, pc4]
      refine rstep hc h1 h2 f2 f4 rfl ?_
      rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, ex_adr _ _ _ _ _ _ _ _ _ _ hn]
      simp only [Bool.false_eq_true, if_false, tg, add_sub_self']
      rw [pc4]
      exact h

/-! ## One case of the switch -/

theorem seg_words : ∀ j ∈ [16, 38, 60], ∀ k < 22, k ≠ 5 → W[j + k]? = W[16 + k]? := by decide

/-- The branch to the kernel without `EOR3` differs from case to case. -/
theorem seg_tbz : ∀ j ∈ [16, 38, 60], ∃ w off, W[j + 5]? = some w ∧
    decode w = some (.tbz .W32 false (.gpr 2#5) 12 off) := by
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact ⟨_, 0x174#64, rfl, by decide +kernel⟩
  · exact ⟨_, 0xdc#64, rfl, by decide +kernel⟩
  · exact ⟨_, 0x44#64, rfl, by decide +kernel⟩

theorem seg_free : ∀ j ∈ [16, 38, 60], ∀ k < 22, k ∉ [0, 1, 7] → j + k ∉ relIdx := by decide

theorem lsl3 (d n : BitVec 64) : evalBitfield .W64 .UBFM d n 61 60 = n <<< 3 := by
  simp [evalBitfield, show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide]

theorem and_mask_toNat (x : BitVec 64) :
    (x &&& 0xfffffffffffffff0#64).toNat = 16 * (x.toNat / 16) := by
  have e : x &&& 0xfffffffffffffff0#64 = (x >>> 4) <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp
  rw [e]
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := x.isLt; omega

/-- The relational contract of a kernel at text offset `tgt`. -/
abbrev KernelCall (pl : Placement) (ex : String → Option (State → State)) (tgt : Nat) : Prop :=
  CallCT pl ex (pl.base + BitVec.ofNat 64 tgt) 6 kernelPre kernelPub (kernelPost pl)

/-- `armv8GcmPost` with the value returned: `len` with its low four bits cleared, in each run. -/
abbrev LenPost (pl : Placement) : CallPost (BulkGhost × BitVec 64 × BitVec 32) :=
  fun x₁ x₂ c₁ c₂ F₁ F₂ f₁ f₂ =>
    armv8GcmPost pl x₁ x₂ c₁ c₂ F₁ F₂ f₁ f₂ ∧
      f₁.regs.regs 0#5 = c₁.regs.regs 2#5 &&& 0xfffffffffffffff0#64 ∧
      f₂.regs.regs 0#5 = c₂.regs.regs 2#5 &&& 0xfffffffffffffff0#64

/-- What holds in one run when it enters a case of the switch: the registers `r`, entered with
the registers `r0` and the stack pointer `sp`, and the memory `m`. -/
structure Mid (pl : Placement) (ex : String → Option (State → State))
    (x : BulkGhost × BitVec 64 × BitVec 32) (r0 r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (m : Memory) (F : SepProp) : Prop where
  x3 : r 3#5 = r0 5#5
  x4 : r 4#5 = r0 4#5
  x6 : r 6#5 = r0 3#5
  x7 : r 7#5 = r0 1#5
  x0 : r 0#5 = r0 0#5
  x19 : r 19#5 = r0 2#5 &&& 0xfffffffffffffff0#64
  kept : ∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → r k = r0 k
  code : (P pl ex).CodeLoaded m
  len : x.1.input.length = 16 * ((r0 2#5).toNat / 16)
  cap : CapOk x.2.2
  mem : ∃ e : BitVec 64, m ⊨ Cells sp (r0 29#5) (r0 30#5) (r0 19#5) e ∗
    (bulkMem (r0 0#5) (r0 1#5) (r0 5#5) (r0 4#5) (r0 3#5) x.1 ∗ armcapRes pl x.2.1 x.2.2 ∗
      stackFrameAt (sp - 32#64) 80 ∗ opensslDebianAesGcmCtLib.dataInit pl ∗ F)

theorem bulk_len {m : Memory} {inp out xiP ivP keyP : BitVec 64} {g : BulkGhost} {F : SepProp}
    (h : m ⊨ bulkMem inp out xiP ivP keyP g ∗ F) : g.input.length ≤ 2 ^ 36 := by
  obtain ⟨io, roK, roH, ks, x, o, xi, ht, ivb⟩ := g
  unfold bulkMem at h
  simp only [sepConj_assoc] at h
  rw [sat_pure_sep] at h
  exact h.1.2.2.1

theorem seg {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex)
    {F j tgt : Nat} {sym : String} (hF : IsF F) (hj : j ∈ [16, 38, 60])
    (hS : Site (F + 4 * j) tgt sym) (hK : KernelCall pl ex tgt)
    {stop1 stop2 : State → Prop} (hc : StopCompat stop1 stop2)
    {c1 c2 : State} {x1 x2 : BulkGhost × BitVec 64 × BitVec 32} {F1 F2 : SepProp}
    (hargs : ∀ k : BitVec 5, k.toNat < 6 → c1.regs.regs k = c2.regs.regs k)
    (hsp : c1.sp = c2.sp) (hal : (c1.sp &&& 0b1111#64) = 0#64)
    (hpub : armv8GcmPub x1 x2)
    (hk : ∀ f1 f2, Ret pl ex c1 f1 → Ret pl ex c2 f2 →
      LenPost pl x1 x2 c1 c2 F1 F2 f1 f2 → ObsEquiv (P pl ex) arity stop1 stop2 f1 f2)
    {s1 s2 : State} (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128}
    (M1 : Mid pl ex x1 c1.regs.regs r1 c1.sp m1 F1)
    (M2 : Mid pl ex x2 c2.regs.regs r2 c1.sp m2 F2) :
    ObsEquiv (P pl ex) arity stop1 stop2
      (mkS s1 (pl.base + BitVec.ofNat 64 (F + 4 * j)) r1 (c1.sp - 32#64) ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 (F + 4 * j)) r2 (c1.sp - 32#64) ps2 m2 v2) := by
  have hP := placeable hE
  obtain ⟨g1, ca1, cap1⟩ := x1
  obtain ⟨g2, ca2, cap2⟩ := x2
  have hpub' : g1.1 = g2.1 ∧ g1.2.1 = g2.2.1 ∧ g1.2.2.1 = g2.2.2.1 ∧ ca1 = ca2 ∧ cap1 = cap2 := by
    obtain ⟨_, _, _, _, _, _, _, _, _⟩ := g1
    obtain ⟨_, _, _, _, _, _, _, _, _⟩ := g2
    obtain ⟨a, b, c, _, d, e⟩ := hpub
    exact ⟨a, b, c, d, e⟩
  obtain ⟨pio, proK, proH, rfl, rfl⟩ := hpub'
  have a0 : c2.regs.regs 0#5 = c1.regs.regs 0#5 := (hargs 0#5 (by decide)).symm
  have a1 : c2.regs.regs 1#5 = c1.regs.regs 1#5 := (hargs 1#5 (by decide)).symm
  have a2 : c2.regs.regs 2#5 = c1.regs.regs 2#5 := (hargs 2#5 (by decide)).symm
  have a3 : c2.regs.regs 3#5 = c1.regs.regs 3#5 := (hargs 3#5 (by decide)).symm
  have a4 : c2.regs.regs 4#5 = c1.regs.regs 4#5 := (hargs 4#5 (by decide)).symm
  have a5 : c2.regs.regs 5#5 = c1.regs.regs 5#5 := (hargs 5#5 (by decide)).symm
  have C1 := M1.code
  have C2 := M2.code
  obtain ⟨e1, hm1⟩ := M1.mem
  obtain ⟨e2, hm2⟩ := M2.mem
  have capsat : ∀ (m : Memory) (a b d e : BitVec 64) (B R : SepProp),
      (m ⊨ Cells c1.sp a b d e ∗ (B ∗ armcapRes pl ca1 cap1 ∗ R)) →
      m ⊨ armcapRes pl ca1 cap1 ∗ (Cells c1.sp a b d e ∗ B ∗ R) :=
    fun m a b d e B R h => Satisfies.of_eq h (by ac_rfl)
  have K1 := cap_read (capsat _ _ _ _ _ _ _ hm1)
  have K2 := cap_read (capsat _ _ _ _ _ _ _ hm2)
  have fk : ∀ (m : Memory), (P pl ex).CodeLoaded m → ∀ (k off : Nat) {w : BitVec 32} {ins : Instr},
      k < 22 → k ∉ [0, 1, 5, 7] → off = F + 4 * j + 4 * k → W[16 + k]? = some w →
      decode w = some ins → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
    intro m hCL k off w ins hk22 hk' hoff hw hd
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk'
    exact fe hP hCL hF (j + k) off (by rw [seg_words j hj k hk22 hk'.2.2.1]; exact hw) (by omega)
      (seg_free j hj k hk22 (by simp [hk'])) hd
  have nx : ∀ (o n m : Nat), n + 4 = m →
      pl.base + BitVec.ofNat 64 (o + n) + 4#64 = pl.base + BitVec.ofNat 64 (o + m) :=
    fun o n m h => by rw [pc4, Nat.add_assoc, h]
  refine oe_got hc hE hS h1 h2 C1 C2 K1.2 K2.2 ?_
  generalize ho : F + 4 * j = o at hS fk ⊢
  -- lsl x1, x19, #3
  refine rstep hc h1 h2
    (fk m1 C1 2 (o + 8) (by omega) (by decide) (by omega) rfl
      (show decode _ = some (.bitfield .W64 .UBFM (.gpr 1#5) (.gpr 19#5) 61 60) by decide +kernel))
    (fk m2 C2 2 (o + 8) (by omega) (by decide) (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_bitfield .UBFM 1#5 19#5 (by decide) (by decide),
    ex_bitfield .UBFM 1#5 19#5 (by decide) (by decide), lsl3, lsl3, nx o 8 12 rfl]
  -- mov x5, x6
  refine rstep hc h1 h2
    (fk m1 C1 3 (o + 12) (by omega) (by decide) (by omega) rfl
      (show decode _ = some (.logicalShift .W64 .ORR (.gpr 5#5) .xzr (.gpr 6#5) .LSL 0) by
        decide +kernel))
    (fk m2 C2 3 (o + 12) (by omega) (by decide) (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_mov 5#5 6#5 (by decide) (by decide), ex_mov 5#5 6#5 (by decide) (by decide),
    nx o 12 16 rfl]
  -- ldr w2, [x2]
  have z : ∀ a : BitVec 64, a + 0#64 = a := fun a => BitVec.add_zero a
  refine rstep hc h1 h2
    (fk m1 C1 4 (o + 16) (by omega) (by decide) (by omega) rfl
      (show decode _ = some (.ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 2#5) 0#64)) by
        decide +kernel))
    (fk m2 C2 4 (o + 16) (by omega) (by decide) (by omega) rfl (by decide +kernel))
    (by simp [leakedValues, evalAddrMode, mkS, upd, State.readReg64, RegFile.read]) ?_
  rw [ex_ldrw 2#5 2#5 (by decide) (by decide) 0#64 (by simpa [upd_apply, z] using K1.1.1),
    ex_ldrw 2#5 2#5 (by decide) (by decide) 0#64 (by simpa [upd_apply, z] using K2.1.1),
    nx o 16 20 rfl]
  -- tbz w2, #12
  obtain ⟨wt, offt, hwt, hdt⟩ := seg_tbz j hj
  have ft : ∀ m : Memory, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m
      (pl.base + BitVec.ofNat 64 (o + 20)) = some (.tbz .W32 false (.gpr 2#5) 12 offt) :=
    fun m hCL => fe hP hCL hF (j + 5) _ hwt (by omega) (seg_free j hj 5 (by omega) (by decide)) hdt
  refine rstep hc h1 h2 (ft m1 C1) (ft m2 C2) rfl ?_
  have bit : ∀ x : BitVec 64, x = cap1.zeroExtend 64 → x.getLsbD 12 = true := by
    intro x hx
    rw [hx, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
    simp [M1.cap.2.2]
  rw [ex_tbz' 2#5 (by decide), ex_tbz' 2#5 (by decide),
    if_neg (by rw [bit _ (by simp [upd_apply, z, K1.1.2])]; simp),
    if_neg (by rw [bit _ (by simp [upd_apply, z, K2.1.2])]; simp), nx o 20 24 rfl]
  -- mov x2, x7
  refine rstep hc h1 h2
    (fk m1 C1 6 (o + 24) (by omega) (by decide) (by omega) rfl
      (show decode _ = some (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 7#5) .LSL 0) by
        decide +kernel))
    (fk m2 C2 6 (o + 24) (by omega) (by decide) (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_mov 2#5 7#5 (by decide) (by decide), ex_mov 2#5 7#5 (by decide) (by decide),
    nx o 24 28 rfl]
  -- bl kernel
  have htgt : T.target pl { off := o + 28, kind := .call26, sym := sym } =
      pl.base + BitVec.ofNat 64 tgt := target_symbol rfl rfl hS.lk
  have fb : ∀ m : Memory, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m
      (pl.base + BitVec.ofNat 64 (o + 28)) = some (.bl (T.target pl
        { off := o + 28, kind := .call26, sym := sym } - (pl.base + BitVec.ofNat 64 (o + 28)))) :=
    fun m h => fetch_bl hP h hS.bl rfl hS.b2b hS.blw
  refine rstep hc h1 h2 (fb _ C1) (fb _ C2) rfl ?_
  rw [ex_bl, ex_bl, htgt, add_sub_self', nx o 28 32 rfl]
  -- the kernel
  have len1 := M1.len
  have len2 := M2.len
  rw [a2] at len2
  have L1 : g1.input.length ≤ 2 ^ 36 := bulk_len (Satisfies.of_eq hm1
    (show _ = bulkMem (c1.regs.regs 0#5) (c1.regs.regs 1#5) (c1.regs.regs 5#5) (c1.regs.regs 4#5)
      (c1.regs.regs 3#5) g1 ∗ (Cells c1.sp (c1.regs.regs 29#5) (c1.regs.regs 30#5)
      (c1.regs.regs 19#5) e1 ∗ armcapRes pl ca1 cap1 ∗ stackFrameAt (c1.sp - 32#64) 80 ∗
      opensslDebianAesGcmCtLib.dataInit pl ∗ F1) by ac_rfl))
  have lg : g2.input.length = g1.input.length := len2.trans len1.symm
  have bits : ((c1.regs.regs 2#5 &&& 0xfffffffffffffff0#64) <<< 3).toNat =
      8 * g1.input.length := by
    have e : 16 * ((c1.regs.regs 2#5).toNat / 16) = g1.input.length := len1.symm
    rw [BitVec.toNat_shiftLeft, and_mask_toNat, e, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  have al' : (c1.sp - 32#64) &&& 0b1111#64 = 0#64 := al16_sub c1.sp 32 rfl (by decide) hal
  refine hK stop1 stop2 hc _ _ g1 g2
    (Cells c1.sp (c1.regs.regs 29#5) (c1.regs.regs 30#5) (c1.regs.regs 19#5) e1 ∗
      armcapRes pl ca1 cap1 ∗ F1)
    (Cells c1.sp (c2.regs.regs 29#5) (c2.regs.regs 30#5) (c2.regs.regs 19#5) e2 ∗
      armcapRes pl ca1 cap1 ∗ F2)
    ⟨rfl, rfl, h1, h2, C1, C2, rfl, al', rfl⟩ ?_ ?_ ?_ ?_ ?_
  · intro k hk6
    have : k = 0#5 ∨ k = 1#5 ∨ k = 2#5 ∨ k = 3#5 ∨ k = 4#5 ∨ k = 5#5 := by
      have : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨
        k.toNat = 5 := by omega
      rcases this with h | h | h | h | h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))))
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mkS, upd, M1.x0, M2.x0, M1.x19, M2.x19, M1.x7, M2.x7, M1.x3, M2.x3, M1.x4, M2.x4,
        M1.x6, M2.x6, a0, a1, a2, a3, a4, a5]
  · clear hk hK
    obtain ⟨_, _, _, _, _, _, _, _, _⟩ := g1
    obtain ⟨_, _, _, _, _, _, _, _, _⟩ := g2
    exact ⟨pio, proK, proH⟩
  · simp only [kernelPre]
    rw [region_frame _ 80 rfl (by omega) (by omega)]
    simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false, M1.x0, M1.x19,
      M1.x7, M1.x3, M1.x4, M1.x6, sepConj_assoc]
    rw [sat_pure_sep]
    exact ⟨bits, Satisfies.of_eq hm1 (by ac_rfl)⟩
  · simp only [kernelPre]
    rw [region_frame _ 80 rfl (by omega) (by omega)]
    simp only [mkS_sp, mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false, M2.x0, M2.x19,
      M2.x7, M2.x3, M2.x4, M2.x6, sepConj_assoc]
    rw [sat_pure_sep, lg, a2]
    exact ⟨bits, Satisfies.of_eq hm2 (by ac_rfl)⟩
  intro f1 f2 R1 R2 hpost
  obtain ⟨⟨y1, xi1, iv1, ly1, lxi1, liv1, P1⟩, ⟨y2, xi2, iv2, ly2, lxi2, liv2, P2⟩⟩ := hpost
  -- after the return
  simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false, M1.x0, M1.x7, M1.x3,
    M1.x4, M1.x6] at P1
  simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false, M2.x0, M2.x7, M2.x3,
    M2.x4, M2.x6] at P2
  rw [region_frame _ 80 rfl (by omega) (by omega)] at P1 P2
  simp only [mkS_sp] at P1 P2
  unfold Returns at P1 P2
  have D1 := cells_read (m := f1.mem) (sp := c1.sp) (a := c1.regs.regs 29#5)
    (b := c1.regs.regs 30#5) (d := c1.regs.regs 19#5) (e := e1)
    (F := (bulkBack (c1.regs.regs 0#5) (c1.regs.regs 1#5) (c1.regs.regs 5#5) (c1.regs.regs 4#5)
      (c1.regs.regs 3#5) y1 xi1 iv1 g1 ∗ stackFrameAt (c1.sp - 32#64) 80) ∗
      opensslDebianAesGcmCtLib.dataInit pl ∗ armcapRes pl ca1 cap1 ∗ F1)
    (Satisfies.of_eq P1 (by ac_rfl))
  have D2 := cells_read (m := f2.mem) (sp := c1.sp) (a := c2.regs.regs 29#5)
    (b := c2.regs.regs 30#5) (d := c2.regs.regs 19#5) (e := e2)
    (F := (bulkBack (c2.regs.regs 0#5) (c2.regs.regs 1#5) (c2.regs.regs 5#5) (c2.regs.regs 4#5)
      (c2.regs.regs 3#5) y2 xi2 iv2 g2 ∗ stackFrameAt (c1.sp - 32#64) 80) ∗
      opensslDebianAesGcmCtLib.dataInit pl ∗ armcapRes pl ca1 cap1 ∗ F2)
    (Satisfies.of_eq P2 (by ac_rfl))
  have g1r := R1.run
  have g2r := R2.run
  have G1 := R1.code
  have G2 := R2.code
  have p1 : f1.pc = pl.base + BitVec.ofNat 64 (o + 32) := by rw [R1.pc]; simp [mkS, upd]
  have p2 : f2.pc = pl.base + BitVec.ofNat 64 (o + 32) := by rw [R2.pc]; simp [mkS, upd]
  have q1 : f1.sp = c1.sp - 32#64 := R1.sp
  have q2 : f2.sp = c1.sp - 32#64 := R2.sp
  have kp1 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → f1.regs.regs k = r1 k := by
    intro k hk1 hk2
    have ne : ∀ i : BitVec 5, i.toNat < 19 ∨ 29 ≤ i.toNat → k ≠ i := fun i hi e => by
      subst e; omega
    rw [R1.kept k hk1 (by omega)]
    simp [mkS, upd, ne 30#5 (by decide), ne 2#5 (by decide), ne 5#5 (by decide),
      ne 1#5 (by decide)]
  have kp2 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → f2.regs.regs k = r2 k := by
    intro k hk1 hk2
    have ne : ∀ i : BitVec 5, i.toNat < 19 ∨ 29 ≤ i.toNat → k ≠ i := fun i hi e => by
      subst e; omega
    rw [R2.kept k hk1 (by omega)]
    simp [mkS, upd, ne 30#5 (by decide), ne 2#5 (by decide), ne 5#5 (by decide),
      ne 1#5 (by decide)]
  rw [← mkS_self f1, ← mkS_self f2, p1, p2, q1, q2]
  generalize f1.regs.regs = t1 at kp1 ⊢
  generalize f2.regs.regs = t2 at kp2 ⊢
  generalize f1.mem = n1 at P1 D1 G1 ⊢
  generalize f2.mem = n2 at P2 D2 G2 ⊢
  generalize f1.pstate = qs1
  generalize f2.pstate = qs2
  generalize f1.vregs.regs = w1
  generalize f2.vregs.regs = w2
  have e16 : c1.sp - 32#64 + 16#64 = c1.sp - 16#64 := by bv_omega
  have e8 : c1.sp - 32#64 + 8#64 = c1.sp - 24#64 := by bv_omega
  have e32 : c1.sp - 32#64 + 32#64 = c1.sp := by bv_omega
  -- mov x0, x19
  refine rstep hc g1r g2r
    (fk n1 G1 8 (o + 32) (by omega) (by decide) (by omega) rfl
      (show decode _ = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0) by
        decide +kernel))
    (fk n2 G2 8 (o + 32) (by omega) (by decide) (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_mov 0#5 19#5 (by decide) (by decide), ex_mov 0#5 19#5 (by decide) (by decide),
    nx o 32 36 rfl]
  -- ldr x19, [sp, #16]
  refine rstep hc g1r g2r
    (fk n1 G1 9 (o + 36) (by omega) (by decide) (by omega) rfl
      (show decode _ = some (.ldr .W64 .X64 false (.gpr 19#5) (.Offset .sp 16#64)) by
        decide +kernel))
    (fk n2 G2 9 (o + 36) (by omega) (by decide) (by omega) rfl (by decide +kernel))
    (by simp [leakedValues, evalAddrMode, mkS, State.readReg64]) ?_
  rw [ex_ldr64_sp 19#5 (by decide) _ al' (by rw [e16]; exact D1.2.2.2),
    ex_ldr64_sp 19#5 (by decide) _ al' (by rw [e16]; exact D2.2.2.2), e16, D1.2.2.1, D2.2.2.1,
    nx o 36 40 rfl]
  -- ldp x29, x30, [sp], #32
  refine rstep hc g1r g2r
    (fk n1 G1 10 (o + 40) (by omega) (by decide) (by omega) rfl
      (show decode _ = some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64)) by
        decide +kernel))
    (fk n2 G2 10 (o + 40) (by omega) (by decide) (by omega) rfl (by decide +kernel))
    (by simp [leakedValues, evalAddrMode, mkS, State.readReg64]) ?_
  rw [ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ al' D1.1.2 (by rw [e8]; exact D1.2.1.2),
    ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ al' D2.1.2 (by rw [e8]; exact D2.2.1.2),
    e8, e32, D1.1.1, D1.2.1.1, D2.1.1, D2.2.1.1, nx o 40 44 rfl]
  -- autiasp
  refine rstep hc g1r g2r
    (fk n1 G1 11 (o + 44) (by omega) (by decide) (by omega) rfl
      (show decode _ = some (.hint 0x1d#7) by decide +kernel))
    (fk n2 G2 11 (o + 44) (by omega) (by decide) (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_hint, ex_hint, nx o 44 48 rfl]
  -- zero the scratch registers
  refine rstep hc g1r g2r
    (fk n1 G1 12 (o + 48) (by omega) (by decide) (by omega) rfl
      (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0#16 0) by decide +kernel))
    (fk n2 G2 12 (o + 48) (by omega) (by decide) (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_movz64 1#5 (by decide), ex_movz64 1#5 (by decide), nx o 48 52 rfl]
  refine rstep hc g1r g2r
    (fk n1 G1 13 (o + 52) (by omega) (by decide) (by omega) rfl
      (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0) by decide +kernel))
    (fk n2 G2 13 (o + 52) (by omega) (by decide) (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_movz64 2#5 (by decide), ex_movz64 2#5 (by decide), nx o 52 56 rfl]
  refine rstep hc g1r g2r
    (fk n1 G1 14 (o + 56) (by omega) (by decide) (by omega) rfl
      (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 3#5) 0#16 0) by decide +kernel))
    (fk n2 G2 14 (o + 56) (by omega) (by decide) (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_movz64 3#5 (by decide), ex_movz64 3#5 (by decide), nx o 56 60 rfl]
  refine rstep hc g1r g2r
    (fk n1 G1 15 (o + 60) (by omega) (by decide) (by omega) rfl
      (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 4#5) 0#16 0) by decide +kernel))
    (fk n2 G2 15 (o + 60) (by omega) (by decide) (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_movz64 4#5 (by decide), ex_movz64 4#5 (by decide), nx o 60 64 rfl]
  refine rstep hc g1r g2r
    (fk n1 G1 16 (o + 64) (by omega) (by decide) (by omega) rfl
      (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 5#5) 0#16 0) by decide +kernel))
    (fk n2 G2 16 (o + 64) (by omega) (by decide) (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_movz64 5#5 (by decide), ex_movz64 5#5 (by decide), nx o 64 68 rfl]
  refine rstep hc g1r g2r
    (fk n1 G1 17 (o + 68) (by omega) (by decide) (by omega) rfl
      (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 6#5) 0#16 0) by decide +kernel))
    (fk n2 G2 17 (o + 68) (by omega) (by decide) (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_movz64 6#5 (by decide), ex_movz64 6#5 (by decide), nx o 68 72 rfl]
  refine rstep hc g1r g2r
    (fk n1 G1 18 (o + 72) (by omega) (by decide) (by omega) rfl
      (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 7#5) 0#16 0) by decide +kernel))
    (fk n2 G2 18 (o + 72) (by omega) (by decide) (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_movz64 7#5 (by decide), ex_movz64 7#5 (by decide), nx o 72 76 rfl]
  refine rstep hc g1r g2r
    (fk n1 G1 19 (o + 76) (by omega) (by decide) (by omega) rfl
      (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 16#5) 0#16 0) by decide +kernel))
    (fk n2 G2 19 (o + 76) (by omega) (by decide) (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_movz64 16#5 (by decide), ex_movz64 16#5 (by decide), nx o 76 80 rfl]
  refine rstep hc g1r g2r
    (fk n1 G1 20 (o + 80) (by omega) (by decide) (by omega) rfl
      (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 17#5) 0#16 0) by decide +kernel))
    (fk n2 G2 20 (o + 80) (by omega) (by decide) (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_movz64 17#5 (by decide), ex_movz64 17#5 (by decide), nx o 80 84 rfl]
  -- ret
  refine rstep hc g1r g2r
    (fk n1 G1 21 (o + 84) (by omega) (by decide) (by omega) rfl
      (show decode _ = some (.ret (.gpr 30#5)) by decide +kernel))
    (fk n2 G2 21 (o + 84) (by omega) (by decide) (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_ret, ex_ret]
  have kept : ∀ (r0 r t g : BitVec 5 → BitVec 64),
      (∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → r k = r0 k) →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → t k = r k) →
      (∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → g k = t k) → g 19#5 = r0 19#5 →
      g 29#5 = r0 29#5 → ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → g k = r0 k := by
    intro r0 r t g hr ht hg h19 h29 k hk1 hk2
    by_cases e19 : k = 19#5
    · subst e19; exact h19
    by_cases e29 : k = 29#5
    · subst e29; exact h29
    have n19 : k.toNat ≠ 19 := fun e => e19 (BitVec.eq_of_toNat_eq e)
    have n29 : k.toNat ≠ 29 := fun e => e29 (BitVec.eq_of_toNat_eq e)
    rw [hg k (by omega) (by omega), ht k (by omega) (by omega), hr k (by omega) (by omega)]
  have back : ∀ (n : Memory) (a b d e : BitVec 64) (B A F : SepProp),
      (n ⊨ (B ∗ stackFrameAt (c1.sp - 32#64) 80) ∗ opensslDebianAesGcmCtLib.dataInit pl ∗
        Cells c1.sp a b d e ∗ A ∗ F) →
      n ⊨ (B ∗ A ∗ stackFrameAt c1.sp 112) ∗ opensslDebianAesGcmCtLib.dataInit pl ∗ F := by
    intro n a b d e B A F h
    rw [frame_split c1.sp 32 80 112 rfl rfl (by omega) rfl (by omega),
      show BitVec.ofNat 64 32 = 32#64 from rfl]
    have h' : n ⊨ Cells c1.sp a b d e ∗ (B ∗ A ∗ stackFrameAt (c1.sp - 32#64) 80 ∗
        opensslDebianAesGcmCtLib.dataInit pl ∗ F) := Satisfies.of_eq h (by ac_rfl)
    exact Satisfies.of_eq (sat_sep_mono h' (cells_frame _ _ _ _ _)) (by ac_rfl)
  have t191 : t1 19#5 = c1.regs.regs 2#5 &&& 0xfffffffffffffff0#64 := by
    rw [kp1 19#5 (by decide) (by decide), M1.x19]
  have t192 : t2 19#5 = c1.regs.regs 2#5 &&& 0xfffffffffffffff0#64 := by
    rw [kp2 19#5 (by decide) (by decide), M2.x19, a2]
  refine hk _ _ ⟨?_, ?_, g1r, G1, ?_⟩ ⟨?_, ?_, g2r, G2, ?_⟩ ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [mkS, upd]
  · rfl
  · refine kept c1.regs.regs r1 t1 _ M1.kept kp1 (fun k hk1 hk2 => ?_) (by simp [mkS, upd])
      (by simp [mkS, upd])
    have ne : ∀ i : BitVec 5, i.toNat < 20 ∨ 29 ≤ i.toNat → k ≠ i := fun i hi e => by
      subst e; omega
    simp [mkS, upd, ne 0#5 (by decide), ne 1#5 (by decide), ne 2#5 (by decide),
      ne 3#5 (by decide), ne 4#5 (by decide), ne 5#5 (by decide), ne 6#5 (by decide),
      ne 7#5 (by decide), ne 16#5 (by decide), ne 17#5 (by decide), ne 19#5 (by decide),
      ne 29#5 (by decide), ne 30#5 (by decide)]
  · simp [mkS, upd]
  · exact hsp
  · refine kept c2.regs.regs r2 t2 _ M2.kept kp2 (fun k hk1 hk2 => ?_) (by simp [mkS, upd])
      (by simp [mkS, upd])
    have ne : ∀ i : BitVec 5, i.toNat < 20 ∨ 29 ≤ i.toNat → k ≠ i := fun i hi e => by
      subst e; omega
    simp [mkS, upd, ne 0#5 (by decide), ne 1#5 (by decide), ne 2#5 (by decide),
      ne 3#5 (by decide), ne 4#5 (by decide), ne 5#5 (by decide), ne 6#5 (by decide),
      ne 7#5 (by decide), ne 16#5 (by decide), ne 17#5 (by decide), ne 19#5 (by decide),
      ne 29#5 (by decide), ne 30#5 (by decide)]
  · simp [mkS, upd, t191, t192]
  · refine ⟨y1, xi1, iv1, ly1, lxi1, liv1, ?_⟩
    unfold Returns
    rw [region_frame c1 112 rfl (by omega) (by omega)]
    exact back _ _ _ _ _ _ _ _ P1
  · refine ⟨y2, xi2, iv2, ly2, lxi2, liv2, ?_⟩
    unfold Returns
    rw [region_frame c2 112 rfl (by omega) (by omega), ← hsp]
    exact back _ _ _ _ _ _ _ _ P2
  · simp [mkS, upd, t191]
  · have : t2 19#5 = c2.regs.regs 2#5 &&& 0xfffffffffffffff0#64 := by
      rw [kp2 19#5 (by decide) (by decide), M2.x19]
    simp [mkS, upd, this]

end AesGcmCtArmv8
end

section
/-! # The prologue, the switch and the two contracts, given the six kernel contracts -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtArmv8

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk)

theorem word_at {F : Nat} (hF : IsF F) (i o : Nat) {w : BitVec 32} (hw : W[i]? = some w)
    (ho : o = F + 4 * i) : T.wordAt o = w := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp hw
  rw [ho, wordAt_of_slice (sl hF) i hi, e]

theorem site_mk {F : Nat} (hF : IsF F) (j o tgt : Nat) (sym : String) (ho : o = F + 4 * j)
    (hw1 : W[j]? = some 0x90000002#32) (hw2 : W[j + 1]? = some 0xf9400042#32)
    (hw3 : W[j + 7]? = some 0x94000000#32)
    (h1 : T.relocAt? o = some { off := o, kind := .adrGotPage, sym := "OPENSSL_armcap_P" })
    (h2 : T.relocAt? (o + 4) = some { off := o + 4, kind := .ld64GotLo12Nc, sym := "OPENSSL_armcap_P" })
    (hs : o ∈ armcapSites)
    (hb : T.relocAt? (o + 28) = some { off := o + 28, kind := .call26, sym := sym })
    (hl : lookup sym T.symbols = some tgt) (ht : T.relocAt? tgt = none) : Site o tgt sym := by
  have w1 : T.wordAt o = 0x90000002#32 := word_at hF j o hw1 ho
  have w2 : T.wordAt (o + 4) = 0xf9400042#32 := word_at hF (j + 1) (o + 4) hw2 (by omega)
  refine ⟨⟨_, _, h1, h2, rfl, rfl⟩, ?_, w1, w2, hs, hb, ?_,
    word_at hF (j + 7) (o + 28) hw3 (by omega), hl⟩
  · unfold CodeBlock.gotPairAt
    rw [h1, h2]
    simp only [w1, w2]
    decide
  · unfold CodeBlock.b2bNext?
    simp only [hl]
    simp [ht]

theorem site_enc128 : Site 64356 31904 "unroll8_eor3_aes_gcm_enc_128_kernel" :=
  site_mk (F := 64292) (Or.inl rfl) 16 64356 31904 "unroll8_eor3_aes_gcm_enc_128_kernel" rfl rfl rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem site_enc256 : Site 64444 48352 "unroll8_eor3_aes_gcm_enc_256_kernel" :=
  site_mk (F := 64292) (Or.inl rfl) 38 64444 48352 "unroll8_eor3_aes_gcm_enc_256_kernel" rfl rfl rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem site_enc192 : Site 64532 39728 "unroll8_eor3_aes_gcm_enc_192_kernel" :=
  site_mk (F := 64292) (Or.inl rfl) 60 64532 39728 "unroll8_eor3_aes_gcm_enc_192_kernel" rfl rfl rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem site_dec128 : Site 64876 35808 "unroll8_eor3_aes_gcm_dec_128_kernel" :=
  site_mk (F := 64812) (Or.inr rfl) 16 64876 35808 "unroll8_eor3_aes_gcm_dec_128_kernel" rfl rfl rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem site_dec256 : Site 64964 53056 "unroll8_eor3_aes_gcm_dec_256_kernel" :=
  site_mk (F := 64812) (Or.inr rfl) 38 64964 53056 "unroll8_eor3_aes_gcm_dec_256_kernel" rfl rfl rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem site_dec192 : Site 65052 44032 "unroll8_eor3_aes_gcm_dec_192_kernel" :=
  site_mk (F := 64812) (Or.inr rfl) 60 65052 44032 "unroll8_eor3_aes_gcm_dec_192_kernel" rfl rfl rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- What one run needs from the entry memory: the stack writes of the prologue are possible, the
round count is readable, and the memory afterwards. -/
theorem side {pl : Placement} {c : State} {x : BulkGhost × BitVec 64 × BitVec 32} {F : SepProp}
    (hm : c.mem ⊨ armv8GcmPre pl x c ∗ opensslDebianAesGcmCtLib.dataInit pl ∗ F) (a b d : BitVec 64) :
    x.1.input.length = 16 * ((c.regs.regs 2#5).toNat / 16) ∧ CapOk x.2.2 ∧
    c.mem.canWrite (c.sp - 32#64) 8 = true ∧ c.mem.canWrite (c.sp - 24#64) 8 = true ∧
    let m1 := (c.mem.write64 (c.sp - 32#64) a).write64 (c.sp - 24#64) b
    m1.canWrite (c.sp - 16#64) 8 = true ∧
    (m1.canRead (c.regs.regs 3#5 + 240#64) 4 = true ∧
      (∃ w : BitVec 32, m1.read32 (c.regs.regs 3#5 + 240#64) = w ∧ w.toNat = roundsOf x.1.2.2.2.1 ∧
        (w = 10#32 ∨ w = 12#32 ∨ w = 14#32))) ∧
    ∃ e : BitVec 64, m1.write64 (c.sp - 16#64) d ⊨ Cells c.sp a b d e ∗
      (bulkMem (c.regs.regs 0#5) (c.regs.regs 1#5) (c.regs.regs 5#5) (c.regs.regs 4#5)
          (c.regs.regs 3#5) x.1 ∗ armcapRes pl x.2.1 x.2.2 ∗ stackFrameAt (c.sp - 32#64) 80 ∗
        opensslDebianAesGcmCtLib.dataInit pl ∗ F) := by
  obtain ⟨⟨io, roK, roH, ks, x, o, xi, ht, ivb⟩, ca, cap⟩ := x
  unfold armv8GcmPre at hm
  simp only [sepConj_assoc] at hm
  rw [sat_pure_sep] at hm
  obtain ⟨⟨hlen, hks, hcap⟩, hm⟩ := hm
  rw [region_frame c 112 rfl (by omega) (by omega),
    frame_split c.sp 32 80 112 rfl rfl (by omega) rfl (by omega), frame32,
    show BitVec.ofNat 64 32 = 32#64 from rfl] at hm
  simp only [sepConj_assoc] at hm
  have e0 : c.readReg64 .x0 = c.regs.regs 0#5 := rfl
  have e1 : c.readReg64 .x1 = c.regs.regs 1#5 := rfl
  have e2 : c.readReg64 .x2 = c.regs.regs 2#5 := rfl
  have e3 : c.readReg64 .x3 = c.regs.regs 3#5 := rfl
  have e4 : c.readReg64 .x4 = c.regs.regs 4#5 := rfl
  have e5 : c.readReg64 .x5 = c.regs.regs 5#5 := rfl
  rw [e0, e1, e3, e4, e5] at hm
  rw [e2] at hlen
  have hm2 : c.mem ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
      ((c.sp - 32#64) ↦₆₄ v0) ∗ ((c.sp - 24#64) ↦₆₄ v1) ∗ ((c.sp - 16#64) ↦₆₄ v2) ∗
      ((c.sp - 8#64) ↦₆₄ v3)) ∗
      (bulkMem (c.regs.regs 0#5) (c.regs.regs 1#5) (c.regs.regs 5#5) (c.regs.regs 4#5)
          (c.regs.regs 3#5) (io, roK, roH, ks, x, o, xi, ht, ivb) ∗ armcapRes pl ca cap ∗
        stackFrameAt (c.sp - 32#64) 80 ∗ opensslDebianAesGcmCtLib.dataInit pl ∗ F) :=
    Satisfies.of_eq hm (by ac_rfl)
  simp only [sepExists_sepConj, sat_sepExists] at hm2
  obtain ⟨v0, v1, v2, v3, hm2⟩ := hm2
  simp only [sepConj_assoc] at hm2
  have w := two_write hm2 a b
  refine ⟨hlen, hcap, w.1, w.2.1, ?_⟩
  intro m1
  have M1 : m1 ⊨ ((c.sp - 16#64) ↦₆₄ v2) ∗ (((c.sp - 32#64) ↦₆₄ a) ∗ ((c.sp - 24#64) ↦₆₄ b) ∗
      ((c.sp - 8#64) ↦₆₄ v3) ∗
      (bulkMem (c.regs.regs 0#5) (c.regs.regs 1#5) (c.regs.regs 5#5) (c.regs.regs 4#5)
          (c.regs.regs 3#5) (io, roK, roH, ks, x, o, xi, ht, ivb) ∗ armcapRes pl ca cap ∗
        stackFrameAt (c.sp - 32#64) 80 ∗ opensslDebianAesGcmCtLib.dataInit pl ∗ F)) :=
    Satisfies.of_eq w.2.2 (by ac_rfl)
  refine ⟨(sat64_read M1).2.2, ?_, v3, ?_⟩
  · have K : m1 ⊨ bytesIn roK (c.regs.regs 3#5) ks ∗
        (((c.sp - 16#64) ↦₆₄ v2) ∗ ((c.sp - 32#64) ↦₆₄ a) ∗ ((c.sp - 24#64) ↦₆₄ b) ∗
          ((c.sp - 8#64) ↦₆₄ v3) ∗
          (⌜ks.length = 244 ∧ x.length % 16 = 0 ∧ x.length ≤ 2 ^ 36 ∧
              NoSignedWrap (c.regs.regs 0#5) x.length ∧ o.length = x.length ∧ xi.length = 16 ∧
              ht.length = 192 ∧ ivb.length = 16⌝ ∗
            ioPre io (c.regs.regs 0#5) (c.regs.regs 1#5) x o ∗ (c.regs.regs 5#5 ↦ₛ xi) ∗
            bytesIn roH (c.regs.regs 5#5 + 32#64) ht ∗ (c.regs.regs 4#5 ↦ₛ ivb)) ∗
          armcapRes pl ca cap ∗ stackFrameAt (c.sp - 32#64) 80 ∗
            opensslDebianAesGcmCtLib.dataInit pl ∗ F) := by
      refine Satisfies.of_eq M1 ?_
      simp only [bulkMem]
      ac_rfl
    obtain ⟨cr, w, hw, hn⟩ := rounds_read (readable_of_bytesIn K) hks
    refine ⟨cr, w, hw, hn, ?_⟩
    rcases hks.2 with h | h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [hn, h]; rfl))
    · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by rw [hn, h]; rfl)))
    · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq (by rw [hn, h]; rfl)))
  · exact Satisfies.of_eq (sat64_write M1 d) (by unfold Cells; ac_rfl)

theorem ex_cmp32 {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (AddWithCarry32 ((r n).truncate 32) (~~~((imm.zeroExtend 64).truncate 32)) true).2 m v := by
  have e : (mkS s0 pc r sp ps m v).readReg32 (Reg.gpr n) = (r n).setWidth 32 := by
    simp [State.readReg32, hn]
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]
  rw [e]

theorem wrap {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex)
    {F t128 t256 t192 : Nat} {s128 s256 s192 : String} (hF : IsF F)
    (S128 : Site (F + 4 * 16) t128 s128) (S256 : Site (F + 4 * 38) t256 s256)
    (S192 : Site (F + 4 * 60) t192 s192) (K128 : KernelCall pl ex t128)
    (K256 : KernelCall pl ex t256) (K192 : KernelCall pl ex t192) :
    CallCT pl ex (pl.base + BitVec.ofNat 64 F) 6 armv8GcmPre armv8GcmPub (LenPost pl) := by
  intro stop1 stop2 hc c1 c2 x1 x2 F1 F2 hent hargs hpub hm1 hm2 hk
  have hP := placeable hE
  obtain ⟨hpc1, hpc2, hrun1, hrun2, hCL1, hCL2, hsp, hal, hlr⟩ := hent
  have S1 := side hm1 (c1.regs.regs 29#5) (c1.regs.regs 30#5) (c1.regs.regs 19#5)
  have S2 := side hm2 (c2.regs.regs 29#5) (c2.regs.regs 30#5) (c2.regs.regs 19#5)
  have a0 : c2.regs.regs 0#5 = c1.regs.regs 0#5 := (hargs 0#5 (by decide)).symm
  have a1 : c2.regs.regs 1#5 = c1.regs.regs 1#5 := (hargs 1#5 (by decide)).symm
  have a2 : c2.regs.regs 2#5 = c1.regs.regs 2#5 := (hargs 2#5 (by decide)).symm
  have a3 : c2.regs.regs 3#5 = c1.regs.regs 3#5 := (hargs 3#5 (by decide)).symm
  have a4 : c2.regs.regs 4#5 = c1.regs.regs 4#5 := (hargs 4#5 (by decide)).symm
  have a5 : c2.regs.regs 5#5 = c1.regs.regs 5#5 := (hargs 5#5 (by decide)).symm
  have hr : roundsOf x1.1.2.2.2.1 = roundsOf x2.1.2.2.2.1 := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, _⟩ := x1
    obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, _⟩ := x2
    exact hpub.2.2.2.1
  rw [← hsp] at S2
  obtain ⟨len1, cap1, cw1, cw2, S1⟩ := S1
  obtain ⟨len2, cap2, dw1, dw2, S2⟩ := S2
  obtain ⟨cw3, ⟨cr1, w, rd1, wn1, wc⟩, e1, M1⟩ := S1
  obtain ⟨dw3, ⟨cr2, w', rd2, wn2, _⟩, e2, M2⟩ := S2
  have ww : w' = w := BitVec.eq_of_toNat_eq (by rw [wn1, wn2, hr])
  rw [ww] at rd2
  rw [a3] at cr2 rd2
  have al' : (c1.sp - 32#64) &&& 0b1111#64 = 0#64 := al16_sub c1.sp 32 rfl (by decide) hal
  have aneg : c1.sp + 0xffffffffffffffe0#64 = c1.sp - 32#64 := by bv_omega
  have a8 : c1.sp - 32#64 + 8#64 = c1.sp - 24#64 := by bv_omega
  have a16 : c1.sp - 32#64 + 16#64 = c1.sp - 16#64 := by bv_omega
  have nx : ∀ (n m : Nat), n + 4 = m →
      pl.base + BitVec.ofNat 64 (F + n) + 4#64 = pl.base + BitVec.ofNat 64 (F + m) :=
    fun n m h => by rw [pc4, Nat.add_assoc, h]
  have f0 : ∀ m : Memory, (P pl ex).CodeLoaded m → ∀ (k : Nat) {w : BitVec 32} {ins : Instr},
      k < 16 → W[k]? = some w → decode w = some ins →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (F + 4 * k)) = some ins := by
    intro m hCL k w ins hk16 hw hd
    refine fe hP hCL hF k _ hw rfl ?_ hd
    simp only [relIdx, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hc1 : pl.base + BitVec.ofNat 64 F = pl.base + BitVec.ofNat 64 (F + 0) := rfl
  rw [← mkS_self c1, ← mkS_self c2, hpc1, hpc2, ← hsp, hc1]
  -- bti c
  refine rstep hc hrun1 hrun2 (f0 _ hCL1 0 (by omega) rfl
    (show decode _ = some (.hint 0x22#7) by decide +kernel))
    (f0 _ hCL2 0 (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_hint, ex_hint, nx _ 4 rfl]
  -- mov x6, x3
  refine rstep hc hrun1 hrun2 (f0 _ hCL1 1 (by omega) rfl
    (show decode _ = some (.logicalShift .W64 .ORR (.gpr 6#5) .xzr (.gpr 3#5) .LSL 0) by
      decide +kernel))
    (f0 _ hCL2 1 (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_mov 6#5 3#5 (by decide) (by decide), ex_mov 6#5 3#5 (by decide) (by decide),
    nx _ 8 rfl]
  -- paciasp
  refine rstep hc hrun1 hrun2 (f0 _ hCL1 2 (by omega) rfl
    (show decode _ = some (.hint 0x19#7) by decide +kernel))
    (f0 _ hCL2 2 (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_hint, ex_hint, nx _ 12 rfl]
  -- stp x29, x30, [sp, #-32]!
  have fs1 := f0 _ hCL1 3 (by omega) rfl
    (show decode _ = some (.stp .W64 (.gpr 29#5) (.gpr 30#5)
      (.PreIndex .sp 0xffffffffffffffe0#64)) by decide +kernel)
  have fs2 := f0 _ hCL2 3 (by omega) rfl
    (show decode _ = some (.stp .W64 (.gpr 29#5) (.gpr 30#5)
      (.PreIndex .sp 0xffffffffffffffe0#64)) by decide +kernel)
  refine rstep hc hrun1 hrun2 fs1 fs2 (by simp [leakedValues, evalAddrMode, mkS, State.readReg64]) ?_
  have C1a := fun (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
      (v : BitVec 5 → BitVec 128) (pc : BitVec 64)
      (h : (P pl ex).fetchMem c1.mem pc = some (.stp .W64 (.gpr 29#5) (.gpr 30#5)
        (.PreIndex .sp 0xffffffffffffffe0#64))) =>
    codeLoaded_steps (Steps.step (Step.exec (s := mkS c1 pc r sp ps c1.mem v) hrun1 h)
      (Steps.refl _)) hCL1
  have C2a := fun (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
      (v : BitVec 5 → BitVec 128) (pc : BitVec 64)
      (h : (P pl ex).fetchMem c2.mem pc = some (.stp .W64 (.gpr 29#5) (.gpr 30#5)
        (.PreIndex .sp 0xffffffffffffffe0#64))) =>
    codeLoaded_steps (Steps.step (Step.exec (s := mkS c2 pc r sp ps c2.mem v) hrun2 h)
      (Steps.refl _)) hCL2
  have K1 := C1a (upd c1.regs.regs 6#5 (c1.regs.regs 3#5)) c1.sp c1.pstate c1.vregs.regs _ fs1
  have K2 := C2a (upd c2.regs.regs 6#5 (c2.regs.regs 3#5)) c1.sp c2.pstate c2.vregs.regs _ fs2
  simp only [Program.evalInst] at K1 K2
  rw [ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ hal (by rw [aneg]; exact cw1)
      (by rw [aneg, a8]; exact cw2)] at K1 ⊢
  rw [ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ hal (by rw [aneg]; exact dw1)
      (by rw [aneg, a8]; exact dw2)] at K2 ⊢
  simp only [mkS_mem, aneg, a8, upd_apply, BitVec.reduceEq, if_false] at K1 K2 ⊢
  rw [nx _ 16 rfl]
  generalize hn1 : (c1.mem.write64 (c1.sp - 32#64) (c1.regs.regs 29#5)).write64 (c1.sp - 24#64)
    (c1.regs.regs 30#5) = n1 at K1 cw3 cr1 rd1 M1 ⊢
  generalize hn2 : (c2.mem.write64 (c1.sp - 32#64) (c2.regs.regs 29#5)).write64 (c1.sp - 24#64)
    (c2.regs.regs 30#5) = n2 at K2 dw3 cr2 rd2 M2 ⊢
  -- mov x7, x1
  refine rstep hc hrun1 hrun2 (f0 _ K1 4 (by omega) rfl
    (show decode _ = some (.logicalShift .W64 .ORR (.gpr 7#5) .xzr (.gpr 1#5) .LSL 0) by
      decide +kernel))
    (f0 _ K2 4 (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_mov 7#5 1#5 (by decide) (by decide), ex_mov 7#5 1#5 (by decide) (by decide),
    nx _ 20 rfl]
  -- mov x29, sp
  refine rstep hc hrun1 hrun2 (f0 _ K1 5 (by omega) rfl
    (show decode _ = some (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) by decide +kernel))
    (f0 _ K2 5 (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_add_gpr_sp 29#5 (by decide), ex_add_gpr_sp 29#5 (by decide), nx _ 24 rfl]
  -- mov x3, x5
  refine rstep hc hrun1 hrun2 (f0 _ K1 6 (by omega) rfl
    (show decode _ = some (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 5#5) .LSL 0) by
      decide +kernel))
    (f0 _ K2 6 (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_mov 3#5 5#5 (by decide) (by decide), ex_mov 3#5 5#5 (by decide) (by decide),
    nx _ 28 rfl]
  -- ldr w1, [x6, #240]
  refine rstep hc hrun1 hrun2 (f0 _ K1 7 (by omega) rfl
    (show decode _ = some (.ldr .W32 .W32 false (.gpr 1#5) (.Offset (.gpr 6#5) 240#64)) by
      decide +kernel))
    (f0 _ K2 7 (by omega) rfl (by decide +kernel))
    (by simp [leakedValues, evalAddrMode, mkS, upd, State.readReg64, RegFile.read, a3]) ?_
  rw [ex_ldrw 1#5 6#5 (by decide) (by decide) 240#64 (by simpa [upd_apply] using cr1),
    ex_ldrw 1#5 6#5 (by decide) (by decide) 240#64 (by simpa [upd_apply, a3] using cr2),
    nx _ 32 rfl]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a3, rd1, rd2]
  -- str x19, [sp, #16]
  have ft1 := f0 _ K1 8 (by omega) rfl
    (show decode _ = some (.str .X64 (.gpr 19#5) (.Offset .sp 16#64)) by decide +kernel)
  have ft2 := f0 _ K2 8 (by omega) rfl
    (show decode _ = some (.str .X64 (.gpr 19#5) (.Offset .sp 16#64)) by decide +kernel)
  refine rstep hc hrun1 hrun2 ft1 ft2 (by simp [leakedValues, evalAddrMode, mkS, State.readReg64]) ?_
  have L1 : (P pl ex).CodeLoaded (n1.write64 (c1.sp - 16#64) (c1.regs.regs 19#5)) := by
    have := codeLoaded_steps (Steps.step (Step.exec (s := mkS c1 (pl.base + BitVec.ofNat 64
      (F + 4 * 8)) c1.regs.regs (c1.sp - 32#64) c1.pstate n1 c1.vregs.regs) hrun1 ft1)
      (Steps.refl _)) (show (P pl ex).CodeLoaded n1 from K1)
    simp only [Program.evalInst] at this
    rwa [ex_str64_sp 19#5 (by decide) _ al' (by rw [a16]; exact cw3), mkS_mem, a16] at this
  have L2 : (P pl ex).CodeLoaded (n2.write64 (c1.sp - 16#64) (c2.regs.regs 19#5)) := by
    have := codeLoaded_steps (Steps.step (Step.exec (s := mkS c2 (pl.base + BitVec.ofNat 64
      (F + 4 * 8)) c2.regs.regs (c1.sp - 32#64) c2.pstate n2 c2.vregs.regs) hrun2 ft2)
      (Steps.refl _)) (show (P pl ex).CodeLoaded n2 from K2)
    simp only [Program.evalInst] at this
    rwa [ex_str64_sp 19#5 (by decide) _ al' (by rw [a16]; exact dw3), mkS_mem, a16] at this
  rw [ex_str64_sp 19#5 (by decide) _ al' (by rw [a16]; exact cw3),
    ex_str64_sp 19#5 (by decide) _ al' (by rw [a16]; exact dw3), nx _ 36 rfl]
  simp only [upd_apply, BitVec.reduceEq, if_false, a16]
  generalize n1.write64 (c1.sp - 16#64) (c1.regs.regs 19#5) = m1 at M1 L1 ⊢
  generalize n2.write64 (c1.sp - 16#64) (c2.regs.regs 19#5) = m2 at M2 L2 ⊢
  -- and x19, x2, #-16
  refine rstep hc hrun1 hrun2 (f0 _ L1 9 (by omega) rfl
    (show decode _ = some (.logicalImm .W64 .AND (.gpr 19#5) (.gpr 2#5)
      0xfffffffffffffff0#64) by decide +kernel))
    (f0 _ L2 9 (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_and_imm 19#5 2#5 (by decide) (by decide), ex_and_imm 19#5 2#5 (by decide) (by decide),
    nx _ 40 rfl]
  simp only [upd_apply, BitVec.reduceEq, if_false]
  -- the registers at the switch
  generalize hr1 : upd (upd (upd (upd (upd (upd c1.regs.regs 6#5 (c1.regs.regs 3#5)) 7#5
      (c1.regs.regs 1#5)) 29#5 (c1.sp - 32#64 + BitVec.zeroExtend 64 0#12)) 3#5 (c1.regs.regs 5#5))
      1#5 (BitVec.zeroExtend 64 w)) 19#5 (c1.regs.regs 2#5 &&& 0xfffffffffffffff0#64) = r1
  generalize hr2 : upd (upd (upd (upd (upd (upd c2.regs.regs 6#5 (c1.regs.regs 3#5)) 7#5
      (c2.regs.regs 1#5)) 29#5 (c1.sp - 32#64 + BitVec.zeroExtend 64 0#12)) 3#5 (c2.regs.regs 5#5))
      1#5 (BitVec.zeroExtend 64 w)) 19#5 (c2.regs.regs 2#5 &&& 0xfffffffffffffff0#64) = r2
  have x1w : r1 1#5 = BitVec.zeroExtend 64 w := by rw [← hr1]; simp [upd]
  have x2w : r2 1#5 = BitVec.zeroExtend 64 w := by rw [← hr2]; simp [upd]
  have kept : ∀ (r0 : BitVec 5 → BitVec 64) (a b d e f g : BitVec 64) (k : BitVec 5),
      20 ≤ k.toNat → k.toNat < 29 → upd (upd (upd (upd (upd (upd r0 6#5 a) 7#5 b) 29#5 d) 3#5 e)
        1#5 f) 19#5 g k = r0 k := by
    intro r0 a b d e f g k h1 h2
    have ne : ∀ i : BitVec 5, i.toNat < 20 ∨ 29 ≤ i.toNat → k ≠ i := fun i hi e => by
      subst e; omega
    simp [upd, ne 6#5 (by decide), ne 7#5 (by decide), ne 29#5 (by decide), ne 3#5 (by decide),
      ne 1#5 (by decide), ne 19#5 (by decide)]
  have Md1 : Mid pl ex x1 c1.regs.regs r1 c1.sp m1 F1 :=
    { x3 := by rw [← hr1]; simp [upd]
      x4 := by rw [← hr1]; simp [upd]
      x6 := by rw [← hr1]; simp [upd]
      x7 := by rw [← hr1]; simp [upd]
      x0 := by rw [← hr1]; simp [upd]
      x19 := by rw [← hr1]; simp [upd]
      kept := fun k h1 h2 => by rw [← hr1]; exact kept _ _ _ _ _ _ _ k h1 h2
      code := L1
      len := len1
      cap := cap1
      mem := ⟨e1, M1⟩ }
  have Md2 : Mid pl ex x2 c2.regs.regs r2 c1.sp m2 F2 :=
    { x3 := by rw [← hr2]; simp [upd]
      x4 := by rw [← hr2]; simp [upd]
      x6 := by rw [← hr2]; simp [upd, a3]
      x7 := by rw [← hr2]; simp [upd]
      x0 := by rw [← hr2]; simp [upd]
      x19 := by rw [← hr2]; simp [upd]
      kept := fun k h1 h2 => by rw [← hr2]; exact kept _ _ _ _ _ _ _ k h1 h2
      code := L2
      len := len2
      cap := cap2
      mem := ⟨e2, M2⟩ }
  have fin : ∀ (j tgt : Nat) (sym : String), j ∈ [16, 38, 60] → Site (F + 4 * j) tgt sym →
      KernelCall pl ex tgt → ∀ (ps1 ps2 : PState),
      ObsEquiv (P pl ex) arity stop1 stop2
        (mkS c1 (pl.base + BitVec.ofNat 64 (F + 4 * j)) r1 (c1.sp - 32#64) ps1 m1 c1.vregs.regs)
        (mkS c2 (pl.base + BitVec.ofNat 64 (F + 4 * j)) r2 (c1.sp - 32#64) ps2 m2 c2.vregs.regs) :=
    fun j tgt sym hj hS hK ps1 ps2 =>
      seg hE hF hj hS hK hc hargs hsp hal hpub hk hrun1 hrun2 Md1 Md2
  -- cmp w1, #12
  refine rstep hc hrun1 hrun2 (f0 _ L1 10 (by omega) rfl
    (show decode _ = some (.addSubImm .W32 .SUBS .xzr (.gpr 1#5) 12#12 false) by decide +kernel))
    (f0 _ L2 10 (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_cmp32 1#5 (by decide), ex_cmp32 1#5 (by decide), nx _ 44 rfl, x1w, x2w]
  have tr : ∀ w : BitVec 32, (BitVec.zeroExtend 64 w).truncate 32 = w := by
    intro w
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    have := w.isLt; omega
  rw [tr]
  have br : ∀ (o : BitVec 64) (n m : Nat), pl.base + BitVec.ofNat 64 (F + n) + o =
      pl.base + BitVec.ofNat 64 (F + m) ↔ BitVec.ofNat 64 n + o = BitVec.ofNat 64 m := by
    intro o n m
    simp only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_right_inj]
  -- b.eq
  refine rstep hc hrun1 hrun2 (f0 _ L1 11 (by omega) rfl
    (show decode _ = some (.bCond .EQ 0xc4#64) by decide +kernel))
    (f0 _ L2 11 (by omega) rfl (by decide +kernel)) rfl ?_
  rw [ex_bcond, ex_bcond]
  rcases wc with hw | hw | hw
  rotate_left
  · -- 12 rounds
    subst hw
    rw [if_pos (by decide),
      (br 0xc4#64 (4 * 11) (4 * 60)).mpr (by decide)]
    exact fin 60 t192 s192 (by decide) S192 K192 _ _
  all_goals
    subst hw
    rw [if_neg (by decide), nx _ 48 rfl]
    -- cmp w1, #14
    refine rstep hc hrun1 hrun2 (f0 _ L1 12 (by omega) rfl
      (show decode _ = some (.addSubImm .W32 .SUBS .xzr (.gpr 1#5) 14#12 false) by decide +kernel))
      (f0 _ L2 12 (by omega) rfl (by decide +kernel)) rfl ?_
    rw [ex_cmp32 1#5 (by decide), ex_cmp32 1#5 (by decide), nx _ 52 rfl, x1w, x2w, tr]
    refine rstep hc hrun1 hrun2 (f0 _ L1 13 (by omega) rfl
      (show decode _ = some (.bCond .EQ 0x64#64) by decide +kernel))
      (f0 _ L2 13 (by omega) rfl (by decide +kernel)) rfl ?_
    rw [ex_bcond, ex_bcond]
  · -- 14 rounds
    rw [if_pos (by decide),
      (br 0x64#64 (4 * 13) (4 * 38)).mpr (by decide)]
    exact fin 38 t256 s256 (by decide) S256 K256 _ _
  · -- 10 rounds
    rw [if_neg (by decide), nx _ 56 rfl]
    refine rstep hc hrun1 hrun2 (f0 _ L1 14 (by omega) rfl
      (show decode _ = some (.addSubImm .W32 .SUBS .xzr (.gpr 1#5) 10#12 false) by decide +kernel))
      (f0 _ L2 14 (by omega) rfl (by decide +kernel)) rfl ?_
    rw [ex_cmp32 1#5 (by decide), ex_cmp32 1#5 (by decide), nx _ 60 rfl, x1w, x2w, tr]
    refine rstep hc hrun1 hrun2 (f0 _ L1 15 (by omega) rfl
      (show decode _ = some (.bCond .NE 0x24#64) by decide +kernel))
      (f0 _ L2 15 (by omega) rfl (by decide +kernel)) rfl ?_
    rw [ex_bcond, ex_bcond, if_neg (by decide), nx _ 64 rfl]
    exact fin 16 t128 s128 (by decide) S128 K128 _ _

end AesGcmCtArmv8
end

section
/-! # `armv8_aes_gcm_{en,de}crypt` are constant-time at a call, from the six kernel contracts -/

set_option autoImplicit false
set_option maxRecDepth 100000

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmCtFw AesGcmCtArmv8

theorem armv8ReturnsLen_main :
    ctPublicCallOk "armv8_aes_gcm_encrypt" 6 armv8GcmPre armv8GcmPub
      (fun pl x₁ x₂ c₁ c₂ F₁ F₂ f₁ f₂ =>
        armv8GcmPost pl x₁ x₂ c₁ c₂ F₁ F₂ f₁ f₂ ∧
          f₁.regs.regs 0#5 = c₁.regs.regs 2#5 &&& 0xfffffffffffffff0#64 ∧
          f₂.regs.regs 0#5 = c₂.regs.regs 2#5 &&& 0xfffffffffffffff0#64) ∧
    ctPublicCallOk "armv8_aes_gcm_decrypt" 6 armv8GcmPre armv8GcmPub
      (fun pl x₁ x₂ c₁ c₂ F₁ F₂ f₁ f₂ =>
        armv8GcmPost pl x₁ x₂ c₁ c₂ F₁ F₂ f₁ f₂ ∧
          f₁.regs.regs 0#5 = c₁.regs.regs 2#5 &&& 0xfffffffffffffff0#64 ∧
          f₂.regs.regs 0#5 = c₂.regs.regs 2#5 &&& 0xfffffffffffffff0#64) := by
  constructor
  ·
    refine publicCallOk_intro 0xfb24 (by unfold lib opensslDebianAesGcmCtLib; decide +kernel)
      (by decide +kernel) fun pl ex hE => ?_
    exact wrap (F := 0xfb24) hE (Or.inl rfl) site_enc128 site_enc256 site_enc192
      (call_of AesGcmDebianCt.ctPublicCallOk_unroll8_eor3_aes_gcm_enc_128_kernel.2 0x7ca0
        (by decide +kernel) hE)
      (call_of AesGcmDebianCt.ctPublicCallOk_unroll8_eor3_aes_gcm_enc_256_kernel.2 0xbce0
        (by decide +kernel) hE)
      (call_of AesGcmDebianCt.ctPublicCallOk_unroll8_eor3_aes_gcm_enc_192_kernel.2 0x9b30
        (by decide +kernel) hE)
  ·
    refine publicCallOk_intro 0xfd2c (by unfold lib opensslDebianAesGcmCtLib; decide +kernel)
      (by decide +kernel) fun pl ex hE => ?_
    exact wrap (F := 0xfd2c) hE (Or.inr rfl) site_dec128 site_dec256 site_dec192
      (call_of AesGcmDebianCt.ctPublicCallOk_unroll8_eor3_aes_gcm_dec_128_kernel.2 0x8be0
        (by decide +kernel) hE)
      (call_of AesGcmDebianCt.ctPublicCallOk_unroll8_eor3_aes_gcm_dec_256_kernel.2 0xcf40
        (by decide +kernel) hE)
      (call_of AesGcmDebianCt.ctPublicCallOk_unroll8_eor3_aes_gcm_dec_192_kernel.2 0xac00
        (by decide +kernel) hE)
end

open AesGcmDebianCt in
theorem solution :
    ctPublicCallOk "armv8_aes_gcm_encrypt" 6 armv8GcmPre armv8GcmPub
      (fun pl x₁ x₂ c₁ c₂ F₁ F₂ f₁ f₂ =>
        armv8GcmPost pl x₁ x₂ c₁ c₂ F₁ F₂ f₁ f₂ ∧
          f₁.regs.regs 0#5 = c₁.regs.regs 2#5 &&& 0xfffffffffffffff0#64 ∧
          f₂.regs.regs 0#5 = c₂.regs.regs 2#5 &&& 0xfffffffffffffff0#64) ∧
    ctPublicCallOk "armv8_aes_gcm_decrypt" 6 armv8GcmPre armv8GcmPub
      (fun pl x₁ x₂ c₁ c₂ F₁ F₂ f₁ f₂ =>
        armv8GcmPost pl x₁ x₂ c₁ c₂ F₁ F₂ f₁ f₂ ∧
          f₁.regs.regs 0#5 = c₁.regs.regs 2#5 &&& 0xfffffffffffffff0#64 ∧
          f₂.regs.regs 0#5 = c₂.regs.regs 2#5 &&& 0xfffffffffffffff0#64) :=
  armv8ReturnsLen_main
