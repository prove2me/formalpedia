-- Prove2me | solution 1 for AeadNoLeaksBoringssl.kseal_s128_ok
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-11T03:28:15.912624+00:00
-- url     : https://prove2.me/submissions/ecd4f8c0-e04a-475b-8632-32a8e1fd0dc5

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_1c.hex_54.Def_AeadNoLeaksBoringssl_KsealCarve
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_03.hex_77.Thm_AeadNoLeaksBoringssl_codeOk_poly_hash_ad_internal

section
-- module Solutions.ChachaPoly2KsealC.Fw.SepCore
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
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

noncomputable instance instAssociativeSepConj : Std.Associative SepProp.sepConj where
  assoc := sepConj_assoc

noncomputable instance instCommutativeSepConj : Std.Commutative SepProp.sepConj where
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
-- module Solutions.ChachaPoly2KsealC.Fw.Pieces
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

theorem pointsToBytes_nil (a : BitVec 64) : (a ↦ₛ ([] : List (BitVec 8))) = emp := rfl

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

/-! ## Satisfaction-level reads and writes -/

/-! ## Splitting byte slices -/

end Arm64
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Region
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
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

theorem regionHeap_phys (base : BitVec 64) (len : Nat) (m : Memory) (y : BitVec 64) :
    (regionHeap base len m).phys y =
      if (y - base).toNat < len then some (.rw (m.read8 y)) else none := by
  unfold regionHeap InRegion; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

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

end Arm64
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.MkS
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AeadNoLeaksK9Fw


open Arm64

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Int
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Fw

open Arm64 Arm64.Obj

theorem awc_false_fst (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_setWidth]
  omega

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

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_bl (off : BitVec 64) :
    execInstWithSvc svc (.bl off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + off) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc]

theorem ex_b (off : BitVec 64) :
    execInstWithSvc svc (.b off) (mkS s0 pc r sp ps m v) = mkS s0 (pc + off) r sp ps m v := by
  simp [execInstWithSvc]

end exec

/-! ## Flags of `cmp` -/

theorem res_eq (x y : BitVec 64) : ((AddWithCarry64 x (~~~y) true).2.z) = decide (x = y) := by
  simp only [AddWithCarry64, if_true]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x = y
  · subst h; simp; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]; omega
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro e; apply h; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat e
    simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not] at this
    omega
theorem c_eq (x y : BitVec 64) : ((AddWithCarry64 x (~~~y) true).2.c) = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, if_true]
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.msb_eq_decide]
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]
  omega
theorem hi_cmp (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, c_eq, res_eq]
  by_cases h : x = y
  · subst h; simp
  · have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    simp [h]; omega

theorem sat_false {m : Memory} {F : SepProp} (h : m ⊨ ⌜False⌝ ∗ F) : False :=
  (sat_pure_sep.mp h).1

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Exec
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AeadNoLeaksK9Fw

open Arm64 Arm64.Obj

/-! ## The CPU and the gate of an instruction

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` by a v2 run
(`Arm64.V2.Steps Arm64.V2.isa cpu`). Every
instruction executed through `Reach.mk` carries a `Gate`: the CPU has every capability bit
`V2.baseReqs` demands and the instruction is not the `MIDR_EL1` read; then the v2 step is the v1
step. The gate of a concrete instruction is discharged by `decide +kernel` against the list of bits
`CpuHas bits cpu` the proof assumes (once per proof, not per instruction). -/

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
        exact absurd rfl (hg.2.1 rt)
      · rfl
    · rfl
  rw [← hx]
  exact V2.Step.exec hrun (fetchMem_of_v1' hf)

theorem V2steps_trans' {cpu : V2.Cpu} {p : Program} {a b c : State}
    (h1 : V2.Steps V2.isa cpu p a b) (h2 : V2.Steps V2.isa cpu p b c) : V2.Steps V2.isa cpu p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact V2.Steps.step h (ih h2)

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, htr, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2,
    htr.trans (AeadNoLeaksK9Tr.trace_exec _ _ _ hg.2.2), hq⟩

theorem Reach.steps {cpu : V2.Cpu} {p : Program} {s s' : State} {Q : State → Prop}
    (h2 : V2.Steps V2.isa cpu p s s')
    (h : Reach cpu p s' Q) (htr' : s'.trace = s.trace) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, htr, hq⟩ := h
  exact ⟨sf, V2steps_trans' h2 hst2, htr.trans htr', hq⟩

/-- Rewrite the current state (`mkS …`) into an equal one. -/
theorem Reach.congr {cpu : V2.Cpu} {p : Program} {s s' : State} {Q : State → Prop} (h : s' = s)
    (hr : Reach cpu p s' Q) : Reach cpu p s Q := h ▸ hr

/-- One instruction on an abstract state: fetch `i`, compute `execInstWithSvc` (rewrite it with
the `ex_*` lemmas). The gate is discharged from the proof's `CpuHas` hypothesis (or, for an
instruction that needs no capability, from `cpuHas_nil`). -/
theorem Reach.mk {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running)
    (hf : p.fetchMem m pc = some i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q :=
  Reach.exec hrun hf hg h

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

/-- Code loaded before stays loaded after any run. -/
theorem codeLoaded_steps {p : Program} {s s' : State} (h : Steps p s s') (hL : p.CodeLoaded s.mem) :
    p.CodeLoaded s'.mem := Arm64Facts.steps_codeLoaded_v2 h hL

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Loops -/

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Program
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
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

namespace AeadNoLeaksK9Fw

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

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

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Call
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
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

namespace AeadNoLeaksK9Fw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## Judgments -/

/-! ## Calls -/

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
caller frame `F`: the callee runs and returns. `hpres` says the callee's run keeps the code loaded
(known for a run of base instructions, v1's `Arm64Facts.steps_codeLoaded_v2`; not proved here for the
v2 extension's instructions). -/
theorem call_entry {α : Type} {cpu : V2.Cpu} {p : Program} (spec : Spec α) {tgt : BitVec 64} (x : α)
    (hOk : V2.subroutine_ok V2.isa cpu p tgt spec)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (hCL : p.CodeLoaded m)
    (hpres : ∀ sf, V2.Steps V2.isa cpu p (mkS sb tgt r sp ps m v) sf → p.CodeLoaded sf.mem)
    (hpre : m ⊨ spec.pre x (mkS sb tgt r sp ps m v) ∗ F)
    (htrace : ∀ sf : State, (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) →
      sf.trace = (mkS sb tgt r sp ps m v).trace)
    (hcont : ∀ sf : State, Ret p r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach cpu p sf Q) :
    Reach cpu p (mkS sb tgt r sp ps m v) Q := by
  unfold V2.subroutine_ok at hOk
  have h := hOk x F (mkS sb tgt r sp ps m v) rfl hrun hpre
    (by simpa [State.spAligned] using hal)
  unfold V2.reaches_outcome at h
  obtain ⟨sf, hsteps, hout⟩ := h hCL
  obtain ⟨h1, h2⟩ := ret_of_outcome hpan hexit hoom hout (hpres sf hsteps)
  exact Reach.steps hsteps (hcont sf h1 h2) (htrace sf h2)

/-- A call to a function of the library through its `codeOk` judgment (bytes below `2^48`), at its
entry: the callee's precondition with the lent data under `UserSpace.within`, and caller frame `F`.
The callee's contract must forbid every outcome but a normal return (else `call_entry_gen`). -/
theorem call_codeOk {α : Type} {cpu : V2.Cpu} {entry : Placement → BitVec 64}
    {spec : V2.Cpu → LibEnv → Spec α} (x : α)
    (hI : codeOk entry spec) {env : LibEnv} {ex : String → Option (State → State)}
    (hE : EnvOk cpu env ex)
    (hpan : ∀ x s s', (spec cpu env).onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', (spec cpu env).onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', (spec cpu env).onOom x s s' = ⌜False⌝)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = entry env.pl)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P env.pl ex).CodeLoaded m)
    (hpres : ∀ sf, V2.Steps V2.isa cpu (P env.pl ex) (mkS sb tgt r sp ps m v) sf →
      (P env.pl ex).CodeLoaded sf.mem)
    (hpre : m ⊨ UserSpace.within ((spec cpu env).pre x (mkS sb tgt r sp ps m v) ∗ Lent env.pl) ∗ F)
    (htrace : ∀ sf : State, (sf.mem ⊨ (spec cpu env).post x (mkS sb tgt r sp ps m v) sf ∗
        Lent env.pl ∗ F) → sf.trace = (mkS sb tgt r sp ps m v).trace)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ (spec cpu env).post x (mkS sb tgt r sp ps m v) sf ∗
        Lent env.pl ∗ F) → Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hOk := hI cpu env ex hE
  rw [← htgt] at hOk
  refine call_entry (UserSpace.Spec.within (withData env.pl (spec cpu env))) x hOk hpan hexit hoom F
    hrun hal hCL hpres (by simpa only [UserSpace.Spec.within, withData, Lent] using hpre)
    (fun sf h2 => htrace sf (Satisfies.of_eq h2
      (by simp only [UserSpace.Spec.within, withData, Lent, sepConj_assoc])))
    fun sf h1 h2 => ?_
  exact hcont sf h1 (Satisfies.of_eq h2 (by simp only [UserSpace.Spec.within, withData, Lent, sepConj_assoc]))

/-! ## Hooks -/

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Carve
/-! # A read argument lying inside owned bytes, carved out as owned bytes

Copied from `ChachaPolyXGlue/Sep.lean` and `Calls.lean` (q726's glue proofs): `Det X y` (every heap of
`X` owns byte `y` with one value), `carve`/`uncarve`, and `arg_pkg` (their `nonce_pkg`): an argument
`argPre at_ s0 rs a bs` owned on its own or inside the regions of `X`, as owned bytes beside a rest
that gives both back. The kernels use it for the AD inside the output region (the `hash_ad` call). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern.C

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksK9Fw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem add_sub_toNat (a y : BitVec 64) : a + BitVec.ofNat 64 (y - a).toNat = y := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega

theorem det_bytes {a y : BitVec 64} {bs : List (BitVec 8)} (hy : InRegion a bs.length y) :
    Det (a ↦ₛ bs) y := by
  refine ⟨bs[(y - a).toNat]'hy, fun h hh => ?_⟩
  have := bytes_phys hh _ hy
  rwa [add_sub_toNat] at this

theorem det_sepL {P Q : SepProp} {y : BitVec 64} (h : Det P y) : Det (P ∗ Q) y := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun x hx => ?_⟩
  obtain ⟨h₁, h₂, _, rfl, hp, _⟩ := SepProp.holds_sepConj_iff.mp hx
  simp only [Heap.union, hb h₁ hp]

theorem det_read {X F : SepProp} {m : Memory} {y : BitVec 64} {b : BitVec 8}
    (hb : ∀ h : Heap, X.holds h → h.phys y = some (.rw b)) (hm : m ⊨ X ∗ F) : m.read8 y = b := by
  obtain ⟨h, hh, hmt⟩ := hm
  obtain ⟨h₁, h₂, _, rfl, hx, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have e : (h₁.union h₂).phys y = some (.rw b) := by simp only [Heap.union, hb h₁ hx]
  exact (hmt.1 y _ e).1

/-- Two memories satisfying `X` agree on the bytes `X` determines. -/
theorem same_read {X F0 F1 : SepProp} {m0 m1 : Memory} {y : BitVec 64} (hd : Det X y)
    (h0 : m0 ⊨ X ∗ F0) (h1 : m1 ⊨ X ∗ F1) : m0.read8 y = m1.read8 y := by
  obtain ⟨b, hb⟩ := hd
  rw [det_read hb h0, det_read hb h1]

theorem bytes_unique : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h h' : Heap},
    (a ↦ₛ bs).holds h → (a ↦ₛ bs).holds h' → h = h'
  | _, [], h, h', e, e' => by
    rw [pointsToBytes_nil, SepProp.holds_emp_iff] at e e'; rw [e, e']
  | a, b :: bs, _, _, e, e' => by
    obtain ⟨h1, h2, _, rfl, e1, r1⟩ := SepProp.holds_sepConj_iff.mp e
    obtain ⟨h1', h2', _, rfl, e1', r1'⟩ := SepProp.holds_sepConj_iff.mp e'
    rw [holds_pointsTo8_iff] at e1 e1'
    rw [e1, e1', bytes_unique r1 r1']

theorem uncarve (X : SepProp) (a : BitVec 64) (bs : List (BitVec 8)) :
    (a ↦ₛ bs) ∗ Sub X a bs ⊢ X := by
  intro h hh
  obtain ⟨h1', h2, _, rfl, hb', h1, hb, _, hx⟩ := SepProp.holds_sepConj_iff.mp hh
  rw [bytes_unique hb hb'] at hx
  exact hx

theorem carve {X F : SepProp} {m : Memory} {a : BitVec 64} {n : Nat} (hn : n < 2 ^ 64)
    (hfix : ∀ y, InRegion a n y → Det X y) (hs : m ⊨ X ∗ F) :
    m ⊨ (a ↦ₛ m.readBytes a n) ∗ (Sub X a (m.readBytes a n) ∗ F) := by
  obtain ⟨h, hh, hm⟩ := hs
  obtain ⟨hX, hF, hd, rfl, hx, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  let h1 : Heap := regionHeap a n m
  let h2 : Heap := { hX with phys := fun y => if InRegion a n y then none else hX.phys y }
  have eX : hX = h1.union h2 := by
    apply Heap.ext
    · funext y
      simp only [Heap.union, h1, h2, regionHeap]
      by_cases hy : InRegion a n y
      · simp only [hy, if_true]
        obtain ⟨b, hb⟩ := hfix y hy
        have e := hb hX hx
        have e' : (hX.union hF).phys y = some (.rw b) := by simp only [Heap.union, e]
        rw [e, (hm.1 y _ e').1]
      · simp only [hy, if_false]
    · funext γ k; simp only [Heap.union, h1, h2, regionHeap]
    · funext γ k; simp only [Heap.union, h1, h2, regionHeap]
    · funext y; simp only [Heap.union, h1, h2, regionHeap, Bool.false_or]
  have d12 : h1.Disjoint h2 := by
    refine Heap.Disjoint.of_phys_left rfl rfl (fun y => ?_) rfl
    by_cases hy : InRegion a n y
    · right; left; simp only [h2, hy, if_true]
    · left; simp only [h1, regionHeap, hy, if_false]
  have dX : (h1.union h2).Disjoint hF := eX ▸ hd
  obtain ⟨d13, d23⟩ := (Heap.disjoint_union_left d12).mp dX
  have d1 : h1.Disjoint (h2.union hF) := (Heap.disjoint_union_right d23).mpr ⟨d12, d13⟩
  have hb1 : (a ↦ₛ m.readBytes a n).holds h1 := regionHeap_holds_bytes n a m hn
  refine ⟨hX.union hF, SepProp.holds_sepConj_iff.mpr ⟨h1, h2.union hF, d1, ?_, hb1,
    SepProp.holds_sepConj_iff.mpr ⟨h2, hF, d23, rfl, ⟨h1, hb1, d12, eX ▸ hx⟩, hf⟩⟩, hm⟩
  rw [eX, Heap.union_assoc]

theorem bytesIn_false (a : BitVec 64) (bs : List (BitVec 8)) : bytesIn false a bs = (a ↦ₛ bs) := rfl

end AeadNoLeaksK9Kern.C
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Lanes
/-! # Four 32-bit lanes of a 128-bit vector register

`v4 a b c d` is the vector whose lane 0 (bits 0-31) is `a`, lane 1 `b`, lane 2 `c`, lane 3 `d`.
Each lemma below computes one of the semantics' AdvSIMD expressions (as written in
`Arm64.execInstWithSvc`) on `v4` arguments, lane by lane. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK9Kern

open Arm64

theorem gl32 (x : BitVec 32) (n : Nat) (h : 32 ≤ n) : x.getLsbD n = false :=
  BitVec.getLsbD_of_ge x n h

theorem getLsbD_v4 (a b c d : BitVec 32) (i : Nat) :
    (v4 a b c d).getLsbD i =
      if i < 32 then a.getLsbD i else if i < 64 then b.getLsbD (i - 32)
      else if i < 96 then c.getLsbD (i - 64) else d.getLsbD (i - 96) := by
  unfold v4
  simp only [BitVec.getLsbD_append, Nat.sub_sub]
  by_cases h1 : i < 32
  · simp [h1]
  by_cases h2 : i < 64
  · simp [h1, h2, show i - 32 < 32 by omega]
  by_cases h3 : i < 96
  · simp [h1, h2, h3, show ¬ i - 32 < 32 by omega, show i - (32+32) < 32 by omega]
  · simp [h1, h2, h3, show ¬ i - 32 < 32 by omega, show ¬ i - (32+32) < 32 by omega]

@[simp] theorem lane32_v4_0 (a b c d : BitVec 32) : lane32 0 (v4 a b c d) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lane32, getLsbD_v4, hi, -BitVec.getLsbD_eq_getElem]
@[simp] theorem lane32_v4_1 (a b c d : BitVec 32) : lane32 1 (v4 a b c d) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lane32, getLsbD_v4, hi, show ¬ 32 + i < 32 by omega, show 32 + i < 64 by omega,
    -BitVec.getLsbD_eq_getElem]
@[simp] theorem lane32_v4_2 (a b c d : BitVec 32) : lane32 2 (v4 a b c d) = c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lane32, getLsbD_v4, hi, show ¬ 64 + i < 32 by omega, show ¬ 64 + i < 64 by omega,
    show 64 + i < 96 by omega, -BitVec.getLsbD_eq_getElem]
@[simp] theorem lane32_v4_3 (a b c d : BitVec 32) : lane32 3 (v4 a b c d) = d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lane32, getLsbD_v4, hi, show ¬ 96 + i < 32 by omega, show ¬ 96 + i < 64 by omega,
    show ¬ 96 + i < 96 by omega, -BitVec.getLsbD_eq_getElem]

/-! ## Bitwise operations -/

theorem v4_xor (a b c d e f g h : BitVec 32) :
    v4 a b c d ^^^ v4 e f g h = v4 (a ^^^ e) (b ^^^ f) (c ^^^ g) (d ^^^ h) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, getLsbD_v4]
  split <;> (try split) <;> (try split) <;> (try split) <;> simp

/-! ## Lane-wise maps (`zipSimdLanes`, `mapSimdLanes` at 32 bits) -/

theorem M32_eq : M32 = 4294967295#128 := by decide

theorem lane_low (x : BitVec 128) (s : Nat) :
    ((x >>> s) &&& 4294967295#128) = (x.extractLsb' s 32).setWidth 128 := by
  rw [show 4294967295#128 = BitVec.ofNat 128 (2 ^ 32 - 1) by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases h : i < 32 <;> simp [h, hi', -BitVec.getLsbD_eq_getElem]

/-- Four masked lanes `y j` (each below `2^32`) shifted into place form `v4`. -/
theorem or4_eq (y0 y1 y2 y3 : BitVec 32) :
    0#128 ||| (y0.setWidth 128 <<< 0) ||| (y1.setWidth 128 <<< 32) ||| (y2.setWidth 128 <<< 64) |||
      (y3.setWidth 128 <<< 96) = v4 y0 y1 y2 y3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, getLsbD_v4,
    BitVec.getLsbD_zero, hi, decide_true, Bool.true_and, Bool.false_or]
  by_cases h1 : i < 32
  · simp [h1, gl32, show i < 64 by omega, show i < 96 by omega, show i < 128 by omega]
  by_cases h2 : i < 64
  · simp [h1, h2, gl32, show i < 96 by omega, show ¬ i - 32 ≥ 32 by omega]
    rw [gl32 _ _ (by omega)]; simp; omega
  by_cases h3 : i < 96
  · simp [h1, h2, h3, show ¬ i < 32 by omega]
    rw [gl32 y0 _ (by omega), gl32 y1 _ (by omega)]; simp; omega
  · simp [h1, h2, h3]
    rw [gl32 y0 _ (by omega), gl32 y1 _ (by omega), gl32 y2 _ (by omega)]; simp; omega

theorem setWidth_and_M (z : BitVec 128) :
    z &&& 4294967295#128 = (z.setWidth 32).setWidth 128 := by
  have := lane_low z 0
  simp only [BitVec.ushiftRight_zero] at this
  rw [this]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']

/-- `zipSimdLanes` at 32-bit lanes on `Q = 1`, lane by lane. -/
theorem zip32_eq (x y : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128) :
    zipSimdLanes true 32 x y f =
      v4 ((f ((lane32 0 x).setWidth 128) ((lane32 0 y).setWidth 128)).setWidth 32)
        ((f ((lane32 1 x).setWidth 128) ((lane32 1 y).setWidth 128)).setWidth 32)
        ((f ((lane32 2 x).setWidth 128) ((lane32 2 y).setWidth 128)).setWidth 32)
        ((f ((lane32 3 x).setWidth 128) ((lane32 3 y).setWidth 128)).setWidth 32) := by
  have r : zipSimdLanes true 32 x y f = 0#128 |||
      ((f ((x >>> (0 * 32)) &&& M32) ((y >>> (0 * 32)) &&& M32) &&& M32) <<< (0 * 32)) |||
      ((f ((x >>> (1 * 32)) &&& M32) ((y >>> (1 * 32)) &&& M32) &&& M32) <<< (1 * 32)) |||
      ((f ((x >>> (2 * 32)) &&& M32) ((y >>> (2 * 32)) &&& M32) &&& M32) <<< (2 * 32)) |||
      ((f ((x >>> (3 * 32)) &&& M32) ((y >>> (3 * 32)) &&& M32) &&& M32) <<< (3 * 32)) := by
    simp [zipSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', M32_eq]
  rw [r]
  simp only [M32_eq, Nat.zero_mul, Nat.one_mul, Nat.reduceMul, lane_low, setWidth_and_M]
  rw [← or4_eq]
  rfl

/-- `mapSimdLanes` at 32-bit lanes on `Q = 1`, lane by lane. -/
theorem map32_eq (x : BitVec 128) (f : BitVec 128 → BitVec 128) :
    mapSimdLanes true 32 x f =
      v4 ((f ((lane32 0 x).setWidth 128)).setWidth 32) ((f ((lane32 1 x).setWidth 128)).setWidth 32)
        ((f ((lane32 2 x).setWidth 128)).setWidth 32) ((f ((lane32 3 x).setWidth 128)).setWidth 32) := by
  have r : mapSimdLanes true 32 x f = 0#128 |||
      ((f ((x >>> (0 * 32)) &&& M32) &&& M32) <<< (0 * 32)) |||
      ((f ((x >>> (1 * 32)) &&& M32) &&& M32) <<< (1 * 32)) |||
      ((f ((x >>> (2 * 32)) &&& M32) &&& M32) <<< (2 * 32)) |||
      ((f ((x >>> (3 * 32)) &&& M32) &&& M32) <<< (3 * 32)) := by
    simp [mapSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', M32_eq]
  rw [r]
  simp only [M32_eq, Nat.zero_mul, Nat.one_mul, Nat.reduceMul, lane_low, setWidth_and_M]
  rw [← or4_eq]
  rfl

theorem sw_add (a b : BitVec 32) : (a.setWidth 128 + b.setWidth 128).setWidth 32 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have := a.isLt; have := b.isLt
  rw [Nat.mod_eq_of_lt (a := a.toNat) (by omega), Nat.mod_eq_of_lt (a := b.toNat) (by omega),
    Nat.mod_eq_of_lt (a := a.toNat + b.toNat) (by omega)]

/-- `ADD Vd.4S, Vn.4S, Vm.4S`. -/
theorem add4s_v4 (a b c d e f g h : BitVec 32) :
    add4s (v4 a b c d) (v4 e f g h) = v4 (a + e) (b + f) (c + g) (d + h) := by
  unfold add4s; rw [zip32_eq]; simp [sw_add]

/-! ## Rotations: `REV32 .8H`, `USHR`+`SLI`, `TBL` with `.Lrol8` -/

theorem rotl16_eq (w : BitVec 32) :
    ((w &&& 65535#32) <<< 16 ||| w >>> 16 &&& 65535#32) = w.rotateLeft 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [show (65535#32) = BitVec.ofNat 32 (2^16-1) by decide]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
    BitVec.getLsbD_rotateLeft, hi]
  by_cases h : i < 16
  · simp [h, show (16 % 32) = 16 by rfl]
  · simp [h, show (16 % 32) = 16 by rfl, show i - 16 < 16 by omega]
    intro _; omega

theorem rev32h_eq (v : BitVec 128) :
    rev32h v = v4 ((lane32 0 v).rotateLeft 16) ((lane32 1 v).rotateLeft 16)
      ((lane32 2 v).rotateLeft 16) ((lane32 3 v).rotateLeft 16) := by
  simp [rev32h, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
    rotl16_eq]
  rfl

theorem rev32h_v4 (a b c d : BitVec 32) :
    rev32h (v4 a b c d) = v4 (a.rotateLeft 16) (b.rotateLeft 16) (c.rotateLeft 16) (d.rotateLeft 16) := by
  rw [rev32h_eq]; simp

theorem tbl_rol8 (v : BitVec 128) :
    tbl1 v rol8C = v4 ((lane32 0 v).rotateLeft 8) ((lane32 1 v).rotateLeft 8)
      ((lane32 2 v).rotateLeft 8) ((lane32 3 v).rotateLeft 8) := by
  simp [tbl1, rol8C, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range']
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, getLsbD_v4, lane32, BitVec.getLsbD_rotateLeft,
    BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem tbl_rol8_v4 (a b c d : BitVec 32) :
    tbl1 (v4 a b c d) rol8C = v4 (a.rotateLeft 8) (b.rotateLeft 8) (c.rotateLeft 8) (d.rotateLeft 8) := by
  rw [tbl_rol8]; simp

theorem sw_ushr (a : BitVec 32) (k : Nat) : (a.setWidth 128 >>> k).setWidth 32 = a >>> k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases h : k + i < 32
  · simp [h, show k + i < 128 by omega]
  · rw [BitVec.getLsbD_of_ge a _ (by omega)]; simp

theorem ushr4s_v4 (k : Nat) (a b c d : BitVec 32) :
    ushr4s k (v4 a b c d) = v4 (a >>> k) (b >>> k) (c >>> k) (d >>> k) := by
  unfold ushr4s; rw [map32_eq]; simp [sw_ushr]

/-- The lane function of `SLI #k` at 32 bits. -/
theorem sw_sli (a e : BitVec 32) (k : Nat) (hk : k < 32) :
    ((e.setWidth 128 &&& ~~~((((1#128 <<< 32) - 1#128) <<< k) &&& ((1#128 <<< 32) - 1#128))) |||
      ((a.setWidth 128 <<< k &&& ((1#128 <<< 32) - 1#128)) &&&
        ((((1#128 <<< 32) - 1#128) <<< k) &&& ((1#128 <<< 32) - 1#128)))).setWidth 32 =
      (e &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (a <<< k) := by
  rw [show ((1#128 <<< 32) - 1#128 : BitVec 128) = 4294967295#128 by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [show (4294967295#128) = BitVec.ofNat 128 (2^32-1) by decide]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and, show i < 128 by omega]
  by_cases h : i < k
  · simp [h]
  · simp [h, show i - k < 32 by omega, show i - k < 128 by omega]

theorem sli4s_v4 (k : Nat) (hk : k < 32) (a b c d e f g h : BitVec 32) :
    sli4s k (v4 a b c d) (v4 e f g h) =
      v4 ((e &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (a <<< k))
        ((f &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (b <<< k))
        ((g &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (c <<< k))
        ((h &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (d <<< k)) := by
  unfold sli4s; rw [zip32_eq]; simp only [lane32_v4_0, lane32_v4_1, lane32_v4_2, lane32_v4_3]
  rw [sw_sli _ _ _ hk, sw_sli _ _ _ hk, sw_sli _ _ _ hk, sw_sli _ _ _ hk]

/-- `USHR t, x, #(32-k)` then `SLI t, x, #k` rotates each lane left by `k`. -/
theorem rot_of_sli (a : BitVec 32) (k : Nat) (hk : 0 < k ∧ k < 32) :
    ((a >>> (32 - k)) &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (a <<< k) = a.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes, BitVec.getLsbD_rotateLeft, hi,
    decide_true, Bool.true_and, Nat.mod_eq_of_lt hk.2]
  by_cases h : i < k
  · simp [h]
  · simp [h, show i - k < 32 by omega]

theorem rot12_v4 (a b c d : BitVec 32) :
    sli4s 12 (v4 a b c d) (ushr4s 20 (v4 a b c d)) =
      v4 (a.rotateLeft 12) (b.rotateLeft 12) (c.rotateLeft 12) (d.rotateLeft 12) := by
  rw [ushr4s_v4, sli4s_v4 12 (by omega)]
  simp only [show (20 : Nat) = 32 - 12 from rfl, rot_of_sli _ 12 ⟨by omega, by omega⟩]

theorem rot7_v4 (a b c d : BitVec 32) :
    sli4s 7 (v4 a b c d) (ushr4s 25 (v4 a b c d)) =
      v4 (a.rotateLeft 7) (b.rotateLeft 7) (c.rotateLeft 7) (d.rotateLeft 7) := by
  rw [ushr4s_v4, sli4s_v4 7 (by omega)]
  simp only [show (25 : Nat) = 32 - 7 from rfl, rot_of_sli _ 7 ⟨by omega, by omega⟩]

/-! ## `EXT` of a register with itself: lane rotations -/

theorem ext16_4 (a b c d : BitVec 32) : ext16 (v4 a b c d) (v4 a b c d) 4 = v4 b c d a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ext16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, getLsbD_v4, hi, decide_true, Bool.true_and]
  interval_cases i <;> simp

theorem ext16_8 (a b c d : BitVec 32) : ext16 (v4 a b c d) (v4 a b c d) 8 = v4 c d a b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ext16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, getLsbD_v4, hi, decide_true, Bool.true_and]
  interval_cases i <;> simp

theorem ext16_12 (a b c d : BitVec 32) : ext16 (v4 a b c d) (v4 a b c d) 12 = v4 d a b c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ext16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, getLsbD_v4, hi, decide_true, Bool.true_and]
  interval_cases i <;> simp

/-! ## `ZIP1`/`ZIP2`, `DUP`, `INS` -/

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.ChachaMath
/-! # ChaCha20 (RFC 8439) facts for the AArch64 AEAD kernels

The double round on sixteen named words, the block function as rows of four lanes, the bytes of a
vector register, and how `chacha20_encrypt` splits into 64-byte blocks and 16-byte rows. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK9Kern

open Arm64 ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## The double round -/

/-- A list of sixteen words, by its entries. -/
theorem list16_eta (l : List (BitVec 32)) (h : l.length = 16) :
    l = [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!, l[7]!, l[8]!, l[9]!, l[10]!, l[11]!,
      l[12]!, l[13]!, l[14]!, l[15]!] := by
  match l, h with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem qround_length (st : List (BitVec 32)) (x y z w : Nat) : (qround st x y z w).length = st.length := by
  unfold qround; simp

theorem innerBlock_length (st : List (BitVec 32)) : (innerBlock st).length = st.length := by
  simp [innerBlock, qround_length]

theorem rounds_length (k : Nat) (st : List (BitVec 32)) : (rounds k st).length = st.length := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih => simp only [rounds, Function.iterate_succ_apply] at *; rw [ih, innerBlock_length]

theorem rounds_succ (k : Nat) (st : List (BitVec 32)) : rounds (k + 1) st = innerBlock (rounds k st) := by
  simp only [rounds]; exact Function.iterate_succ_apply' innerBlock k st

theorem foldl_range_eq_rounds (st : List (BitVec 32)) :
    ∀ k, (List.range k).foldl (fun st _ => innerBlock st) st = rounds k st
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_range_eq_rounds st k, rounds_succ]
    simp only [List.foldl_cons, List.foldl_nil]

theorem chacha20Block_eq (key : List (BitVec 8)) (c : BitVec 32) (n : List (BitVec 8)) :
    chacha20Block key c n =
      serialize (List.zipWith (· + ·) (rounds 10 (initState key c n)) (initState key c n)) := by
  simp only [chacha20Block, foldl_range_eq_rounds]

/-! ## Bytes of a vector register (little-endian, as `ST1`/`STR Q` store it) -/

theorem serialize_cons (w : BitVec 32) (l : List (BitVec 32)) :
    serialize (w :: l) = [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8] ++
      serialize l := by
  simp [serialize, List.range, List.range.loop]

theorem vbytes_v4 (a b c d : BitVec 32) : vbytes (v4 a b c d) = serialize [a, b, c, d] := by
  simp only [vbytes, serialize, List.range, List.range.loop, List.map, List.flatMap_cons,
    List.flatMap_nil]
  simp only [List.append_nil, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', getLsbD_v4, hi, decide_true, Bool.true_and]
    interval_cases i <;> simp

/-! ## `chacha20_encrypt` by blocks -/

/-! ## The NEON rounds

`qrH`: one quarter round on rows `A B C D` of one block held horizontally (one row per register),
then the `ext` rotations of the source (`sb`, `sd`: 4/12 for the column half, 12/4 for the diagonal
half). `qr4`: one quarter round on four blocks held vertically (lane `j` of every register is block
`j`); `vdbl`: a double round on sixteen such registers. -/

theorem qrH_v4 (sb sd : Nat) (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : BitVec 32) :
    qrH sb sd (v4 a0 a1 a2 a3) (v4 b0 b1 b2 b3) (v4 c0 c1 c2 c3) (v4 d0 d1 d2 d3) =
      (let q0 := quarterRound a0 b0 c0 d0
       let q1 := quarterRound a1 b1 c1 d1
       let q2 := quarterRound a2 b2 c2 d2
       let q3 := quarterRound a3 b3 c3 d3
       let B := v4 q0.2.1 q1.2.1 q2.2.1 q3.2.1
       let C := v4 q0.2.2.1 q1.2.2.1 q2.2.2.1 q3.2.2.1
       let D := v4 q0.2.2.2 q1.2.2.2 q2.2.2.2 q3.2.2.2
       (v4 q0.1 q1.1 q2.1 q3.1, ext16 B B sb, ext16 C C 8, ext16 D D sd)) := by
  simp only [qrH, quarterRound, add4s_v4, v4_xor, rev32h_v4, rot12_v4, rot7_v4, tbl_rol8_v4]

theorem dbl_h (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : BitVec 32) :
    (let r := qrH 4 12 (v4 x0 x1 x2 x3) (v4 x4 x5 x6 x7) (v4 x8 x9 x10 x11) (v4 x12 x13 x14 x15)
     qrH 12 4 r.1 r.2.1 r.2.2.1 r.2.2.2) =
    (let y := innerBlock [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15]
     (v4 y[0]! y[1]! y[2]! y[3]!, v4 y[4]! y[5]! y[6]! y[7]!, v4 y[8]! y[9]! y[10]! y[11]!,
      v4 y[12]! y[13]! y[14]! y[15]!)) := by
  simp only [qrH_v4, ext16_4, ext16_8, ext16_12]
  simp only [innerBlock, qround, List.getElem!_cons_succ, List.getElem!_cons_zero, List.set_cons_succ,
    List.set_cons_zero]

theorem dblH_rows (st : List (BitVec 32)) (h : st.length = 16) : dblH (rows st) = rows (innerBlock st) := by
  rw [list16_eta st h]
  exact dbl_h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Frame
/-! # The kernels' shared frame: constants, prologue, epilogue

`kconst`: the 64 bytes of `.rodata` the kernels load first (`CONSTS`, `INC`, `ROL8`, `CLAMP`), readable
from the lent data; the `adrp`/`add` pairs that address it. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## One instruction, carrying `CodeLoaded` -/

theorem reach_stepCL {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} {s' : State} (hrun : s0.status = .Running) (hCL : p.CodeLoaded m)
    (hf : p.fetchMem m pc = some i)
    (he : execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v) = s')
    (h : p.CodeLoaded s'.mem → Reach cpu p s' Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q := by
  have hst : Step p (mkS s0 pc r sp ps m v) s' := he ▸ Step.exec (by simpa using hrun) (by simpa using hf)
  exact Reach.step hrun hf he (h (codeLoaded_steps (Steps.step hst (Steps.refl _)) hCL)) hg

/-! ## Prologue: `stp x29, x30, [sp, #-80]!; mov x29, sp; stp d8, d9, [sp, #16]; …; stp d14, d15, [sp, #64]` -/

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Frozen
attribute [-instance] _root_.Arm64.instAssociativeSepConj _root_.Arm64.instCommutativeSepConj
attribute [-simp] _root_.Arm64.Heap.disjoint_empty_left _root_.Arm64.Heap.disjoint_empty_right _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right _root_.Arm64.emp_sepConj _root_.Arm64.sepConj_assoc _root_.Arm64.sepConj_emp _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
set_option autoImplicit false
namespace AeadNoLeaksK9Kern.Frozen
open Arm64

theorem write8_cells_ne (m : Memory) (b a : BitVec 64) (v : BitVec 8) (h : a ≠ b) :
    (m.write8 b v).cells a = m.cells a := by
  unfold Memory.write8; simp [h]

theorem perm_write8 (m : Memory) (b a : BitVec 64) (v : BitVec 8) :
    (m.write8 b v).perm a = m.perm a := by
  unfold Memory.write8 Memory.rawPerm Memory.perm
  by_cases h : a = b
  · subst h
    dsimp only
    simp only [↓reduceIte]
    rcases m.cells a with _ | ⟨_ | p, _⟩ <;> rfl
  · simp [h]

theorem allPerm_iff (m : Memory) (p : Option Perm → Bool) (a : BitVec 64) (n : Nat) :
    m.allPerm p a n = true ↔ ∀ i < n, p (m.perm (a + BitVec.ofNat 64 i)) = true := by
  induction n generalizing a with
  | zero => simp [Memory.allPerm]
  | succ n ih =>
    simp only [Memory.allPerm, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hs⟩ i hi
      rcases i with _ | i
      · simpa using h0
      · have := hs i (by omega)
        have e : a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
          apply BitVec.eq_of_toNat_eq; simp; omega
        rw [e] at this
        exact this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
      have := h (i + 1) (by omega)
      have e : a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e]
      exact this


theorem KeepRx.refl (m : Memory) : KeepRx m m := fun _ _ => rfl

theorem perm_eq_of_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.perm a = m.perm a := by
  unfold Memory.perm; rw [h]

theorem KeepRx.trans {m₁ m₂ m₃ : Memory} (h₁ : KeepRx m₁ m₂) (h₂ : KeepRx m₂ m₃) : KeepRx m₁ m₃ := by
  intro a ha
  have e1 := h₁ a ha
  have hp : m₂.perm a = some Perm.rx := by rw [perm_eq_of_cells e1]; exact ha
  rw [h₂ a hp, e1]

theorem ne_of_writable {m : Memory} {a b : BitVec 64} (ha : m.perm a = some Perm.rx)
    (hb : ((fun p : Option Perm => p.w && !p.x) (m.perm b)) = true) : a ≠ b := by
  rintro rfl
  rw [ha] at hb
  simp [Option.w, Option.x, Perm.rx] at hb

theorem keep_write8 {m : Memory} {b : BitVec 64} (hb : ((fun p : Option Perm => p.w && !p.x) (m.perm b)) = true)
    (v : BitVec 8) : KeepRx m (m.write8 b v) :=
  fun a ha => write8_cells_ne m b a v (ne_of_writable ha hb)

theorem wr_at {m : Memory} {b : BitVec 64} {n : Nat} (h : m.canWrite b n = true) {i : Nat}
    (hi : i < n) : Wr m (b + BitVec.ofNat 64 i) := (allPerm_iff m _ b n).1 h i hi

theorem keep_write16 {m : Memory} {b : BitVec 64} (h : m.canWrite b 2 = true) (v : BitVec 16) :
    KeepRx m (m.write16 b v) := by
  have h0 : Wr m (b + 0#64) := wr_at h (i := 0) (by omega)
  have h1 : Wr m (b + 1#64) := wr_at h (i := 1) (by omega)
  simp only [Memory.write16]
  refine (keep_write8 h0 _).trans (keep_write8 ?_ _)
  simp only [Wr, perm_write8] at h1 ⊢; exact h1

theorem keep_write32 {m : Memory} {b : BitVec 64} (h : m.canWrite b 4 = true) (v : BitVec 32) :
    KeepRx m (m.write32 b v) := by
  have h0 : Wr m (b + 0#64) := wr_at h (i := 0) (by omega)
  have h1 : Wr m (b + 1#64) := wr_at h (i := 1) (by omega)
  have h2 : Wr m (b + 2#64) := wr_at h (i := 2) (by omega)
  have h3 : Wr m (b + 3#64) := wr_at h (i := 3) (by omega)
  simp only [Memory.write32]
  refine (keep_write8 h0 _).trans ((keep_write8 ?_ _).trans ((keep_write8 ?_ _).trans (keep_write8 ?_ _)))
  all_goals simp only [Wr, perm_write8] at *
  all_goals assumption

theorem keep_write64 {m : Memory} {b : BitVec 64} (h : m.canWrite b 8 = true) (v : BitVec 64) :
    KeepRx m (m.write64 b v) := by
  have h0 : Wr m (b + 0#64) := wr_at h (i := 0) (by omega)
  have h1 : Wr m (b + 1#64) := wr_at h (i := 1) (by omega)
  have h2 : Wr m (b + 2#64) := wr_at h (i := 2) (by omega)
  have h3 : Wr m (b + 3#64) := wr_at h (i := 3) (by omega)
  have h4 : Wr m (b + 4#64) := wr_at h (i := 4) (by omega)
  have h5 : Wr m (b + 5#64) := wr_at h (i := 5) (by omega)
  have h6 : Wr m (b + 6#64) := wr_at h (i := 6) (by omega)
  have h7 : Wr m (b + 7#64) := wr_at h (i := 7) (by omega)
  simp only [Memory.write64]
  refine (keep_write8 h0 _).trans ((keep_write8 ?_ _).trans ((keep_write8 ?_ _).trans
    ((keep_write8 ?_ _).trans ((keep_write8 ?_ _).trans ((keep_write8 ?_ _).trans
    ((keep_write8 ?_ _).trans (keep_write8 ?_ _)))))))
  all_goals simp only [Wr, perm_write8] at *
  all_goals assumption

theorem perm_writeSized (m : Memory) (sz : MemWidth) (b v : BitVec 64) :
    (m.writeSized sz b v).perm = m.perm := by
  funext a
  cases sz <;> simp only [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64, perm_write8]

theorem keep_writeSized {m : Memory} {sz : MemWidth} {b : BitVec 64} (h : m.canWrite b sz.bytes = true)
    (v : BitVec 64) : KeepRx m (m.writeSized sz b v) := by
  cases sz
  · exact keep_write8 (by simpa [Memory.canWrite, Memory.allPerm] using h) _
  · exact keep_write16 h _
  · exact keep_write32 h _
  · exact keep_write64 h _


theorem allPerm_congr {m m' : Memory} (h : m'.perm = m.perm) (p : Option Perm → Bool) (a : BitVec 64)
    (n : Nat) : m'.allPerm p a n = m.allPerm p a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, h, ih]

theorem foldl_write_keep (sz : MemWidth) (addr : Nat → BitVec 64) (val : Nat → BitVec 64) (l : List Nat) :
    ∀ (m : Memory), (∀ k ∈ l, m.canWrite (addr k) sz.bytes = true) →
      KeepRx m (l.foldl (fun m k => m.writeSized sz (addr k) (val k)) m) := by
  induction l with
  | nil => intro m _; exact KeepRx.refl _
  | cons k l ih =>
    intro m hl
    simp only [List.foldl_cons]
    refine (keep_writeSized (hl k (by simp)) _).trans (ih _ fun k' hk' => ?_)
    have e : (m.writeSized sz (addr k) (val k)).canWrite (addr k') sz.bytes = m.canWrite (addr k') sz.bytes :=
      allPerm_congr (perm_writeSized m sz _ _) _ _ _
    rw [e]; exact hl k' (by simp [hk'])

theorem canWrite_sub {m : Memory} {ea : BitVec 64} {e n : Nat} (h : m.canWrite ea (n * e) = true)
    {k : Nat} (hk : k < n) : m.canWrite (ea + BitVec.ofNat 64 (k * e)) e = true := by
  refine (allPerm_iff m _ _ e).2 fun i hi => ?_
  have := wr_at h (i := k * e + i) (by
    have : (k + 1) * e ≤ n * e := Nat.mul_le_mul_right e hk
    rw [Nat.add_mul] at this; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact this

theorem foldl_mem (F : State → Nat → State) (hF : ∀ acc k, (F acc k).mem = acc.mem) (l : List Nat) :
    ∀ s : State, (l.foldl F s).mem = s.mem := by
  induction l with
  | nil => intro s; rfl
  | cons k l ih => intro s; simp only [List.foldl_cons]; rw [ih, hF]

theorem advancePC_mem (s : State) : s.advancePC.mem = s.mem := rfl
theorem writeReg64_mem (s : State) (r : Reg) (v : BitVec 64) : (s.writeReg64 r v).mem = s.mem := by
  cases r <;> rfl
theorem setMem_mem (s : State) (m : Memory) : (s.setMem m).mem = m := rfl

theorem lane_keep (i : V2.SimdLaneInstr) (s : State) : KeepRx s.mem (V2.execSimdLane i s).mem := by
  unfold V2.execSimdLane
  dsimp only
  repeat' split
  all_goals first | exact KeepRx.refl _ | skip
  all_goals
    first
    | (repeat rw [advancePC_mem]
       repeat rw [writeReg64_mem]
       rw [foldl_mem _ ?_]
       · exact KeepRx.refl _
       · intro acc k; rfl)
    | (repeat rw [advancePC_mem]
       repeat rw [writeReg64_mem]
       rw [setMem_mem]
       refine foldl_write_keep _ _ _ _ _ fun k hk => ?_
       exact canWrite_sub (by simpa using ‹¬(!s.mem.canWrite _ _) = true›) (List.mem_range.1 hk))
    | skip


/-! ## The other extension groups write no memory -/

theorem fin_mem (s : State) (rd : BitVec 5) (res : BitVec 128) (f : BitVec 32) :
    (V2.SimdScalar.finish s rd res f).mem = s.mem := rfl
theorem undef_mem (s : State) (w : String) : (V2.SimdScalar.undefinedFields s w).mem = s.mem := rfl
theorem finEx_mem (s : State) (rd : BitVec 5) (e : Nat) (r : Except String (BitVec 128))
    (f : Option (BitVec 32)) : (V2.SimdScalar.finishExcept s rd e r f).mem = s.mem := by
  unfold V2.SimdScalar.finishExcept; split <;> rfl

theorem shiftImm_mem (u : Bool) (immh : BitVec 4) (immb : BitVec 3) (op : BitVec 5) (rn rd : BitVec 5)
    (s : State) : (V2.SimdScalar.execShiftImm u immh immb op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execShiftImm
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem threeSame_mem (u : Bool) (size : BitVec 2) (rm op rn rd : BitVec 5) (s : State) :
    (V2.SimdScalar.execThreeSame u size rm op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execThreeSame
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem threeDiff_mem (size : BitVec 2) (rm : BitVec 5) (op : BitVec 4) (rn rd : BitVec 5) (s : State) :
    (V2.SimdScalar.execThreeDiff size rm op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execThreeDiff
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem twoReg_mem (u : Bool) (size : BitVec 2) (op rn rd : BitVec 5) (s : State) :
    (V2.SimdScalar.execTwoRegMisc u size op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execTwoRegMisc
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem pairwise_mem (size : BitVec 2) (op rn rd : BitVec 5) (s : State) :
    (V2.SimdScalar.execPairwise size op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execPairwise
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem scalar_mem (i : V2.SimdScalar.Instr) (s : State) : (V2.SimdScalar.exec i s).mem = s.mem := by
  cases i <;> simp only [V2.SimdScalar.exec] <;> split
  all_goals first
    | exact shiftImm_mem _ _ _ _ _ _ _ | exact threeSame_mem _ _ _ _ _ _ _
    | exact threeDiff_mem _ _ _ _ _ _ | exact twoReg_mem _ _ _ _ _ _ | exact pairwise_mem _ _ _ _ _
    | rfl

theorem elem_mem (i : V2.SimdElem.Instr) (s : State) : (V2.SimdElem.exec i s).mem = s.mem := by
  unfold V2.SimdElem.exec
  dsimp only
  split <;> rfl

theorem sm_mem (i : V2.CryptoSm.Instr) (s : State) : (V2.CryptoSm.exec i s).mem = s.mem := by
  unfold V2.CryptoSm.exec
  cases i <;> rfl

theorem keep_of_eq {m m' : Memory} (h : m' = m) : KeepRx m m' := by subst h; exact KeepRx.refl _

theorem isa_keep (i : V2.isa.Instr) (s : State) : KeepRx s.mem (V2.isa.exec i s).mem := by
  rcases i with (i | i) | (i | i)
  · exact keep_of_eq (scalar_mem i s)
  · exact keep_of_eq (elem_mem i s)
  · exact lane_keep i s
  · exact keep_of_eq (sm_mem i s)


/-! ## One v2 step keeps the code loaded -/

theorem cl_of_keepRx {p : Program} {m m' : Memory} (h : p.CodeLoaded m) (hk : KeepRx m m') :
    p.CodeLoaded m' := by
  unfold Program.CodeLoaded at h ⊢
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h.2.2 i hi
  have hcl := hk _ e2
  simp only [Memory.read8, Memory.perm, Memory.isLazyFree, hcl] at e1 e2 e3 ⊢
  exact ⟨e1, e2, e3⟩

theorem cl_of_keepsFrozen {p : Program} {m m' : Memory} (h : p.CodeLoaded m)
    (hk : m.KeepsFrozen m') : p.CodeLoaded m' := by
  unfold Program.CodeLoaded at h ⊢
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨hb, hp, hlf⟩ := h.2.2 i hi
  have hf : m.Frozen (p.base + BitVec.ofNat 64 i) := by
    unfold Memory.Frozen; rw [hp]; rfl
  obtain ⟨hb', hp', hlf', _⟩ := hk _ hf
  exact ⟨hb'.trans hb, hp'.trans hp, hlf'.trans hlf⟩

theorem fetch_base {p : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : V2.fetchMem V2.isa p m pc = some (.base i)) : p.fetchMem m pc = some i := by
  unfold V2.fetchMem at h
  unfold Program.fetchMem
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · unfold V2.decode at h
        rename_i h1 h2 h3
        simp only [h1, h2, h3, if_false, Bool.false_eq_true, Bool.not_eq_true] at *
        revert h
        cases hd : Arm64.decode (m.read32 pc) with
        | none => simp
        | some j => intro h; simp at h; simp [h]

theorem execBase_cases (cpu : V2.Cpu) (p : Program) (i : Instr) (s : State) :
    (V2.execBase cpu p i s).mem = s.mem ∨ V2.execBase cpu p i s = p.evalInst i s := by
  unfold V2.execBase
  split
  · split
    · split
      · left; show ((s.writeReg64 _ cpu.midr).advancePC).mem = s.mem
        rw [advancePC_mem, writeReg64_mem]
      · left; rfl
    · right; rfl
  · right; rfl

theorem step_cl {cpu : V2.Cpu} {p : Program} {s s' : State} (h : V2.Step V2.isa cpu p s s')
    (p' : Program) (hL : p'.CodeLoaded s.mem) : p'.CodeLoaded s'.mem := by
  cases h with
  | exec hr hf =>
    rename_i d
    unfold V2.execDecoded
    split
    · cases d with
      | base i =>
        have hst : Step p s (p.evalInst i s) := Step.exec hr (fetch_base hf)
        show p'.CodeLoaded (V2.execBase cpu p i s).mem
        rcases execBase_cases cpu p i s with h | h
        · rw [h]; exact hL
        · rw [h]; exact Arm64Facts.steps_codeLoaded_v2 (Steps.step hst (Steps.refl _)) hL
      | ext i => exact cl_of_keepRx hL (isa_keep i s)
    · exact hL
  | halt_unmapped hr hf he => exact hL
  | externHook hr he hk hs => exact cl_of_keepsFrozen hL hk
  | extern_fault hr he hn => exact hL

theorem steps_cl {cpu : V2.Cpu} {p : Program} {s s' : State} (h : V2.Steps V2.isa cpu p s s')
    (p' : Program) (hL : p'.CodeLoaded s.mem) : p'.CodeLoaded s'.mem := by
  induction h with
  | refl _ => exact hL
  | step h1 _ ih => exact ih (step_cl h1 p' hL)

end AeadNoLeaksK9Kern.Frozen
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.PolyMath
/-! # Poly1305 message accounting for the AEAD kernels

`accumulate` (RFC 8439's loop) over a message cut into 16-byte blocks, the AEAD's padded message,
and the final reduction modulo `2^130 - 5`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open ChachaPolyBoringssl Poly1305Boringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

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

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Within
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern.W

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksK9Fw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- `UserSpace.range_of_owns`, proved here. -/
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

theorem heapOk_empty : UserSpace.HeapOk Heap.empty := by
  intro a h
  rcases h with h | h <;> simp [Heap.empty] at h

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

theorem within_elim (P : SepProp) : UserSpace.within P ⊢ P := fun _ h => h.1


theorem Bnd_sep {P Q : SepProp} (hp : Bnd P) (hq : Bnd Q) : Bnd (P ∗ Q) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp', hq'⟩ := SepProp.holds_sepConj_iff.mp hh
  exact heapOk_union.mpr ⟨hp _ hp', hq _ hq'⟩

theorem Bnd_emp : Bnd emp := by
  intro h hh
  rw [hh]; exact heapOk_empty

theorem Range_add_ofNat {a : BitVec 64} {n o k : Nat} (h : UserSpace.Range a n) (hk : o + k ≤ n) :
    UserSpace.Range (a + BitVec.ofNat 64 o) k := by
  unfold UserSpace.Range at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 := a.isLt
  have : o % 2 ^ 64 = o := Nat.mod_eq_of_lt (by omega)
  rw [this, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Addr_of_range {a : BitVec 64} {n : Nat} (h : UserSpace.Range a n) (hn : 0 < n) :
    UserSpace.Addr a := by
  unfold UserSpace.Range at h; unfold UserSpace.Addr; omega

theorem heapOk_singleton (a : BitVec 64) (b : BitVec 8) (h : UserSpace.Addr a) :
    UserSpace.HeapOk (Heap.singleton a b) := by
  intro x hx
  simp only [Heap.singleton] at hx
  by_cases e : x = a
  · rw [e]; exact h
  · simp [e] at hx

theorem heapOk_singletonRO (a : BitVec 64) (b : BitVec 8) (h : UserSpace.Addr a) :
    UserSpace.HeapOk (Heap.singletonRO a b) := by
  intro x hx
  simp only [Heap.singletonRO] at hx
  by_cases e : x = a
  · rw [e]; exact h
  · simp [e] at hx

theorem Bnd_bytes : ∀ (bs : List (BitVec 8)) (a : BitVec 64), UserSpace.Range a bs.length →
    Bnd (a ↦ₛ bs)
  | [], a, _ => by
    unfold pointsToBytes; exact Bnd_emp
  | b :: bs, a, h => by
    unfold pointsToBytes
    refine Bnd_sep ?_ (Bnd_bytes bs (a + 1#64) ?_)
    · intro x hx
      have : x = Heap.singleton a b := hx
      rw [this]
      exact heapOk_singleton _ _ (Addr_of_range h (by simp))
    · have := Range_add_ofNat h (o := 1) (k := bs.length) (by simp only [List.length_cons]; omega)
      simpa using this

theorem Bnd_bytesRO : ∀ (bs : List (BitVec 8)) (a : BitVec 64), UserSpace.Range a bs.length →
    Bnd (a ↦ᵣ bs)
  | [], a, _ => by
    unfold pointsToBytesRO; exact Bnd_emp
  | b :: bs, a, h => by
    unfold pointsToBytesRO
    refine Bnd_sep ?_ (Bnd_bytesRO bs (a + 1#64) ?_)
    · intro x hx
      have : x = Heap.singletonRO a b := hx
      rw [this]
      exact heapOk_singletonRO _ _ (Addr_of_range h (by simp))
    · have := Range_add_ofNat h (o := 1) (k := bs.length) (by simp only [List.length_cons]; omega)
      simpa using this

theorem Bnd_bytes' : ∀ (bs : List (BitVec 8)) (a : BitVec 64),
    (0 < bs.length → UserSpace.Range a bs.length) → Bnd (a ↦ₛ bs)
  | [], a, _ => by
    unfold pointsToBytes; exact Bnd_emp
  | b :: bs, a, h => Bnd_bytes _ a (h (by simp))

theorem Bnd_bytesIn' (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8))
    (h : 0 < bs.length → UserSpace.Range a bs.length) : Bnd (bytesIn ro a bs) := by
  unfold bytesIn; cases ro
  · exact Bnd_bytes' bs a h
  · cases bs with
    | nil => unfold pointsToBytesRO; exact Bnd_emp
    | cons b bs => exact Bnd_bytesRO _ a (h (by simp))

theorem within_pre {P F : SepProp} {m : Memory} (hb : Bnd P) (h : m ⊨ P ∗ F) :
    m ⊨ UserSpace.within P ∗ F := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, hp, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ⟨_, SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hp, hb _ hp⟩, hf⟩, hm⟩

theorem unwithin {X R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within X ∗ R) : m ⊨ X ∗ R :=
  sat_sep_mono h (within_elim X)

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


theorem sepAll_cons (p : SepProp) (ps : List SepProp) : sepAll (p :: ps) = p ∗ sepAll ps := by
  cases ps with
  | nil => simp only [sepAll]; rw [sepConj_emp]
  | cons q qs => rfl

theorem Bnd_sepAll_map {β : Type} (l : List β) (g : β → BitVec 64) (f : β → List (BitVec 8))
    (h : ∀ d ∈ l, 0 < (f d).length → UserSpace.Range (g d) (f d).length) :
    Bnd (sepAll (l.map fun d => g d ↦ᵣ f d)) := by
  induction l with
  | nil => simp only [List.map_nil, sepAll]; exact Bnd_emp
  | cons d l ih =>
    simp only [List.map_cons, sepAll_cons]
    refine Bnd_sep ?_ (ih fun e he => h e (List.mem_cons_of_mem _ he))
    cases hf : f d with
    | nil => simp only [pointsToBytesRO]; exact Bnd_emp
    | cons b bs =>
      refine Bnd_bytesRO _ _ ?_
      have := h d (List.mem_cons_self) (by rw [hf]; simp)
      rwa [hf] at this

theorem rng_bytesRO {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (a ↦ᵣ bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact range_of_owns' hok hn (bytesRO_phys bs a h₁ hp)

theorem rng_sepAll_map {β : Type} (l : List β) (g : β → BitVec 64) (f : β → List (BitVec 8))
    {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (sepAll (l.map fun d => g d ↦ᵣ f d)) ∗ F) :
    ∀ d ∈ l, 0 < (f d).length → UserSpace.Range (g d) (f d).length := by
  induction l generalizing F with
  | nil => intro d hd; simp at hd
  | cons d l ih =>
    simp only [List.map_cons, sepAll_cons] at h
    have h2 := within_split' h
    intro e he hl
    rcases List.mem_cons.mp he with rfl | he
    · exact rng_bytesRO (Satisfies.of_eq h2 rfl) hl
    · exact ih (F := (UserSpace.within (g d ↦ᵣ f d)) ∗ F)
        (Satisfies.of_eq h2 (by ac_rfl)) e he hl

/-- The read-only data of the library is below `2^48`, from `within` at an entry. -/
theorem bnd_roData {pl : Placement} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (roData pl) ∗ F) : Bnd (roData pl) := by
  unfold roData at *
  exact Bnd_sepAll_map _ _ _ (rng_sepAll_map _ _ _ h)

theorem Bnd_pure_sep {p : Prop} {Q : SepProp} (h : p → Bnd Q) : Bnd (⌜p⌝ ∗ Q) := by
  intro x hx
  obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hx
  have e1 : h₁ = Heap.empty := hp.1
  rw [e1, Heap.union_empty_left]
  exact h hp.2 _ hq

theorem within_rest {A B R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (A ∗ B) ∗ R) :
    m ⊨ UserSpace.within B ∗ (UserSpace.within A ∗ R) :=
  Satisfies.of_eq (within_split' h) (by ac_rfl)

theorem wl {A B R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (A ∗ B) ∗ R) :
    ∃ F : SepProp, m ⊨ UserSpace.within A ∗ F := ⟨_, within_split' h⟩

theorem wr {A B R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (A ∗ B) ∗ R) :
    ∃ F : SepProp, m ⊨ UserSpace.within B ∗ F := ⟨_, within_rest h⟩

end AeadNoLeaksK9Kern.W
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.HashAdCall
/-! # The kernels' call to `.Lpoly_hash_ad_internal`

`bl` at text offset `Fo` (a pc-relative word, no relocation) to the helper at text `0x2e80`
(`hashAdAddr`, 320 bytes before `chacha20_poly1305_seal`), through the sibling statement
`codeOk_poly_hash_ad_internal_v2`: the AD `bytesIn ro x3 ad` and the lent data are passed and given back,
the accumulator advances by `ad ++ pad16 ad`, registers outside `hashAdWrites` and vector registers
other than `v20` are kept. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem hashAdAddr_base (pl : Placement) : hashAdAddr pl = pl.base + BitVec.ofNat 64 11904 := by
  have hl : lookup "chacha20_poly1305_seal" bsslAeadText.symbols = some 12224 := by
    unfold bsslAeadText; decide +kernel
  unfold hashAdAddr
  rw [fnAddr_of hl]
  bv_omega

/-- The call: from the `bl` at text offset `Fo` to the instruction after it, with the
contract of `.Lpoly_hash_ad_internal`. -/
theorem hashAd_call {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    (hE : EnvOk cpu env ex) {Fo : Nat} {w : BitVec 32} {off : BitVec 64}
    (S : Slice Fo [w]) (hr : bsslAeadText.relocAt? Fo = none) (hFo : Fo % 4 = 0 ∧ Fo + 4 ≤ 28888)
    (hd : decode w = some (.bl off)) (ht : BitVec.ofNat 64 Fo + off = BitVec.ofNat 64 11904)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P env.pl ex).CodeLoaded m) (hal : sp &&& 0b1111#64 = 0#64)
    {ro : Bool} {ad : List (BitVec 8)} {F : SepProp}
    (h4 : (r 4#5).toNat = ad.length)
    (hcl : clamp ((r 16#5).toNat + 2 ^ 64 * (r 17#5).toNat) = (r 16#5).toNat + 2 ^ 64 * (r 17#5).toNat)
    (h15 : r 15#5 = 1#64) (h10 : (r 10#5).toNat ≤ 4)
    (hB : W.Bnd (bytesIn ro (r 3#5) ad ∗ Lent env.pl))
    (hm : m ⊨ (bytesIn ro (r 3#5) ad ∗ Lent env.pl) ∗ F)
    (h : ∀ (sb : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory) (v' : BitVec 5 → BitVec 128),
      sb.status = .Running → (P env.pl ex).CodeLoaded m' →
      (r' 10#5).toNat ≤ 4 →
      acc3 (r' 8#5) (r' 9#5) (r' 10#5) % p1305 =
        accumulate ((r 16#5).toNat + 2 ^ 64 * (r 17#5).toNat) (acc3 (r 8#5) (r 9#5) (r 10#5))
          (ad ++ pad16 ad) % p1305 →
      (∀ i : BitVec 5, i.toNat ∉ hashAdWrites →
        r' i = upd r 30#5 (env.pl.base + BitVec.ofNat 64 Fo + 4#64) i) →
      (∀ i : BitVec 5, i ≠ 20#5 → v' i = v i) →
      (m' ⊨ (bytesIn ro (r 3#5) ad ∗ Lent env.pl) ∗ F) →
      Reach cpu (P env.pl ex)
        (mkS sb (env.pl.base + BitVec.ofNat 64 Fo + 4#64) r' sp ps' m' v') Q) :
    Reach cpu (P env.pl ex) (mkS s0 (env.pl.base + BitVec.ofNat 64 Fo) r sp ps m v) Q := by
  have hP := placeable hE
  have hf : (P env.pl ex).fetchMem m (env.pl.base + BitVec.ofNat 64 Fo) = some (.bl off) := by
    have := fetch_slice hP hCL S 0 Fo (w := w) rfl ⟨by simp, hFo.1, hFo.2⟩ hr hd
    exact this
  refine reach_stepCL hrun hCL hf (ex_bl off) ?_
  intro _
  have htgt : env.pl.base + BitVec.ofNat 64 Fo + off = hashAdAddr env.pl := by
    rw [hashAdAddr_base, BitVec.add_assoc, ht]
  have rd : ∀ i : BitVec 5, i ≠ 31#5 → i ≠ 30#5 →
      (mkS s0 (env.pl.base + BitVec.ofNat 64 Fo + off)
        (upd r 30#5 (env.pl.base + BitVec.ofNat 64 Fo + 4#64)) sp ps m v).readReg64 (.gpr i) = r i := by
    intro i h1 h2
    rw [mkS_readGpr, if_neg h1, upd_ne _ _ h2]
  have hw : m ⊨ UserSpace.within (hashAdSpec.pre (ro, ad)
      (mkS s0 (env.pl.base + BitVec.ofNat 64 Fo + off)
        (upd r 30#5 (env.pl.base + BitVec.ofNat 64 Fo + 4#64)) sp ps m v) ∗ Lent env.pl) ∗ F := by
    simp only [hashAdSpec, rOf]
    rw [rd 3#5 (by decide) (by decide), rd 4#5 (by decide) (by decide), rd 10#5 (by decide) (by decide),
      rd 15#5 (by decide) (by decide), rd 16#5 (by decide) (by decide), rd 17#5 (by decide) (by decide)]
    refine W.within_pre ?_ ?_
    · rw [sepConj_assoc]; exact W.Bnd_pure_sep fun _ => hB
    · rw [sepConj_assoc, sepConj_assoc, sat_pure_sep]
      rw [sepConj_assoc] at hm
      exact ⟨⟨h4, hcl, h15, h10⟩, hm⟩
  have hpan : ∀ x s s', (hashAdSpec).onPanic x s s' = ⌜False⌝ := fun _ _ _ => rfl
  have hexit : ∀ x c s s', (hashAdSpec).onExit x c s s' = ⌜False⌝ := fun _ _ _ _ => rfl
  have hoom : ∀ x s s', (hashAdSpec).onOom x s s' = ⌜False⌝ := fun _ _ _ => rfl
  refine call_codeOk (spec := fun _ _ => hashAdSpec.keepsTrace) (ro, ad)
    AeadNoLeaksBoringssl.codeOk_poly_hash_ad_internal hE hpan hexit hoom htgt F hrun hal hCL ?_ hw ?_ ?_
  · exact fun sf hs => Frozen.steps_cl hs _ hCL
  · intro sf hpost
    simp only [Spec.keepsTrace] at hpost
    rw [sepConj_assoc, sat_pure_sep] at hpost
    exact hpost.1
  intro sf hret hpost
  have e : mkS sf sf.pc sf.regs.regs sf.sp sf.pstate sf.mem sf.vregs.regs = sf := mkS_self sf
  rw [hret.pc, hret.sp, upd_same] at e
  rw [← e]
  simp only [Spec.keepsTrace] at hpost
  rw [sepConj_assoc, sat_pure_sep] at hpost
  replace hpost := hpost.2
  simp only [hashAdSpec] at hpost
  rw [sepConj_assoc, sat_pure_sep] at hpost
  obtain ⟨⟨p10, pacc, pregs, pv⟩, hm'⟩ := hpost
  have rf : ∀ i : BitVec 5, i ≠ 31#5 → sf.readReg64 (.gpr i) = sf.regs.regs i :=
    fun i hi => readGpr_eq sf i hi
  rw [rd 3#5 (by decide) (by decide)] at hm'
  rw [rf 10#5 (by decide)] at p10
  simp only [accOf, rOf] at pacc
  rw [rf 8#5 (by decide), rf 9#5 (by decide), rf 10#5 (by decide), rd 8#5 (by decide) (by decide),
    rd 9#5 (by decide) (by decide), rd 10#5 (by decide) (by decide), rd 16#5 (by decide) (by decide),
    rd 17#5 (by decide) (by decide)] at pacc
  exact h sf _ _ _ _ hret.running hret.code p10 pacc (fun i hi => pregs i hi) (fun i hi => pv i hi)
    (Satisfies.of_eq hm' (by ac_rfl))

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Run
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AeadNoLeaksK9Kern

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem gate_of_ok {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {is : List Instr}
    (h : gateOk is = true) : ∀ i ∈ is, Gate cpu i := by
  intro i hi
  simp only [gateOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h i hi
  refine Gate.of_has hcpu (fun b hb => ?_) (fun rt hrt => ?_)
  · simpa using h1 b hb
  · subst hrt; simp [noMidr] at h2

/-! ## `Good` per instruction shape -/

theorem good_pure {i : Instr}
    (h : ∀ (svc : State → State) (s : State),
      execInstWithSvc svc i s = eff i s ∧ (eff i s).status = s.status ∧ (eff i s).pc = s.pc + 4#64) :
    Good i := fun svc s _ => h svc s

theorem good_nil : ∀ i ∈ ([] : List Instr), Good i := fun _ h => absurd h (List.not_mem_nil)

theorem good_cons {a : Instr} {l : List Instr} (h : Good a) (t : ∀ i ∈ l, Good i) :
    ∀ i ∈ a :: l, Good i := List.forall_mem_cons.mpr ⟨h, t⟩

/-- A block: the words `W` at offset `F` of the text decode to `is`, and none is relocated. -/
theorem fetch_block {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true) :
    ∀ (m : Memory) (k : Nat) (h : k < is.length), (P pl ex).CodeLoaded m →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) = some is[k] := by
  intro m k hk hCL
  have hl : W.length = is.length := by simpa using congrArg List.length hd
  have hkW : k < W.length := by omega
  have hdk : decode W[k] = some is[k] := by
    have := congrArg (fun l => l[k]?) hd
    simpa [List.getElem?_map, hkW, hk] using this
  have hb : F + 4 * k + 4 ≤ 28888 := by omega
  have h1 : F ≤ F + 4 * k := by omega
  have h2 : F + 4 * k < F + 4 * W.length := by omega
  have hn : bsslAeadText.relocAt? (F + 4 * k) = none :=
    relocAt_none_of_range (len := 4 * W.length) hrel h1 h2
  rw [pc_add]
  exact fetch_slice hP hCL S k (F + 4 * k) (List.getElem?_eq_getElem hkW) ⟨rfl, by omega, hb⟩ hn hdk


/-! ## Permissions survive stores -/

theorem Mono.refl (m : Memory) : Mono m m := fun _ _ => ⟨id, id⟩

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

theorem Sim.nil (B : List (BitVec 5)) (d : BitVec 5 → Nat) : Sim B [] d d [] := ⟨rfl, rfl⟩

theorem Sim.cons {B : List (BitVec 5)} {i : Instr} {is : List Instr} {d d1 d' : BitVec 5 → Nat}
    {a1 a2 : List Acc} (h : One B i d d1 a1) (t : Sim B is d1 d' a2) :
    Sim B (i :: is) d d' (a1 ++ a2) := ⟨d1, a1, a2, h, t, rfl⟩

theorem sim_chain {B : List (BitVec 5)} {Q : State → Prop} {s0 : State} :
    ∀ (is : List Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) (s : State),
      Sim B is d d' acc → (∀ a ∈ acc, Perm0 s0 a) → Rel B s0 d s →
      (Rel B s0 d' (runI is s) → Q (runI is s)) → chain Q is s
  | [], d, d', acc, s, h, _, hr, hq => by
    obtain ⟨rfl, -⟩ := h; exact hq hr
  | i :: is, d, d', acc, s, h, hp, hr, hq => by
    obtain ⟨d1, a1, a2, h1, h2, rfl⟩ := h
    obtain ⟨hok, hr1⟩ := h1 s0 s hr (fun a ha => hp a (List.mem_append_left _ ha))
    exact ⟨hok, sim_chain is d1 d' a2 (eff i s) h2 (fun a ha => hp a (List.mem_append_right _ ha))
      hr1 hq⟩

/-- A pure instruction keeps memory, `sp` and the base registers. -/
theorem one_pure {B : List (BitVec 5)} {i : Instr} {d : BitVec 5 → Nat}
    (hok : ∀ s : State, Ok i s)
    (h : ∀ s : State, (eff i s).sp = s.sp ∧ (eff i s).mem = s.mem)
    (hr : ∀ s : State, ∀ n ∈ B, (eff i s).regs.regs n = s.regs.regs n) : One B i d d [] := by
  intro s0 s r _
  refine ⟨hok s, ⟨fun n hn => by rw [hr s n hn]; exact r.regs n hn, ?_, ?_, ?_⟩⟩
  · rw [(h s).1]; exact r.sp
  · have := r.al; unfold State.spAligned at this ⊢; rw [(h s).1]; exact this
  · rw [(h s).2]; exact r.mono

theorem rel_self (B : List (BitVec 5)) (s : State) (h : s.spAligned = true) :
    Rel B s (fun _ => 0) s :=
  ⟨fun _ _ => by simp, rfl, h, Mono.refl _⟩

/-! ## The plain kernels' extra shapes -/

/-! ## The ChaCha20-Poly1305 kernels' extra shapes

Base-register offsets are natural numbers read modulo `2^64` (`BitVec.ofNat 64`): a decrement
(`sub xn, xn, #imm`, `ldrb wt, [xn, #-1]!`) adds `2^64 - imm` and reduces modulo `2^64`. -/

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Run2
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- `reach_chain`, handing the continuation the status, `pc` and the loaded code. -/
theorem reach_chain' {cpu : V2.Cpu} {p : Program} {Q : State → Prop} :
    ∀ (is : List Instr) (s : State), (∀ i ∈ is, Good i) → (∀ i ∈ is, Gate cpu i) →
      s.status = .Running →
      p.CodeLoaded s.mem →
      (∀ (m : Memory) (k : Nat) (h : k < is.length), p.CodeLoaded m →
        p.fetchMem m (s.pc + BitVec.ofNat 64 (4 * k)) = some is[k]) →
      chain (fun s' => s'.status = .Running → s'.pc = s.pc + BitVec.ofNat 64 (4 * is.length) →
        p.CodeLoaded s'.mem → Reach cpu p s' Q) is s → Reach cpu p s Q
  | [], s, _, _, hrun, hCL, _, hc => hc hrun (by simp) hCL
  | i :: is, s, hg, hgt, hrun, hCL, hf, hc => by
    obtain ⟨hok, hc⟩ := hc
    obtain ⟨he, hst, hpc⟩ := hg i (List.mem_cons_self ..) (evalSvc p.svc) s hok
    have h0 : p.fetchMem s.mem s.pc = some i := by
      have := hf s.mem 0 (by simp) hCL
      simpa using this
    have hstep : Step p s (eff i s) := he ▸ Step.exec hrun h0
    have hCL' : p.CodeLoaded (eff i s).mem :=
      codeLoaded_steps (Steps.step hstep (Steps.refl _)) hCL
    refine Reach.exec hrun h0 (hgt i (List.mem_cons_self ..)) ?_
    rw [he]
    have e : ∀ k, s.pc + 4#64 + BitVec.ofNat 64 (4 * k) = s.pc + BitVec.ofNat 64 (4 * (k + 1)) := by
      intro k
      rw [BitVec.add_assoc, show 4 * (k + 1) = 4 + 4 * k by omega, BitVec.ofNat_add]
    refine reach_chain' is (eff i s) (fun j hj => hg j (List.mem_cons_of_mem _ hj))
      (fun j hj => hgt j (List.mem_cons_of_mem _ hj))
      (by rw [hst]; exact hrun) hCL' (fun m k hk hm => ?_) ?_
    · have := hf m (k + 1) (by simpa using hk) hm
      rw [hpc, e]
      simpa using this
    · rw [hpc, e]
      exact hc

/-- Run the block at offset `F` and continue. -/
theorem reach_block' {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hg : ∀ i ∈ is, Good i) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true)
    {s : State} {Q : State → Prop} (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 F)
    (hc : chain (fun s' => s'.status = .Running →
      s'.pc = pl.base + BitVec.ofNat 64 (F + 4 * is.length) →
      (P pl ex).CodeLoaded s'.mem → Reach cpu (P pl ex) s' Q) is s)
    (hgk : gateOk is = true := by decide +kernel) : Reach cpu (P pl ex) s Q := by
  refine reach_chain' is s hg (gate_of_ok hcpu hgk) hrun hCL
    (fun m k h hm => hpc ▸ fetch_block hP S hd hF hlen hrel m k h hm) ?_
  have e : s.pc + BitVec.ofNat 64 (4 * is.length) =
      pl.base + BitVec.ofNat 64 (F + 4 * is.length) := by rw [hpc, pc_add]
  rw [e]
  exact hc

/-- One instruction fetched from the text at offset `F`. -/
theorem fetch1 {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {F : Nat} {w : BitVec 32} (S : Slice F [w])
    {i : Instr} (hd : decode w = some i) (hF : F % 4 = 0) (hlen : F + 4 ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 ≤ r.off)) = true) {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F) = some i := by
  have := fetch_block (ex := ex) hP S (is := [i]) (by simp [hd]) hF hlen hrel m 0 (by simp) hCL
  simpa using this

/-- A conditional branch. -/
theorem reach_bcond {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {c : CondCode} {off : BitVec 64}
    (hrun : s.status = .Running) (f : p.fetchMem s.mem s.pc = some (.bCond c off))
    (k : Reach cpu p { s with pc := if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64 } Q) :
    Reach cpu p s Q := by
  rw [← mkS_self s]
  refine Reach.mk hrun f ?_
  rw [ex_bcond]
  exact k

/-- An unconditional branch. -/
theorem reach_b {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {off : BitVec 64}
    (hrun : s.status = .Running) (f : p.fetchMem s.mem s.pc = some (.b off))
    (k : Reach cpu p { s with pc := s.pc + off } Q) : Reach cpu p s Q := by
  rw [← mkS_self s]
  refine Reach.mk hrun f ?_
  rw [ex_b]
  exact k

/-! ## The signed conditions after `cmp a, b` -/

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Sym
/-! # The symbolic executor of the ChaCha20-Poly1305 kernels

`T.run is T.init` executes the instruction list `is` symbolically (by evaluation, `decide +kernel`):
the result `σ` holds, for each register, an expression (`T.E` for vector, `T.A` for general
registers) over the entry state, the memory as a chain of stores (`T.M`), and the flags.
`T.run_agree` (soundness): `T.Agree s (runI is s) σ`, i.e. every register of the state after the
block (`runI`, the success branch of every memory access) is the denotation of its expression.

The denotations use the named operations of `Ops.lean` (`add4s`, `rev32h`, `sli4s`, `tbl1`,
`mulLo`, `umulh`, `adcV`, `adcC`, ...) and BitVec `^^^ &&& ||| ~~~ + - >>>`, plus the few
operations below that `Ops.lean` lacks (`extr64`, `cselF`, `ldb`, `umovW`, `insE`).

**Flags and carries.** `σ.f = some (x, y, c)` means the flags are those of
`AddWithCarry64 x y c` (`ADDS x, y`: `(x, y, false)`; `SUBS x, y`: `(x, ~~~y, true)`;
`ADCS x, y`: `(x, y, carry-in)`; `SBCS x, y`: `(x, ~~~y, carry-in)`); `none`: the entry flags.
A carry-in is a `T.C`: a literal, the entry carry, or `carry x y c` (the carry out of
`AddWithCarry64 x y c`, denoted `adcC`). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open Arm64 AeadNoLeaksK9Fw

/-! ## Operations not in `Ops.lean` -/

namespace T

theorem agree_init (s : State) : Agree s s init :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩

section
variable {s0 s : State} {σ : SSt}

theorem cin_ok (h : Agree s0 s σ) : s.pstate.c = σ.cin.den s0 := by
  rw [h.f]
  unfold SSt.cin flagsDen
  rcases σ.f with _ | ⟨x, y, c⟩ <;> rfl

theorem rdX_ok (h : Agree s0 s σ) {r : Reg} {a : A} (e : rdX σ r = some a) : s.readReg64 r = a.den s0 := by
  cases r with
  | gpr n =>
    simp only [rdX] at e
    split at e
    · cases e
    · rename_i hn
      cases e
      rw [AeadNoLeaksK9Fw.readGpr_eq s n hn]; exact h.x n
  | xzr => cases e; rfl
  | sp => cases e; exact h.sp

theorem ag_adv (h : Agree s0 s σ) : Agree s0 s.advancePC σ := ⟨h.v, h.x, h.m, h.f, h.sp⟩

theorem ag_wv (h : Agree s0 s σ) (d : BitVec 5) (e : E) {x : BitVec 128} (hx : x = e.den s0) :
    Agree s0 (s.writeVReg128 d x) (σ.setV d e) := by
  refine ⟨fun j => ?_, h.x, h.m, h.f, h.sp⟩
  show (if j = d then x else s.vregs.regs j) = (upd σ.v d e j).den s0
  unfold upd
  split
  · exact hx
  · exact h.v j

theorem ag_wx (h : Agree s0 s σ) {r : Reg} {a : A} {σ' : SSt} (e : wrX σ r a = some σ') {x : BitVec 64}
    (hx : x = a.den s0) : Agree s0 (s.writeReg64 r x) σ' := by
  cases r with
  | gpr n =>
    simp only [wrX] at e
    split at e
    · cases e
    · rename_i hn
      cases e
      have hw : s.writeReg64 (.gpr n) x = { s with regs := ⟨upd s.regs.regs n x⟩ } := by
        have := AeadNoLeaksK9Fw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n x
        rw [AeadNoLeaksK9Fw.mkS_self, if_neg hn] at this
        exact this
      rw [hw]
      refine ⟨h.v, fun k => ?_, h.m, h.f, h.sp⟩
      show upd s.regs.regs n x k = (upd σ.x n a k).den s0
      unfold upd
      split
      · exact hx
      · exact h.x k
  | xzr => cases e; exact ⟨h.v, h.x, h.m, h.f, h.sp⟩
  | sp => cases e

theorem ag_ps (h : Agree s0 s σ) (t : A × A × C) {ps : PState} (hp : ps = flagsDen s0 (some t)) :
    Agree s0 (s.setPState ps) (σ.setF t) := ⟨h.v, h.x, h.m, hp, h.sp⟩

theorem ag_mem (h : Agree s0 s σ) (me : M) {mm : Memory} (hm : mm = me.den s0) :
    Agree s0 (s.setMem mm) (σ.setM me) := ⟨h.v, h.x, hm, h.f, h.sp⟩

theorem addOff_den (b : A) (off : BitVec 64) : (addOff b off).den s0 = b.den s0 + off := by
  unfold addOff
  split
  · rename_i h; subst h; simp
  · rfl

/-- A vector instruction writing `d`. -/
theorem ag_v1 (h : Agree s0 s σ) {i : Instr} {d : BitVec 5} {e : E} (x : BitVec 128)
    (he : eff i s = (s.writeVReg128 d x).advancePC) (hx : x = e.den s0) : Agree s0 (eff i s) (σ.setV d e) := by
  rw [he]; exact ag_adv (ag_wv h d e hx)

/-- An integer instruction writing `r`. -/
theorem ag_x1 (h : Agree s0 s σ) {i : Instr} {r : Reg} {a : A} {σ' : SSt} (e : wrX σ r a = some σ')
    (x : BitVec 64) (he : eff i s = (s.writeReg64 r x).advancePC) (hx : x = a.den s0) :
    Agree s0 (eff i s) σ' := by
  rw [he]; exact ag_adv (ag_wx h e hx)

/-- An integer instruction writing `r` and the flags. -/
theorem ag_xf (h : Agree s0 s σ) {i : Instr} {r : Reg} {a : A} {σ' : SSt} (e : wrX σ r a = some σ')
    (t : A × A × C) (x : BitVec 64) (ps : PState)
    (he : eff i s = ((s.writeReg64 r x).setPState ps).advancePC) (hx : x = a.den s0)
    (hp : ps = flagsDen s0 (some t)) : Agree s0 (eff i s) (σ'.setF t) := by
  rw [he]; exact ag_adv (ag_ps (ag_wx h e hx) t hp)

end

/-! ## Vector instructions -/

theorem snd_three {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q u : Bool} {size : BitVec 2}
    {rm opc rn rd : BitVec 5} (hs : sThree q u size rm opc rn rd σ = some σ') :
    Agree s0 (eff (.simdThreeSame q u size rm opc rn rd) s) σ' := by
  unfold sThree at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · refine ag_v1 h (s.readVReg128 rn ^^^ s.readVReg128 rm) rfl ?_
    split
    · rename_i he; subst he; simp only [BitVec.xor_self]; rfl
    · simp only [E.den, ← h.v]; rfl
  · exact ag_v1 h (s.readVReg128 rn &&& s.readVReg128 rm) rfl (by simp only [E.den, ← h.v]; rfl)
  · refine ag_v1 h (s.readVReg128 rn ||| s.readVReg128 rm) rfl ?_
    split
    · rename_i he; subst he; rw [BitVec.or_self]; exact h.v rn
    · simp only [E.den, ← h.v]; rfl
  · exact ag_v1 h (add4s (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (sub4s (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem snd_two {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q u : Bool} {size : BitVec 2}
    {opc rn rd : BitVec 5} (hs : sTwo q u size opc rn rd σ = some σ') :
    Agree s0 (eff (.simdTwoRegMisc q u size opc rn rd) s) σ' := by
  unfold sTwo at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · exact ag_v1 h (~~~(s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (rev32h (s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem snd_shift {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q op : Bool} {immh : BitVec 4}
    {immb : BitVec 3} {opc rn rd : BitVec 5} (hs : sShift q op immh immb opc rn rd σ = some σ') :
    Agree s0 (eff (.simdImmShift q op immh immb opc rn rd) s) σ' := by
  unfold sShift at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · exact ag_v1 h (ushr4s 20 (s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (ushr4s 25 (s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (sli4s 12 (s.readVReg128 rn) (s.readVReg128 rd)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (sli4s 7 (s.readVReg128 rn) (s.readVReg128 rd)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem snd_ext {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q : Bool} {rm : BitVec 5}
    {imm4 : BitVec 4} {rn rd : BitVec 5} (hs : sExt q rm imm4 rn rd σ = some σ') :
    Agree s0 (eff (.simdExt q rm imm4 rn rd) s) σ' := by
  unfold sExt at hs
  cases q
  · cases hs
  · simp only [if_true, Option.some.injEq] at hs; subst hs
    exact ag_v1 h (ext16 (s.readVReg128 rn) (s.readVReg128 rm) imm4.toNat) rfl
      (by simp only [E.den, ← h.v]; rfl)

theorem snd_perm {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q : Bool} {size : BitVec 2}
    {rm : BitVec 5} {opc : BitVec 3} {rn rd : BitVec 5} (hs : sPerm q size rm opc rn rd σ = some σ') :
    Agree s0 (eff (.simdPermute q size rm opc rn rd) s) σ' := by
  unfold sPerm at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · exact ag_v1 h (zipE 32 false (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (zipE 32 true (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (zipE 64 false (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (zipE 64 true (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem tbl_eq (s : State) (rm rn rd : BitVec 5) :
    eff (.simdTbl true rm 0#2 false rn rd) s =
      (s.writeVReg128 rd (tbl1 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := by
  show (s.writeVReg128 rd _).advancePC = _
  congr 2
  have key : ∀ (i ix : Nat), (if ix < 16 * ((0#2).toNat + 1) then
      s.readVReg128 (rn + BitVec.ofNat 5 (ix / 16)) >>> (ix % 16 * 8) &&& 255#128
      else if false = true then s.readVReg128 rd >>> (i * 8) &&& 255#128 else 0#128) =
      (if ix < 16 * 1 then (s.readVReg128 rn >>> ((ix % 16) * 8)) &&& 0xff#128 else 0#128) := by
    intro i ix
    by_cases hlt : ix < 16
    · rw [if_pos (by simpa using hlt), if_pos (by simpa using hlt), Nat.div_eq_of_lt hlt]
      simp
    · have h1 : ¬ ix < 16 * ((0#2).toNat + 1) := by simpa using hlt
      have h2 : ¬ ix < 16 * 1 := by simpa using hlt
      simp only [h1, h2, if_false, Bool.false_eq_true]
  simp only [key]
  rfl

theorem snd_tbl {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q : Bool} {rm : BitVec 5} {len : BitVec 2}
    {isTbx : Bool} {rn rd : BitVec 5} (hs : sTbl q rm len isTbx rn rd σ = some σ') :
    Agree s0 (eff (.simdTbl q rm len isTbx rn rd) s) σ' := by
  unfold sTbl at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  exact ag_v1 h _ (tbl_eq s rm rn rd) (by simp only [E.den, ← h.v]; rfl)

theorem snd_ins {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q op : Bool} {imm5 : BitVec 5}
    {imm4 : BitVec 4} {rn rd : BitVec 5} (hs : sIns q op imm5 imm4 rn rd σ = some σ') :
    Agree s0 (eff (.simdInsDup q op imm5 imm4 rn rd) s) σ' := by
  unfold sIns at hs
  split at hs
  · exact ag_x1 h hs (umovW 8 0 (s.readVReg128 rn)) rfl (by simp only [A.den, E.den, ← h.v]; rfl)
  · exact ag_x1 h hs (umovL 64 0 (s.readVReg128 rn)) rfl (by simp only [A.den, E.den, ← h.v]; rfl)
  · exact ag_x1 h hs (umovL 64 1 (s.readVReg128 rn)) rfl (by simp only [A.den, E.den, ← h.v]; rfl)
  all_goals first
    | (obtain ⟨a, ha, hs⟩ := Option.map_eq_some_iff.mp hs
       subst hs
       have hx := rdX_ok h ha
       first
         | exact ag_v1 h (insX 8 0 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | exact ag_v1 h (insX 32 0 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | exact ag_v1 h (insX 64 0 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | exact ag_v1 h (insX 64 1 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | skip)
    | (simp only [Option.some.injEq] at hs; subst hs
       exact ag_v1 h (insE 32 0 0 (s.readVReg128 rn) (s.readVReg128 rd)) rfl
         (by simp only [E.den, ← h.v]; rfl))
    | cases hs
  · refine ag_v1 h (dup4s (s.readReg64 (Reg.fromZRBits rn))) rfl ?_
    simp only [E.den, ← hx]

/-! ## Integer instructions -/

theorem snd_carry {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : AddSubOp}
    {rd rn rm : Reg} (hs : sCarry w op rd rn rm σ = some σ') :
    Agree s0 (eff (.addSubCarry w op rd rn rm) s) σ' := by
  cases w
  · cases hs
  obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
  have hx := rdX_ok h ha
  have hy := rdX_ok h hb
  have hc := cin_ok h
  cases op
  · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm) s.pstate.c).1 rfl
      (by rw [hx, hy, hc]; rfl)
  · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm) s.pstate.c).1
      (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm) s.pstate.c).2 rfl
      (by rw [hx, hy, hc]; rfl) (by rw [hx, hy, hc]; rfl)
  · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) s.pstate.c).1 rfl
      (by rw [hx, hy, hc]; rfl)
  · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) s.pstate.c).1
      (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) s.pstate.c).2 rfl
      (by rw [hx, hy, hc]; rfl) (by rw [hx, hy, hc]; rfl)

theorem snd_addShift {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : AddSubOp}
    {rd rn rm : Reg} {sh : ShiftType} {amt : Nat} (hs : sAddShift w op rd rn rm sh amt σ = some σ') :
    Agree s0 (eff (.addSubShift w op rd rn rm sh amt) s) σ' := by
  unfold sAddShift at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    cases op
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm <<< 0) false).1 rfl
        (by rw [BitVec.shiftLeft_zero, awc_false_fst, hx, hy]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm <<< 0) false).1
        (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm <<< 0) false).2 rfl
        (by rw [BitVec.shiftLeft_zero, hx, hy]; rfl) (by rw [BitVec.shiftLeft_zero, hx, hy]; rfl)
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm <<< 0)) true).1 rfl
        (by rw [BitVec.shiftLeft_zero, awc_sub, hx, hy]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm <<< 0)) true).1
        (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm <<< 0)) true).2 rfl
        (by rw [BitVec.shiftLeft_zero, awc_sub, hx, hy]; rfl) (by rw [BitVec.shiftLeft_zero, hx, hy]; rfl)
  · cases hs

theorem snd_imm {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : AddSubOp}
    {rd rn : Reg} {imm : BitVec 12} {sh : Bool} (hs : sImm w op rd rn imm sh σ = some σ') :
    Agree s0 (eff (.addSubImm w op rd rn imm sh) s) σ' := by
  unfold sImm at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    cases op
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (imm.zeroExtend 64) false).1 rfl
        (by rw [awc_false_fst, hx]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (imm.zeroExtend 64) false).1
        (AddWithCarry64 (s.readReg64 rn) (imm.zeroExtend 64) false).2 rfl
        (by rw [hx]; rfl) (by rw [hx]; rfl)
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (~~~(imm.zeroExtend 64)) true).1 rfl
        (by rw [awc_sub, hx]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (~~~(imm.zeroExtend 64)) true).1
        (AddWithCarry64 (s.readReg64 rn) (~~~(imm.zeroExtend 64)) true).2 rfl
        (by rw [awc_sub, hx]; rfl) (by rw [hx]; rfl)
  · cases hs

theorem snd_logImm {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : LogicalOp}
    {rd rn : Reg} {mask : BitVec 64} (hs : sLogImm w op rd rn mask σ = some σ') :
    Agree s0 (eff (.logicalImm w op rd rn mask) s) σ' := by
  unfold sLogImm at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    exact ag_x1 h hs (s.readReg64 rn &&& mask) rfl (by rw [hx]; rfl)
  · exact ag_x1 h hs (0#64 ||| mask) rfl (by rw [BitVec.zero_or]; rfl)
  · cases hs

theorem snd_logShift {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : LogicalOp}
    {rd rn rm : Reg} {sh : ShiftType} {amt : Nat} (hs : sLogShift w op rd rn rm sh amt σ = some σ') :
    Agree s0 (eff (.logicalShift w op rd rn rm sh amt) s) σ' := by
  unfold sLogShift at hs
  split at hs
  · obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hy := rdX_ok h hb
    exact ag_x1 h hs (0#64 ||| (s.readReg64 rm <<< 0)) rfl
      (by rw [BitVec.shiftLeft_zero, BitVec.zero_or, hy])
  · cases hs

theorem snd_movz {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : MoveWideOp}
    {rd : Reg} {imm : BitVec 16} {hw : Nat} (hs : sMovz w op rd imm hw σ = some σ') :
    Agree s0 (eff (.moveWide w op rd imm hw) s) σ' := by
  unfold sMovz at hs
  split at hs
  · exact ag_x1 h hs ((imm.zeroExtend 64) <<< hw) rfl rfl
  · cases hs

theorem ubfm_lsr (dst src : BitVec 64) (r : Nat) (hr : r < 64) :
    evalBitfield .W64 .UBFM dst src r 63 = src >>> r := by
  simp +decide [evalBitfield, Nat.mod_eq_of_lt hr]

theorem snd_bf {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : BitfieldOp}
    {rd rn : Reg} {immr imms : Nat} (hs : sBf w op rd rn immr imms σ = some σ') :
    Agree s0 (eff (.bitfield w op rd rn immr imms) s) σ' := by
  unfold sBf at hs
  split at hs
  · split at hs
    · rename_i hr
      obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
      have hx := rdX_ok h ha
      exact ag_x1 h hs (evalBitfield .W64 .UBFM (s.readReg64 rd) (s.readReg64 rn) immr 63) rfl
        (by rw [ubfm_lsr _ _ _ hr, hx]; rfl)
    · cases hs
  · cases hs

theorem snd_extr {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {rd rn rm : Reg} {lsb : Nat}
    (hs : sExtr w rd rn rm lsb σ = some σ') : Agree s0 (eff (.extr w rd rn rm lsb) s) σ' := by
  cases w
  · cases hs
  obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
  have hx := rdX_ok h ha
  have hy := rdX_ok h hb
  exact ag_x1 h hs (extr64 (s.readReg64 rn) (s.readReg64 rm) lsb) rfl (by rw [hx, hy]; rfl)

theorem snd_dp3 {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : DataProc3Op}
    {rd rn rm ra : Reg} (hs : sDp3 w op rd rn rm ra σ = some σ') :
    Agree s0 (eff (.dataProc3 w op rd rn rm ra) s) σ' := by
  unfold sDp3 at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    exact ag_x1 h hs (mulLo (s.readReg64 rn) (s.readReg64 rm)) rfl (by rw [hx, hy]; rfl)
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    exact ag_x1 h hs (umulh (s.readReg64 rn) (s.readReg64 rm)) rfl (by rw [hx, hy]; rfl)
  · cases hs

theorem snd_csel {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : CondSelectOp}
    {rd rn rm : Reg} {cc : CondCode} (hs : sCsel w op rd rn rm cc σ = some σ') :
    Agree s0 (eff (.condSelect w op rd rn rm cc) s) σ' := by
  unfold sCsel at hs
  split at hs
  · rename_i x y c hf
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    have hp : s.pstate = (AddWithCarry64 (x.den s0) (y.den s0) (c.den s0)).2 := by rw [h.f, hf]; rfl
    exact ag_x1 h hs (if ConditionHolds cc s.pstate = true then s.readReg64 rn else s.readReg64 rm) rfl
      (by rw [hx, hy, hp]; rfl)
  · cases hs

/-! ## Memory instructions -/

theorem snd_ldp {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {signed : Bool}
    {rt1 rt2 : Reg} {addr : AddrMode} (hs : sLdp w signed rt1 rt2 addr σ = some σ') :
    Agree s0 (eff (.ldp w signed rt1 rt2 addr) s) σ' := by
  unfold sLdp at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨σ1, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.ldp .W64 false rt1 rt2 (.Offset (.gpr n) off)) s =
        ((s.writeReg64 rt1 (s.mem.read64 (s.readReg64 (.gpr n) + off))).writeReg64 rt2
          (s.mem.read64 (s.readReg64 (.gpr n) + off + 8#64))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_wx h h1 (by simp only [A.den, M.den, addOff_den, ← h.m, hb])) hs
      (by simp only [A.den, M.den, addOff_den, ← h.m, hb]))
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨σ0, h0, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨σ1, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.ldp .W64 false rt1 rt2 (.PostIndex (.gpr n) off)) s =
        (((s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + off)).writeReg64 rt1
          (s.mem.read64 (s.readReg64 (.gpr n)))).writeReg64 rt2
          (s.mem.read64 (s.readReg64 (.gpr n) + 8#64))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_wx (ag_wx h h0 (by simp only [A.den, hb])) h1
      (by simp only [A.den, M.den, ← h.m, hb])) hs (by simp only [A.den, M.den, ← h.m, hb]))
  · cases hs

theorem snd_stp {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth}
    {rt1 rt2 : Reg} {addr : AddrMode} (hs : sStp w rt1 rt2 addr σ = some σ') :
    Agree s0 (eff (.stp w rt1 rt2 addr) s) σ' := by
  unfold sStp at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb', hs⟩ := Option.bind_eq_some_iff.mp hs
    cases hs
    have e : eff (.stp .W64 rt1 rt2 (.Offset (.gpr n) off)) s =
        (s.setMem ((s.mem.write64 (s.readReg64 (.gpr n) + off) (s.readReg64 rt1)).write64
          (s.readReg64 (.gpr n) + off + 8#64) (s.readReg64 rt2))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_mem h _ (by simp only [A.den, M.den, addOff_den, ← h.m, hb, rdX_ok h ha, rdX_ok h hb']))
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb', hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.stp .W64 rt1 rt2 (.PostIndex (.gpr n) off)) s =
        ((s.setMem ((s.mem.write64 (s.readReg64 (.gpr n)) (s.readReg64 rt1)).write64
          (s.readReg64 (.gpr n) + 8#64) (s.readReg64 rt2))).writeReg64 (.gpr n)
          (s.readReg64 (.gpr n) + off)).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_mem h _ (by simp only [A.den, M.den, ← h.m, hb, rdX_ok h ha, rdX_ok h hb']))
      hs (by simp only [A.den, hb]))
  · cases hs

theorem snd_ldr {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {sz : MemWidth}
    {signed : Bool} {rt : Reg} {addr : AddrMode} (hs : sLdr w sz signed rt addr σ = some σ') :
    Agree s0 (eff (.ldr w sz signed rt addr) s) σ' := by
  unfold sLdr at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    have e : eff (.ldr .W64 .X64 false rt (.Offset (.gpr n) off)) s =
        (s.writeReg64 rt (s.mem.read64 (s.readReg64 (.gpr n) + off))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx h hs (by simp only [A.den, M.den, addOff_den, ← h.m, hb]))
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨σ0, h0, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.ldr .W32 .B8 false rt (.PreIndex (.gpr n) off)) s =
        ((s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + off)).writeReg64 rt
          (ldb s.mem (s.readReg64 (.gpr n) + off))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_wx h h0 (by simp only [A.den, hb])) hs (by simp only [A.den, M.den, ← h.m, hb]))
  · cases hs

theorem snd_str {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {sz : MemWidth} {rt : Reg} {addr : AddrMode}
    (hs : sStr sz rt addr σ = some σ') : Agree s0 (eff (.str sz rt addr) s) σ' := by
  unfold sStr at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.str .B8 rt (.PostIndex (.gpr n) off)) s =
        ((s.setMem (s.mem.writeSized .B8 (s.readReg64 (.gpr n)) (s.readReg64 rt))).writeReg64 (.gpr n)
          (s.readReg64 (.gpr n) + off)).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_mem h _ (by simp only [A.den, M.den, ← h.m, hb, rdX_ok h ha])) hs
      (by simp only [A.den, hb]))
  · cases hs

theorem ldRegs_ok {s0 : State} (m : M) (mem : Memory) (hm : mem = m.den s0) (b : A) :
    ∀ (k : Nat) (vt : BitVec 5) (off : BitVec 64) (s : State) (σ : SSt) (ea : BitVec 64),
      Agree s0 s σ → ea = b.den s0 + off →
      Agree s0 (simdLoadRegs .Q128 mem k vt ea s) (ldRegs m k vt b off σ)
  | 0, _, _, _, _, _, h, _ => h
  | k + 1, vt, off, s, σ, ea, h, he => by
    rw [simdLoadRegs, ldRegs]
    refine ldRegs_ok m mem hm b k (vt + 1#5) (off + 16#64) _ _ _ (ag_wv h vt _ ?_) ?_
    · simp only [E.den, addOff_den, ← hm, ← he]; rfl
    · rw [he, BitVec.add_assoc]

theorem stRegs_ok {s0 : State} (rd : BitVec 5 → BitVec 128) (vals : BitVec 5 → E)
    (hv : ∀ j, rd j = (vals j).den s0) (b : A) :
    ∀ (k : Nat) (vt : BitVec 5) (off : BitVec 64) (mem : Memory) (me : M) (ea : BitVec 64),
      mem = me.den s0 → ea = b.den s0 + off →
      simdStoreRegs .Q128 rd k vt ea mem = (stRegs vals k vt b off me).den s0
  | 0, _, _, _, _, _, hm, _ => hm
  | k + 1, vt, off, mem, me, ea, hm, he => by
    rw [simdStoreRegs, stRegs]
    refine stRegs_ok rd vals hv b k (vt + 1#5) (off + 16#64) _ _ _ ?_ ?_
    · simp only [M.den, addOff_den, ← hm, ← he, ← hv]; rfl
    · rw [he, BitVec.add_assoc]

theorem snd_multi {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {isLoad q : Bool} {size : BitVec 2}
    {nregs : Nat} {rn : Reg} {postIdx : Bool} {rm vt : BitVec 5}
    (hs : sMulti isLoad q nregs rn postIdx rm vt σ = some σ') :
    Agree s0 (eff (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s) σ' := by
  unfold sMulti at hs
  split at hs
  · rename_i n
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    cases hs
    have e : eff (.simdLdSt1Multi true true size nregs (.gpr n) false rm vt) s =
        (simdLoadRegs .Q128 s.mem nregs vt (s.readReg64 (.gpr n)) s).advancePC := rfl
    rw [e]
    exact ag_adv (ldRegs_ok _ _ h.m _ _ _ _ _ _ _ h (by rw [hb, BitVec.add_zero]))
  · rename_i n
    split at hs
    · cases hs
    rename_i hn
    simp only [not_or, not_not] at hn
    obtain ⟨hn, hrm⟩ := hn
    subst hrm
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    have e : eff (.simdLdSt1Multi true true size nregs (.gpr n) true 31#5 vt) s =
        ((simdLoadRegs .Q128 s.mem nregs vt (s.readReg64 (.gpr n)) s).writeReg64 (.gpr n)
          (s.readReg64 (.gpr n) + BitVec.ofNat 64 (nregs * 16))).advancePC := rfl
    rw [e]
    refine ag_adv (ag_wx (ldRegs_ok _ _ h.m _ _ _ _ _ _ _ h (by rw [hb, BitVec.add_zero])) hs ?_)
    simp only [A.den, hb]
  · rename_i n
    split at hs
    · cases hs
    rename_i hn
    simp only [not_or, not_not] at hn
    obtain ⟨hn, hrm⟩ := hn
    subst hrm
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    have e : eff (.simdLdSt1Multi false true size nregs (.gpr n) true 31#5 vt) s =
        ((s.setMem (simdStoreRegs .Q128 s.readVReg128 nregs vt (s.readReg64 (.gpr n)) s.mem)).writeReg64
          (.gpr n) (s.readReg64 (.gpr n) + BitVec.ofNat 64 (nregs * 16))).advancePC := rfl
    rw [e]
    refine ag_adv (ag_wx (ag_mem h _ ?_) hs ?_)
    · exact stRegs_ok _ _ h.v _ _ _ _ _ _ _ h.m (by rw [hb, BitVec.add_zero])
    · simp only [A.den, hb]
  · cases hs

/-! ## One instruction, a block -/

theorem sound1 {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstep i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  cases i
  case simdThreeSame => exact snd_three h hs
  case simdTwoRegMisc => exact snd_two h hs
  case simdImmShift => exact snd_shift h hs
  case simdExt => exact snd_ext h hs
  case simdPermute => exact snd_perm h hs
  case simdTbl => exact snd_tbl h hs
  case simdInsDup => exact snd_ins h hs
  case simdLdSt1Multi => exact snd_multi h hs
  case addSubCarry => exact snd_carry h hs
  case addSubShift => exact snd_addShift h hs
  case addSubImm => exact snd_imm h hs
  case logicalImm => exact snd_logImm h hs
  case logicalShift => exact snd_logShift h hs
  case moveWide => exact snd_movz h hs
  case bitfield => exact snd_bf h hs
  case extr => exact snd_extr h hs
  case dataProc3 => exact snd_dp3 h hs
  case condSelect => exact snd_csel h hs
  case nop => cases hs; exact ag_adv h
  case ldp => exact snd_ldp h hs
  case stp => exact snd_stp h hs
  case ldr => exact snd_ldr h hs
  case str => exact snd_str h hs
  all_goals cases hs

theorem run_sound {s0 : State} : ∀ (is : List Instr) (s : State) (σ σ' : SSt),
    run is σ = some σ' → Agree s0 s σ → Agree s0 (runI is s) σ'
  | [], s, σ, σ', hr, h => by cases hr; exact h
  | i :: is, s, σ, σ', hr, h => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    exact run_sound is (eff i s) σ1 σ' h2 (sound1 h1 h)

theorem run_agree {is : List Instr} {σ : SSt} (hr : run is init = some σ) (s : State) :
    Agree s (runI is s) σ := run_sound is s init σ hr (agree_init s)

/-! ## Snapshots (for the generated files)

`snap σ` lists the 32 vector expressions, the 32 general-register expressions, the memory and the
flags; one `decide +kernel` evaluates `run` once and compares the whole snapshot. -/

theorem snap_v {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) (j : Nat) (hj : j < 32) : σ.v (BitVec.ofNat 5 j) = V.getD j (.lit 0#128) := by
  have := congrArg (fun t => t.1.getD j (.lit 0#128)) h
  simp only [snap] at this
  rw [← this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem snap_x {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) (j : Nat) (hj : j < 32) : σ.x (BitVec.ofNat 5 j) = X.getD j (.lit 0#64) := by
  have := congrArg (fun t => t.2.1.getD j (.lit 0#64)) h
  simp only [snap] at this
  rw [← this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem snap_m {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) : σ.m = m := congrArg (fun t => t.2.2.1) h

theorem snap_f {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) : σ.f = f := congrArg (fun t => t.2.2.2) h

/-- From one evaluation: the block runs symbolically, with snapshot `t`. -/
theorem of_snap {is : List Instr} {t : List E × List A × M × Option (A × A × C)}
    (h : (run is init).map snap = some t) :
    ∃ σ, run is init = some σ ∧ snap σ = t := by
  cases e : run is init with
  | none => rw [e] at h; cases h
  | some σ => rw [e] at h; exact ⟨σ, rfl, Option.some.inj h⟩

end T
end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.SealMath
attribute [-instance] _root_.Arm64.instAssociativeSepConj _root_.Arm64.instCommutativeSepConj
attribute [-simp] _root_.Arm64.Heap.disjoint_empty_left _root_.Arm64.Heap.disjoint_empty_right _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right _root_.Arm64.emp_sepConj _root_.Arm64.sepConj_assoc _root_.Arm64.sepConj_emp _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-!
# Pure-math facts about the RFC 8439 reference functions, for the seal kernel

Lengths, the block structure of `chacha20Encrypt`, the Poly1305 loop `accumulate` on 16-aligned
pieces, the AEAD message `macData`, and the order in which the seal kernel hashes
`ct ++ ex ++ pad16 (ct ++ ex)`. `List.replicate n 0#8` plays the role of `zeros n`.
-/

namespace AeadNoLeaksK9S

open ChachaPolyBoringssl Poly1305Boringssl

/-! ## ChaCha20 block length -/

theorem qround_length (st : List (BitVec 32)) (x y z w : Nat) :
    (qround st x y z w).length = st.length := by
  simp [qround]

theorem innerBlock_length (st : List (BitVec 32)) : (innerBlock st).length = st.length := by
  simp [innerBlock, qround_length]

theorem foldl_innerBlock_length (l : List Nat) (st : List (BitVec 32)) :
    (l.foldl (fun st _ => innerBlock st) st).length = st.length := by
  induction l generalizing st with
  | nil => rfl
  | cons _ l ih => simp [List.foldl_cons, ih, innerBlock_length]

theorem leWords_length (bs : List (BitVec 8)) (n : Nat) : (leWords bs n).length = n := by
  simp [leWords]

theorem initState_length (key : List (BitVec 8)) (c : BitVec 32) (nonce : List (BitVec 8)) :
    (initState key c nonce).length = 16 := by
  simp [initState, leWords_length, constants]

theorem serialize_length (st : List (BitVec 32)) : (serialize st).length = 4 * st.length := by
  induction st with
  | nil => rfl
  | cons w st ih =>
    simp only [serialize, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range] at *
    rw [ih]; simp only [List.length_cons]; omega

theorem chacha20Block_length (key : List (BitVec 8)) (c : BitVec 32) (nonce : List (BitVec 8)) :
    (chacha20Block key c nonce).length = 64 := by
  simp [chacha20Block, serialize_length, foldl_innerBlock_length, initState_length]

/-! ## xorBytes -/

/-! ## ChaCha20 encryption: block structure -/

/-! ## pad16 and the AEAD message -/

/-! ## Little-endian values -/

theorem leBytesToNum_nil : leBytesToNum [] = 0 := rfl

theorem leBytesToNum_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    leBytesToNum (b :: bs) = b.toNat + 256 * leBytesToNum bs := rfl

theorem leBytesToNum_append (xs ys : List (BitVec 8)) :
    leBytesToNum (xs ++ ys) = leBytesToNum xs + 256 ^ xs.length * leBytesToNum ys := by
  induction xs with
  | nil => simp [leBytesToNum_nil]
  | cons x xs ih =>
    rw [List.cons_append, leBytesToNum_cons, leBytesToNum_cons, ih, List.length_cons,
      Nat.pow_succ, Nat.mul_add, Nat.add_assoc, Nat.mul_comm (256 ^ xs.length) 256,
      Nat.mul_assoc]

theorem leBytesToNum_leBytes (a n : Nat) :
    leBytesToNum ((List.range n).map fun i => BitVec.ofNat 8 (a / 256 ^ i)) = a % 256 ^ n := by
  induction n with
  | zero => simp [leBytesToNum_nil, Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ, List.map_append, leBytesToNum_append, ih, List.length_map,
      List.length_range, Nat.pow_succ, Nat.mod_mul]
    simp [leBytesToNum_cons, leBytesToNum_nil, BitVec.toNat_ofNat]

/-! ## The Poly1305 loop -/

/-! ## The AEAD tag -/

/-! ## The order in which the seal kernel hashes `ct ++ ex` -/

end AeadNoLeaksK9S
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.FinOk
/-! # Finalize (`0xe80–0xf30`) and the epilogue of the seal kernel

From `FinInv`: the lengths block `v31` is hashed (`polyBlk` at `0xe80`), the accumulator reduced and
`s` added (the generated segment `FinC`, `0xefc–0xf34`, which also stores the tag at `x5`), then the
epilogue returns. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem umovL_lane (v : BitVec 128) (j : Nat) :
    (umovL 64 j v).toNat = (v.toNat / 2 ^ (j * 64)) % 2 ^ 64 := by
  have e : ((1#128 <<< 64) - 1#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 64 - 1) := by decide
  simp only [umovL, getSimdLane, e, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [show (2 ^ 64 - 1) % 2 ^ 128 = 2 ^ 64 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]
  have : v.toNat / 2 ^ (j * 64) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  rw [Nat.mod_eq_of_lt this]

theorem umovL_val (v : BitVec 128) :
    (umovL 64 0 v).toNat + 2 ^ 64 * (umovL 64 1 v).toNat = v.toNat := by
  rw [umovL_lane, umovL_lane]
  have := v.isLt
  simp only [Nat.zero_mul, pow_zero, Nat.div_one, Nat.one_mul]
  omega

end AeadNoLeaksK9S
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks128FChain
/-! Generated by `gen.py`: segment `Ks128F`, function offsets 0x112c to 0x116c of
`chacha20_poly1305_seal` (text offsets 0x40ec to 0x412c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sKs128F : Slice 16620 wKs128F := by unfold Slice wKs128F; decide +kernel
theorem dKs128F : wKs128F.map decode = iKs128F.map some := by decide +kernel
theorem gKs128F : ∀ i ∈ iKs128F, Good i := by
  unfold iKs128F
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainKs128F (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iKs128F s) → Q (runI iKs128F s)) :
    chain Q iKs128F s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iKs128F (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iKs128F
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _))))))))))))))))), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachKs128F {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 16620) (hal : s.spAligned = true)
    (h : (runI iKs128F s).status = .Running →
      (runI iKs128F s).pc = pl.base + BitVec.ofNat 64 16684 →
      (P pl ex).CodeLoaded (runI iKs128F s).mem → (runI iKs128F s).sp = s.sp →
      Mono s.mem (runI iKs128F s).mem → Reach cpu (P pl ex) (runI iKs128F s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sKs128F dKs128F gKs128F (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainKs128F s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks128FRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `Ks128F`
(function offsets 0x112c to 0x116c of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.Ks128FSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iKs128F T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iKs128F) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iKs128F s) sym := T.run_agree run_eq.1 s

theorem out_v0 (s : State) : (runI iKs128F s).vregs.regs 0#5 =
    (add4s (s.vregs.regs 0#5) (s.vregs.regs 24#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 0 (by decide)]
  show T.E.den s (.add4s (.v 0#5) (.v 24#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v1 (s : State) : (runI iKs128F s).vregs.regs 1#5 =
    (add4s (s.vregs.regs 1#5) (s.vregs.regs 24#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 1 (by decide)]
  show T.E.den s (.add4s (.v 1#5) (.v 24#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v5 (s : State) : (runI iKs128F s).vregs.regs 5#5 =
    (add4s (s.vregs.regs 5#5) (s.vregs.regs 28#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 5 (by decide)]
  show T.E.den s (.add4s (.v 5#5) (.v 28#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v6 (s : State) : (runI iKs128F s).vregs.regs 6#5 =
    (add4s (s.vregs.regs 6#5) (s.vregs.regs 28#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 6 (by decide)]
  show T.E.den s (.add4s (.v 6#5) (.v 28#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v10 (s : State) : (runI iKs128F s).vregs.regs 10#5 =
    (add4s (s.vregs.regs 10#5) (s.vregs.regs 29#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 10 (by decide)]
  show T.E.den s (.add4s (.v 10#5) (.v 29#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v11 (s : State) : (runI iKs128F s).vregs.regs 11#5 =
    (add4s (s.vregs.regs 11#5) (s.vregs.regs 29#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 11 (by decide)]
  show T.E.den s (.add4s (.v 11#5) (.v 29#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v15 (s : State) : (runI iKs128F s).vregs.regs 15#5 =
    (add4s (s.vregs.regs 15#5) (add4s (s.vregs.regs 30#5) (s.vregs.regs 25#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 15 (by decide)]
  show T.E.den s (.add4s (.v 15#5) (.add4s (.v 30#5) (.v 25#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v16 (s : State) : (runI iKs128F s).vregs.regs 16#5 =
    (add4s (s.vregs.regs 16#5) (add4s (add4s (s.vregs.regs 30#5) (s.vregs.regs 25#5)) (s.vregs.regs 25#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 16 (by decide)]
  show T.E.den s (.add4s (.v 16#5) (.add4s (.add4s (.v 30#5) (.v 25#5)) (.v 25#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v27 (s : State) : (runI iKs128F s).vregs.regs 27#5 =
    (add4s (s.vregs.regs 7#5) (s.vregs.regs 28#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 27 (by decide)]
  show T.E.den s (.add4s (.v 7#5) (.v 28#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x16 (s : State) : (runI iKs128F s).regs.regs 16#5 =
    (umovL 64 0 ((add4s (s.vregs.regs 2#5) (s.vregs.regs 24#5)) &&& (s.vregs.regs 27#5))) := by
  rw [(agree s).x, T.snap_x run_eq.2 16 (by decide)]
  show T.A.den s (.lane 64 0 (.and (.add4s (.v 2#5) (.v 24#5)) (.v 27#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x17 (s : State) : (runI iKs128F s).regs.regs 17#5 =
    (umovL 64 1 ((add4s (s.vregs.regs 2#5) (s.vregs.regs 24#5)) &&& (s.vregs.regs 27#5))) := by
  rw [(agree s).x, T.snap_x run_eq.2 17 (by decide)]
  show T.A.den s (.lane 64 1 (.and (.add4s (.v 2#5) (.v 24#5)) (.v 27#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[16#5, 17#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([16#5, 17#5] : List (BitVec 5))) :
    (runI iKs128F s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([16#5, 17#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[0#5, 1#5, 2#5, 5#5, 6#5, 7#5, 10#5, 11#5, 15#5, 16#5, 27#5, 30#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5, 2#5, 5#5, 6#5, 7#5, 10#5, 11#5, 15#5, 16#5, 27#5, 30#5] : List (BitVec 5))) :
    (runI iKs128F s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 1#5, 2#5, 5#5, 6#5, 7#5, 10#5, 11#5, 15#5, 16#5, 27#5, 30#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iKs128F s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.Ks128FSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks128RChain
/-! Generated by `gen.py`: segment `Ks128R`, function offsets 0xf8c to 0x1128 of
`chacha20_poly1305_seal` (text offsets 0x3f4c to 0x40e8). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sKs128R : Slice 16204 wKs128R := by unfold Slice wKs128R; decide +kernel
theorem dKs128R : wKs128R.map decode = iKs128R.map some := by decide +kernel
theorem gKs128R : ∀ i ∈ iKs128R, Good i := by
  unfold iKs128R
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainKs128R (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iKs128R s) → Q (runI iKs128R s)) :
    chain Q iKs128R s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iKs128R (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iKs128R
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachKs128R {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 16204) (hal : s.spAligned = true)
    (h : (runI iKs128R s).status = .Running →
      (runI iKs128R s).pc = pl.base + BitVec.ofNat 64 16616 →
      (P pl ex).CodeLoaded (runI iKs128R s).mem → (runI iKs128R s).sp = s.sp →
      Mono s.mem (runI iKs128R s).mem → Reach cpu (P pl ex) (runI iKs128R s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sKs128R dKs128R gKs128R (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainKs128R s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks128RRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `Ks128R`
(function offsets 0xf8c to 0x1128 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
The segment is cut into 3 parts `Ks128RSeg.P<k>` (`iKs128RP<k>`, function offsets 0xf8c, 0x1034, 0x1100); `Ks128RSeg.runI_parts` composes them.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw

theorem iKs128R_parts : iKs128R = iKs128RP1 ++ iKs128RP2 ++ iKs128RP3 := by decide +kernel

theorem Ks128RSeg.runI_parts (s : State) : runI iKs128R s = runI iKs128RP3 (runI iKs128RP2 (runI iKs128RP1 s)) := by
  rw [iKs128R_parts]
  simp only [runI, List.foldl_append]

end AeadNoLeaksK9Kern

namespace AeadNoLeaksK9Kern.Ks128RSeg.P1
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iKs128RP1 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iKs128RP1) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iKs128RP1 s) sym := T.run_agree run_eq.1 s

theorem out_v0 (s : State) : (runI iKs128RP1 s).vregs.regs 0#5 =
    (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 0 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v1 (s : State) : (runI iKs128RP1 s).vregs.regs 1#5 =
    (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 1 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v2 (s : State) : (runI iKs128RP1 s).vregs.regs 2#5 =
    (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 2 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v5 (s : State) : (runI iKs128RP1 s).vregs.regs 5#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5))))) (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5))))) (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 5 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v6 (s : State) : (runI iKs128RP1 s).vregs.regs 6#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5))))) (tbl1 ((rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5))))) (tbl1 ((rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 6 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v7 (s : State) : (runI iKs128RP1 s).vregs.regs 7#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5))))) (tbl1 ((rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5))))) (tbl1 ((rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 7 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))) (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))) (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v10 (s : State) : (runI iKs128RP1 s).vregs.regs 10#5 =
    (add4s (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5))))) (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 10 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v11 (s : State) : (runI iKs128RP1 s).vregs.regs 11#5 =
    (add4s (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5))))) (tbl1 ((rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 11 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v12 (s : State) : (runI iKs128RP1 s).vregs.regs 12#5 =
    (add4s (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5))))) (tbl1 ((rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 12 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v15 (s : State) : (runI iKs128RP1 s).vregs.regs 15#5 =
    (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 15 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v16 (s : State) : (runI iKs128RP1 s).vregs.regs 16#5 =
    (tbl1 ((rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 16 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v17 (s : State) : (runI iKs128RP1 s).vregs.regs 17#5 =
    (tbl1 ((rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 17 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iKs128RP1 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[0#5, 1#5, 2#5, 5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 15#5, 16#5, 17#5, 20#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5, 2#5, 5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 15#5, 16#5, 17#5, 20#5] : List (BitVec 5))) :
    (runI iKs128RP1 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 1#5, 2#5, 5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 15#5, 16#5, 17#5, 20#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iKs128RP1 s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.Ks128RSeg.P1

namespace AeadNoLeaksK9Kern.Ks128RSeg.P2
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iKs128RP2 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iKs128RP2) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iKs128RP2 s) sym := T.run_agree run_eq.1 s

theorem out_v0 (s : State) : (runI iKs128RP2 s).vregs.regs 0#5 =
    (add4s (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)) (sli4s 12 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 0 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v1 (s : State) : (runI iKs128RP2 s).vregs.regs 1#5 =
    (add4s (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)) (sli4s 12 ((ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 11#5) (s.vregs.regs 11#5) 8) (rev32h ((ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 12) ^^^ (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 11#5) (s.vregs.regs 11#5) 8) (rev32h ((ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 12) ^^^ (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 1 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v2 (s : State) : (runI iKs128RP2 s).vregs.regs 2#5 =
    (add4s (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)) (sli4s 12 ((ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 12#5) (s.vregs.regs 12#5) 8) (rev32h ((ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 12) ^^^ (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 12#5) (s.vregs.regs 12#5) 8) (rev32h ((ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 12) ^^^ (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 2 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v5 (s : State) : (runI iKs128RP2 s).vregs.regs 5#5 =
    (sli4s 7 ((sli4s 12 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))))) ^^^ (add4s (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4))))) (tbl1 ((rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)) (sli4s 12 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))))) ^^^ (add4s (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4))))) (tbl1 ((rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)) (sli4s 12 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 5 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v6 (s : State) : (runI iKs128RP2 s).vregs.regs 6#5 =
    (sli4s 7 ((sli4s 12 ((ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 11#5) (s.vregs.regs 11#5) 8) (rev32h ((ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 12) ^^^ (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 11#5) (s.vregs.regs 11#5) 8) (rev32h ((ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 12) ^^^ (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)))))))) ^^^ (add4s (add4s (ext16 (s.vregs.regs 11#5) (s.vregs.regs 11#5) 8) (rev32h ((ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 12) ^^^ (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4))))) (tbl1 ((rev32h ((ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 12) ^^^ (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)) (sli4s 12 ((ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 11#5) (s.vregs.regs 11#5) 8) (rev32h ((ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 12) ^^^ (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 11#5) (s.vregs.regs 11#5) 8) (rev32h ((ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 12) ^^^ (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 11#5) (s.vregs.regs 11#5) 8) (rev32h ((ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 12) ^^^ (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 11#5) (s.vregs.regs 11#5) 8) (rev32h ((ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 12) ^^^ (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)))))))) ^^^ (add4s (add4s (ext16 (s.vregs.regs 11#5) (s.vregs.regs 11#5) 8) (rev32h ((ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 12) ^^^ (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4))))) (tbl1 ((rev32h ((ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 12) ^^^ (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)) (sli4s 12 ((ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 11#5) (s.vregs.regs 11#5) 8) (rev32h ((ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 12) ^^^ (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 11#5) (s.vregs.regs 11#5) 8) (rev32h ((ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 12) ^^^ (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 6 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))) (.add4s (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))) (.add4s (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v7 (s : State) : (runI iKs128RP2 s).vregs.regs 7#5 =
    (sli4s 7 ((sli4s 12 ((ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 12#5) (s.vregs.regs 12#5) 8) (rev32h ((ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 12) ^^^ (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 12#5) (s.vregs.regs 12#5) 8) (rev32h ((ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 12) ^^^ (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)))))))) ^^^ (add4s (add4s (ext16 (s.vregs.regs 12#5) (s.vregs.regs 12#5) 8) (rev32h ((ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 12) ^^^ (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4))))) (tbl1 ((rev32h ((ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 12) ^^^ (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)) (sli4s 12 ((ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 12#5) (s.vregs.regs 12#5) 8) (rev32h ((ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 12) ^^^ (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 12#5) (s.vregs.regs 12#5) 8) (rev32h ((ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 12) ^^^ (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 12#5) (s.vregs.regs 12#5) 8) (rev32h ((ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 12) ^^^ (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 12#5) (s.vregs.regs 12#5) 8) (rev32h ((ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 12) ^^^ (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)))))))) ^^^ (add4s (add4s (ext16 (s.vregs.regs 12#5) (s.vregs.regs 12#5) 8) (rev32h ((ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 12) ^^^ (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4))))) (tbl1 ((rev32h ((ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 12) ^^^ (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)) (sli4s 12 ((ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 12#5) (s.vregs.regs 12#5) 8) (rev32h ((ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 12) ^^^ (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 12#5) (s.vregs.regs 12#5) 8) (rev32h ((ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 12) ^^^ (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 7 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))) (.add4s (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))) (.add4s (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v10 (s : State) : (runI iKs128RP2 s).vregs.regs 10#5 =
    (add4s (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4))))) (tbl1 ((rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)) (sli4s 12 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 10 (by decide)]
  show T.E.den s (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v11 (s : State) : (runI iKs128RP2 s).vregs.regs 11#5 =
    (add4s (add4s (ext16 (s.vregs.regs 11#5) (s.vregs.regs 11#5) 8) (rev32h ((ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 12) ^^^ (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4))))) (tbl1 ((rev32h ((ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 12) ^^^ (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)) (sli4s 12 ((ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 11#5) (s.vregs.regs 11#5) 8) (rev32h ((ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 12) ^^^ (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 11#5) (s.vregs.regs 11#5) 8) (rev32h ((ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 12) ^^^ (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 11 (by decide)]
  show T.E.den s (.add4s (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))) (.add4s (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v12 (s : State) : (runI iKs128RP2 s).vregs.regs 12#5 =
    (add4s (add4s (ext16 (s.vregs.regs 12#5) (s.vregs.regs 12#5) 8) (rev32h ((ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 12) ^^^ (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4))))) (tbl1 ((rev32h ((ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 12) ^^^ (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)) (sli4s 12 ((ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 12#5) (s.vregs.regs 12#5) 8) (rev32h ((ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 12) ^^^ (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 12#5) (s.vregs.regs 12#5) 8) (rev32h ((ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 12) ^^^ (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 12 (by decide)]
  show T.E.den s (.add4s (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))) (.add4s (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v15 (s : State) : (runI iKs128RP2 s).vregs.regs 15#5 =
    (tbl1 ((rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)) (sli4s 12 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 15 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v16 (s : State) : (runI iKs128RP2 s).vregs.regs 16#5 =
    (tbl1 ((rev32h ((ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 12) ^^^ (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)) (sli4s 12 ((ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 11#5) (s.vregs.regs 11#5) 8) (rev32h ((ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 12) ^^^ (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 11#5) (s.vregs.regs 11#5) 8) (rev32h ((ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 12) ^^^ (add4s (s.vregs.regs 1#5) (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 4)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 16 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))) (.add4s (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 6#5) (.v 6#5) 4) (.add4s (.ext16 (.v 11#5) (.v 11#5) 8) (.rev32h (.xor (.ext16 (.v 16#5) (.v 16#5) 12) (.add4s (.v 1#5) (.ext16 (.v 6#5) (.v 6#5) 4)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v17 (s : State) : (runI iKs128RP2 s).vregs.regs 17#5 =
    (tbl1 ((rev32h ((ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 12) ^^^ (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)) (sli4s 12 ((ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 12#5) (s.vregs.regs 12#5) 8) (rev32h ((ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 12) ^^^ (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 12#5) (s.vregs.regs 12#5) 8) (rev32h ((ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 12) ^^^ (add4s (s.vregs.regs 2#5) (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 4)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 17 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))) (.add4s (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 7#5) (.v 7#5) 4) (.add4s (.ext16 (.v 12#5) (.v 12#5) 8) (.rev32h (.xor (.ext16 (.v 17#5) (.v 17#5) 12) (.add4s (.v 2#5) (.ext16 (.v 7#5) (.v 7#5) 4)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iKs128RP2 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[0#5, 1#5, 2#5, 5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 15#5, 16#5, 17#5, 20#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5, 2#5, 5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 15#5, 16#5, 17#5, 20#5] : List (BitVec 5))) :
    (runI iKs128RP2 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 1#5, 2#5, 5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 15#5, 16#5, 17#5, 20#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iKs128RP2 s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.Ks128RSeg.P2

namespace AeadNoLeaksK9Kern.Ks128RSeg.P3
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iKs128RP3 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iKs128RP3) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iKs128RP3 s) sym := T.run_agree run_eq.1 s

theorem out_v5 (s : State) : (runI iKs128RP3 s).vregs.regs 5#5 =
    (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 12) := by
  rw [(agree s).v, T.snap_v run_eq.2 5 (by decide)]
  show T.E.den s (.ext16 (.v 5#5) (.v 5#5) 12) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v6 (s : State) : (runI iKs128RP3 s).vregs.regs 6#5 =
    (ext16 (s.vregs.regs 6#5) (s.vregs.regs 6#5) 12) := by
  rw [(agree s).v, T.snap_v run_eq.2 6 (by decide)]
  show T.E.den s (.ext16 (.v 6#5) (.v 6#5) 12) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v7 (s : State) : (runI iKs128RP3 s).vregs.regs 7#5 =
    (ext16 (s.vregs.regs 7#5) (s.vregs.regs 7#5) 12) := by
  rw [(agree s).v, T.snap_v run_eq.2 7 (by decide)]
  show T.E.den s (.ext16 (.v 7#5) (.v 7#5) 12) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v10 (s : State) : (runI iKs128RP3 s).vregs.regs 10#5 =
    (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) := by
  rw [(agree s).v, T.snap_v run_eq.2 10 (by decide)]
  show T.E.den s (.ext16 (.v 10#5) (.v 10#5) 8) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v11 (s : State) : (runI iKs128RP3 s).vregs.regs 11#5 =
    (ext16 (s.vregs.regs 11#5) (s.vregs.regs 11#5) 8) := by
  rw [(agree s).v, T.snap_v run_eq.2 11 (by decide)]
  show T.E.den s (.ext16 (.v 11#5) (.v 11#5) 8) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v12 (s : State) : (runI iKs128RP3 s).vregs.regs 12#5 =
    (ext16 (s.vregs.regs 12#5) (s.vregs.regs 12#5) 8) := by
  rw [(agree s).v, T.snap_v run_eq.2 12 (by decide)]
  show T.E.den s (.ext16 (.v 12#5) (.v 12#5) 8) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v15 (s : State) : (runI iKs128RP3 s).vregs.regs 15#5 =
    (ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 4) := by
  rw [(agree s).v, T.snap_v run_eq.2 15 (by decide)]
  show T.E.den s (.ext16 (.v 15#5) (.v 15#5) 4) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v16 (s : State) : (runI iKs128RP3 s).vregs.regs 16#5 =
    (ext16 (s.vregs.regs 16#5) (s.vregs.regs 16#5) 4) := by
  rw [(agree s).v, T.snap_v run_eq.2 16 (by decide)]
  show T.E.den s (.ext16 (.v 16#5) (.v 16#5) 4) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v17 (s : State) : (runI iKs128RP3 s).vregs.regs 17#5 =
    (ext16 (s.vregs.regs 17#5) (s.vregs.regs 17#5) 4) := by
  rw [(agree s).v, T.snap_v run_eq.2 17 (by decide)]
  show T.E.den s (.ext16 (.v 17#5) (.v 17#5) 4) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x6 (s : State) : (runI iKs128RP3 s).regs.regs 6#5 =
    ((s.regs.regs 6#5) - ((0x001#12).zeroExtend 64)) := by
  rw [(agree s).x, T.snap_x run_eq.2 6 (by decide)]
  show T.A.den s (.sub (.reg 6#5) (.lit ((0x001#12).zeroExtend 64))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[6#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([6#5] : List (BitVec 5))) :
    (runI iKs128RP3 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([6#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 15#5, 16#5, 17#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 15#5, 16#5, 17#5] : List (BitVec 5))) :
    (runI iKs128RP3 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 15#5, 16#5, 17#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iKs128RP3 s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_flags (s : State) : (runI iKs128RP3 s).pstate =
    (AddWithCarry64 (s.regs.regs 6#5) (~~~((0x001#12).zeroExtend 64)) true).2 := by
  rw [(agree s).f, T.snap_f run_eq.2]
  show T.flagsDen s (some ((.reg 6#5), (.not (.lit ((0x001#12).zeroExtend 64))), (.lit true))) = _
  simp only [T.flagsDen, T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.Ks128RSeg.P3
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks128aChain
/-! Generated by `gen.py`: segment `Ks128a`, function offsets 0xf4c to 0xf8c of
`chacha20_poly1305_seal` (text offsets 0x3f0c to 0x3f4c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sKs128a : Slice 16140 wKs128a := by unfold Slice wKs128a; decide +kernel
theorem dKs128a : wKs128a.map decode = iKs128a.map some := by decide +kernel
theorem gKs128a : ∀ i ∈ iKs128a, Good i := by
  unfold iKs128a
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainKs128a (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iKs128a s) → Q (runI iKs128a s)) :
    chain Q iKs128a s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iKs128a (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iKs128a
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _))))))))))))))))), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachKs128a {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 16140) (hal : s.spAligned = true)
    (h : (runI iKs128a s).status = .Running →
      (runI iKs128a s).pc = pl.base + BitVec.ofNat 64 16204 →
      (P pl ex).CodeLoaded (runI iKs128a s).mem → (runI iKs128a s).sp = s.sp →
      Mono s.mem (runI iKs128a s).mem → Reach cpu (P pl ex) (runI iKs128a s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sKs128a dKs128a gKs128a (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainKs128a s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.Ks128aRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `Ks128a`
(function offsets 0xf4c to 0xf8c of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.Ks128aSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iKs128a T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iKs128a) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iKs128a s) sym := T.run_agree run_eq.1 s

theorem out_v0 (s : State) : (runI iKs128a s).vregs.regs 0#5 =
    (s.vregs.regs 24#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 0 (by decide)]
  show T.E.den s (.v 24#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v1 (s : State) : (runI iKs128a s).vregs.regs 1#5 =
    (s.vregs.regs 24#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 1 (by decide)]
  show T.E.den s (.v 24#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v2 (s : State) : (runI iKs128a s).vregs.regs 2#5 =
    (s.vregs.regs 24#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 2 (by decide)]
  show T.E.den s (.v 24#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v5 (s : State) : (runI iKs128a s).vregs.regs 5#5 =
    (s.vregs.regs 28#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 5 (by decide)]
  show T.E.den s (.v 28#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v6 (s : State) : (runI iKs128a s).vregs.regs 6#5 =
    (s.vregs.regs 28#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 6 (by decide)]
  show T.E.den s (.v 28#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v7 (s : State) : (runI iKs128a s).vregs.regs 7#5 =
    (s.vregs.regs 28#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 7 (by decide)]
  show T.E.den s (.v 28#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v10 (s : State) : (runI iKs128a s).vregs.regs 10#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 10 (by decide)]
  show T.E.den s (.v 29#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v11 (s : State) : (runI iKs128a s).vregs.regs 11#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 11 (by decide)]
  show T.E.den s (.v 29#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v12 (s : State) : (runI iKs128a s).vregs.regs 12#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 12 (by decide)]
  show T.E.den s (.v 29#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v15 (s : State) : (runI iKs128a s).vregs.regs 15#5 =
    (add4s (s.vregs.regs 30#5) (insX 32 0 (((0x0001#16).zeroExtend 64) <<< 0) 0#128)) := by
  rw [(agree s).v, T.snap_v run_eq.2 15 (by decide)]
  show T.E.den s (.add4s (.v 30#5) (.insX 32 0 (.lit (((0x0001#16).zeroExtend 64) <<< 0)) (.lit 0#128))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v16 (s : State) : (runI iKs128a s).vregs.regs 16#5 =
    (add4s (add4s (s.vregs.regs 30#5) (insX 32 0 (((0x0001#16).zeroExtend 64) <<< 0) 0#128)) (insX 32 0 (((0x0001#16).zeroExtend 64) <<< 0) 0#128)) := by
  rw [(agree s).v, T.snap_v run_eq.2 16 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 30#5) (.insX 32 0 (.lit (((0x0001#16).zeroExtend 64) <<< 0)) (.lit 0#128))) (.insX 32 0 (.lit (((0x0001#16).zeroExtend 64) <<< 0)) (.lit 0#128))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v17 (s : State) : (runI iKs128a s).vregs.regs 17#5 =
    (s.vregs.regs 30#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 17 (by decide)]
  show T.E.den s (.v 30#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v25 (s : State) : (runI iKs128a s).vregs.regs 25#5 =
    (insX 32 0 (((0x0001#16).zeroExtend 64) <<< 0) 0#128) := by
  rw [(agree s).v, T.snap_v run_eq.2 25 (by decide)]
  show T.E.den s (.insX 32 0 (.lit (((0x0001#16).zeroExtend 64) <<< 0)) (.lit 0#128)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x6 (s : State) : (runI iKs128a s).regs.regs 6#5 =
    (((0x000a#16).zeroExtend 64) <<< 0) := by
  rw [(agree s).x, T.snap_x run_eq.2 6 (by decide)]
  show T.A.den s (.lit (((0x000a#16).zeroExtend 64) <<< 0)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[6#5, 11#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([6#5, 11#5] : List (BitVec 5))) :
    (runI iKs128a s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([6#5, 11#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[0#5, 1#5, 2#5, 5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 15#5, 16#5, 17#5, 25#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5, 2#5, 5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 15#5, 16#5, 17#5, 25#5] : List (BitVec 5))) :
    (runI iKs128a s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 1#5, 2#5, 5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 15#5, 16#5, 17#5, 25#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iKs128a s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.Ks128aSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.TailLib
/-! # Shared pieces of the 64-byte and 16-byte tail loops of the seal kernel

Facts from `Hyp` (placement, CPU bits, `KernelPre`, the buffers' layout, `sp` alignment), memory
permissions in the form the generated segments take (`Rd`, `Wr`), the values of loaded blocks
(`vbytes`, `umovL`), the ciphertext 16 bytes at a time, one Poly1305 block on the registers, and
the fetch of `poly_mul` at a text offset. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S.TB

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## From `Hyp` -/

section hyp
variable {c : Ctx}

theorem hP (hc : Hyp c) : bsslAeadLib.Placeable c.env.pl := placeable hc.entry.1

theorem hcpu (hc : Hyp c) : CpuHas kbits c.cpu := by
  intro b hb
  simp only [kbits, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact (cpuOk hc.entry.1).1
  · exact (cpuOk hc.entry.1).2

theorem pre (hc : Hyp c) : KernelPre c.g c.s0 ∧ c.g.io.Ok := by
  have h := W.unwithin hc.within
  simp only [kernelSealSpec] at h
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  unfold IoBuf.pre at h2
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at h2
  exact h2.1

theorem al (hc : Hyp c) {s : State} (h : s.sp = c.sp1) : s.spAligned = true := by
  have h0 : (c.s0.sp &&& 0b1111#64) = 0#64 := hc.entry.2.2.2.2.1
  unfold State.spAligned
  rw [h]
  unfold Ctx.sp1
  have e : ∀ x : BitVec 64, (x &&& 0b1111#64).toNat = x.toNat % 16 := by
    intro x
    rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have h1 : c.s0.sp.toNat % 16 = 0 := by
    have := congrArg BitVec.toNat h0; rw [e] at this; simpa using this
  simp only [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [e, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

end hyp

/-! ## Permissions -/

/-! ## Values -/

theorem extract8_eq (w : BitVec 128) (i : Nat) :
    w.extractLsb' (8 * i) 8 = BitVec.ofNat 8 (w.toNat / 256 ^ i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]]

theorem leBytesToNum_vbytes (w : BitVec 128) : leBytesToNum (vbytes w) = w.toNat := by
  have e : vbytes w = (List.range 16).map fun i => BitVec.ofNat 8 (w.toNat / 256 ^ i) := by
    simp only [vbytes, extract8_eq]
  rw [e, leBytesToNum_leBytes]
  exact Nat.mod_eq_of_lt (by have := w.isLt; simpa using this)

/-! ## The ciphertext 16 bytes at a time -/

/-! ## One Poly1305 block on the registers -/

/-! ## `poly_mul` fetched at a text offset -/

/-! ## Memory at the labels -/

/-! ## Chained Poly1305 blocks and `poly_mul` as a step -/

/-! ## 64 bytes at a time -/

end AeadNoLeaksK9S.TB
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.S128Call
/-! # The memory before the AD call of the ≤128-byte path

From `memPre` (the AD as on entry, on its own or inside the output region) to the form
`hashAd_call` takes: the AD as bytes `bytesIn ro adPtr ad` beside `Lent`, both below `2^48`, and a
frame `F` that gives `memK 0` back. Inside the output region the AD is carved out of the buffers
(`C.carve`); its bytes in the current memory are those of the entry memory because both own the
output region with the same contents (`C.same_read`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S.Q128

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl AeadNoLeaksK9Kern AeadNoLeaksK9Kern.W
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- Copied from `ChachaPolyGlueOpen.bnd_lent`. -/
theorem bnd_lent {pl : Placement} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (Lent pl) ∗ F) : Bnd (Lent pl) := by
  unfold Lent at h ⊢
  obtain ⟨F1, h1⟩ := wl h
  obtain ⟨F2, h2⟩ := wr h
  refine Bnd_sep (bnd_roData h1) ?_
  unfold weakGot at h2 ⊢
  obtain ⟨F3, h3⟩ := wl h2
  obtain ⟨F4, h4⟩ := wr h2
  exact Bnd_sep (Bnd_bytesRO _ _ (rng_bytesRO h3 (by simp [zeros])))
    (Bnd_bytesRO _ _ (rng_bytesRO h4 (by simp [zeros])))

/-- Copied from `ChachaPolyXGlue.readBytes_congr`. -/
theorem readBytes_congr {m0 m1 : Memory} : ∀ (a : BitVec 64) (n : Nat),
    (∀ i < n, m0.read8 (a + BitVec.ofNat 64 i) = m1.read8 (a + BitVec.ofNat 64 i)) →
    m0.readBytes a n = m1.readBytes a n
  | _, 0, _ => rfl
  | a, n + 1, h => by
    simp only [Memory.readBytes]
    have h0 := h 0 (by omega)
    simp only [BitVec.add_zero] at h0
    have ih := readBytes_congr (m0 := m0) (m1 := m1) (a + 1#64) n fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this
    rw [h0, ih]

theorem io_out (b : IoBuf) (y : List (BitVec 8)) (hna : b.NoAlias) :
    ∃ A : SepProp, ioMid b y 0 = (b.out ↦ₛ b.o) ∗ A := by
  unfold IoBuf.NoAlias at hna
  unfold ioMid
  cases hm : b.mode with
  | inPlace => exact ⟨emp, by simp [sepConj_emp]⟩
  | separate ro =>
    refine ⟨bytesIn ro b.inp b.x, ?_⟩
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    ac_rfl
  | overlap => exact absurd hm hna

theorem io_pre (b : IoBuf) (hna : b.NoAlias) :
    ∃ A : SepProp, b.pre = (b.out ↦ₛ b.o) ∗ A := by
  unfold IoBuf.NoAlias at hna
  unfold IoBuf.pre
  cases hm : b.mode with
  | inPlace => exact ⟨⌜b.Ok⌝, by ac_rfl⟩
  | separate ro => exact ⟨⌜b.Ok⌝ ∗ bytesIn ro b.inp b.x, by ac_rfl⟩
  | overlap => exact absurd hm hna

theorem addr_of_inRegion {b y : BitVec 64} {l : Nat} (hR : UserSpace.Range b l) (hy : InRegion b l y) :
    UserSpace.Addr y := by
  unfold UserSpace.Range at hR
  unfold InRegion at hy
  unfold UserSpace.Addr
  have e : y = b + (y - b) := by bv_omega
  rw [e, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

theorem range_of_addrs {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (h : ∀ i < n, UserSpace.Addr (a + BitVec.ofNat 64 i)) : UserSpace.Range a n := by
  unfold UserSpace.Range
  have h0 : a.toNat < 2 ^ 48 := by
    have := h 0 hn; unfold UserSpace.Addr at this; simpa using this
  by_contra hc
  have hi : 2 ^ 48 - a.toNat < n := by omega
  have := h _ hi
  unfold UserSpace.Addr at this
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  have : (a.toNat + (2 ^ 48 - a.toNat) % 2 ^ 64) % 2 ^ 64 = 2 ^ 48 := by
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ 48 - a.toNat < 2 ^ 64)]; omega
  omega

/-- The output region reads the same in a memory satisfying `memPre` as on entry. -/
theorem out_same (c : Ctx) (hc : Hyp c) {m : Memory} (hm : m ⊨ c.memPre) (y : BitVec 64)
    (hy : InRegion c.g.io.out c.g.io.o.length y) : m.read8 y = c.s0.mem.read8 y := by
  have hna : c.g.io.NoAlias := (TB.pre hc).1.1
  obtain ⟨A, hA⟩ := io_out c.g.io c.ct hna
  obtain ⟨B, hB⟩ := io_pre c.g.io hna
  have h1 := unwithin hm
  unfold Ctx.memPre at h1
  rw [hA, sepConj_assoc, sepConj_assoc] at h1
  have h0 := unwithin hc.within
  simp only [kernelSealSpec] at h0
  rw [hB, sepConj_assoc, sepConj_assoc] at h0
  have h0b := (sat_pure_sep.mp h0).2
  rw [sepConj_assoc, sepConj_assoc] at h0b
  exact C.same_read (C.det_bytes hy) h1 h0b

/-- The AD and the lent data in the form of `hashAd_call`, and the way back to `memK 0`. -/
theorem pre_call (c : Ctx) (hc : Hyp c) {m : Memory} (hm : m ⊨ c.memPre) :
    ∃ (ro : Bool) (F : SepProp), Bnd (bytesIn ro c.adPtr c.g.ad ∗ Lent c.env.pl) ∧
      (m ⊨ (bytesIn ro c.adPtr c.g.ad ∗ Lent c.env.pl) ∗ F) ∧
      ∀ m' : Memory, (m' ⊨ (bytesIn ro c.adPtr c.g.ad ∗ Lent c.env.pl) ∗ F) → m' ⊨ c.memK 0 := by
  have hp := TB.pre hc
  have hna : c.g.io.NoAlias := hp.1.1
  have hadl : c.g.ad.length < 2 ^ 64 := by
    rw [← hp.1.2.2.2.2.2.1]; exact BitVec.isLt _
  have hsame := out_same c hc hm
  have hm' := hm
  unfold Ctx.memPre at hm'
  have hL : Bnd (Lent c.env.pl) := by
    obtain ⟨F1, h1⟩ := wr hm'
    obtain ⟨F2, h2⟩ := wr h1
    obtain ⟨F3, h3⟩ := wr h2
    obtain ⟨F4, h4⟩ := wr h3
    obtain ⟨F5, h5⟩ := wr h4
    exact bnd_lent h5
  obtain ⟨A, hA⟩ := io_out c.g.io c.ct hna
  have hRo : 0 < c.g.io.o.length → UserSpace.Range c.g.io.out c.g.io.o.length := by
    intro hn
    obtain ⟨F1, h1⟩ := wl hm'
    rw [hA] at h1
    obtain ⟨F2, h2⟩ := wl h1
    exact rng_bytes h2 hn
  obtain ⟨G1, g1⟩ := wr hm'
  obtain ⟨G2, g2⟩ := wl g1
  have hu := unwithin hm'
  unfold Ctx.memK Ctx.rest
  revert g2 hu
  cases c.g.adAt with
  | own ro =>
    intro g2 hu
    simp only [argPre, argPost] at g2 hu ⊢
    refine ⟨ro, ioMid c.g.io c.ct 0 ∗ (c.data ↦ₛ c.dataBytes) ∗ bytesIn c.g.roE c.g.exPtr c.g.ex ∗
      (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗ c.R, ?_, ?_, ?_⟩
    · exact Bnd_sep (Bnd_bytesIn' ro _ _ (fun hn => rng_bytesIn g2 hn)) hL
    · exact Satisfies.of_eq hu (by ac_rfl)
    · intro m' h'
      exact Satisfies.of_eq h' (by ac_rfl)
  | inside =>
    intro _ hu
    simp only [argPre, argPost] at hu ⊢
    have hu2 : m ⊨ ⌜ReadInside c.s0 c.adPtr c.g.ad c.g.outRegion⌝ ∗ (ioMid c.g.io c.ct 0 ∗
        ((c.data ↦ₛ c.dataBytes) ∗ bytesIn c.g.roE c.g.exPtr c.g.ex ∗
          (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗ Lent c.env.pl ∗ c.R)) :=
      Satisfies.of_eq hu (by ac_rfl)
    obtain ⟨hri, h2⟩ := sat_pure_sep.mp hu2
    have hin : ∀ i < c.g.ad.length,
        InRegion c.g.io.out c.g.io.o.length (c.adPtr + BitVec.ofNat 64 i) := by
      intro i hi
      obtain ⟨r, hr, hr2⟩ := hri.2 i hi
      simp only [KernelG.outRegion, List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      exact hr2
    have hfix : ∀ y, InRegion c.adPtr c.g.ad.length y → C.Det (ioMid c.g.io c.ct 0) y := by
      intro y hy
      have := hin _ hy
      rw [C.add_sub_toNat] at this
      rw [hA]
      exact C.det_sepL (C.det_bytes this)
    have hcv := C.carve hadl hfix h2
    have hrd : m.readBytes c.adPtr c.g.ad.length = c.g.ad := by
      exact (readBytes_congr _ _ fun i hi => hsame _ (hin i hi)).trans hri.1
    rw [hrd] at hcv
    refine ⟨false, C.Sub (ioMid c.g.io c.ct 0) c.adPtr c.g.ad ∗ (c.data ↦ₛ c.dataBytes) ∗
      bytesIn c.g.roE c.g.exPtr c.g.ex ∗ (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗ c.R,
      ?_, ?_, ?_⟩
    · refine Bnd_sep (Bnd_bytesIn' false _ _ fun hn => ?_) hL
      have ho : 0 < c.g.io.o.length := by
        have := hin 0 hn
        unfold InRegion at this
        omega
      exact range_of_addrs hn fun i hi => addr_of_inRegion (hRo ho) (hin i hi)
    · rw [C.bytesIn_false]
      exact Satisfies.of_eq hcv (by ac_rfl)
    · intro m' h'
      rw [C.bytesIn_false] at h'
      have h3 : m' ⊨ ((c.adPtr ↦ₛ c.g.ad) ∗ C.Sub (ioMid c.g.io c.ct 0) c.adPtr c.g.ad) ∗
          ((c.data ↦ₛ c.dataBytes) ∗ bytesIn c.g.roE c.g.exPtr c.g.ex ∗
            (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗ Lent c.env.pl ∗ c.R) :=
        Satisfies.of_eq h' (by ac_rfl)
      have h4 := sat_sep_mono h3 (C.uncarve _ _ _)
      rw [emp_sepConj]
      exact h4

end AeadNoLeaksK9S.Q128
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.S128Round
/-! # The ≤128-byte path's double round on three horizontal blocks (offsets `0xf8c–0x1128`)

Block A = rows `v0, v5, v10, v15`, B = `v1, v6, v11, v16`, C = `v2, v7, v12, v17`; one pass of the
generated segment `Ks128R` is `dblH` on each. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK9S.Q128

open Arm64 AeadNoLeaksK9Kern ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem round3 (s : State) (h26 : s.vregs.regs 26#5 = rol8C) :
    rowsJ (runI iKs128R s) 0 = dblH (rowsJ s 0) ∧ rowsJ (runI iKs128R s) 1 = dblH (rowsJ s 1) ∧
      rowsJ (runI iKs128R s) 2 = dblH (rowsJ s 2) := by
  have k1 : (runI iKs128RP1 s).vregs.regs 26#5 = s.vregs.regs 26#5 :=
    Ks128RSeg.P1.v_keep s _ (by decide)
  have k2 : ∀ t : State, (runI iKs128RP2 t).vregs.regs 26#5 = t.vregs.regs 26#5 :=
    fun t => Ks128RSeg.P2.v_keep t _ (by decide)
  have k3 : ∀ t : State, ∀ i, i ∉ ([5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 15#5, 16#5, 17#5] : List (BitVec 5)) →
      (runI iKs128RP3 t).vregs.regs i = t.vregs.regs i := fun t i h => Ks128RSeg.P3.v_keep t i h
  simp only [rowsJ, Ks128RSeg.runI_parts, Nat.reduceAdd]
  simp only [Ks128RSeg.P3.out_v5, Ks128RSeg.P3.out_v6, Ks128RSeg.P3.out_v7, Ks128RSeg.P3.out_v10,
    Ks128RSeg.P3.out_v11, Ks128RSeg.P3.out_v12, Ks128RSeg.P3.out_v15, Ks128RSeg.P3.out_v16,
    Ks128RSeg.P3.out_v17, k3 _ 0#5 (by decide), k3 _ 1#5 (by decide), k3 _ 2#5 (by decide)]
  simp only [Ks128RSeg.P2.out_v0, Ks128RSeg.P2.out_v1, Ks128RSeg.P2.out_v2, Ks128RSeg.P2.out_v5,
    Ks128RSeg.P2.out_v6, Ks128RSeg.P2.out_v7, Ks128RSeg.P2.out_v10, Ks128RSeg.P2.out_v11,
    Ks128RSeg.P2.out_v12, Ks128RSeg.P2.out_v15, Ks128RSeg.P2.out_v16, Ks128RSeg.P2.out_v17, k2]
  simp only [Ks128RSeg.P1.out_v0, Ks128RSeg.P1.out_v1, Ks128RSeg.P1.out_v2, Ks128RSeg.P1.out_v5,
    Ks128RSeg.P1.out_v6, Ks128RSeg.P1.out_v7, Ks128RSeg.P1.out_v10, Ks128RSeg.P1.out_v11,
    Ks128RSeg.P1.out_v12, Ks128RSeg.P1.out_v15, Ks128RSeg.P1.out_v16, Ks128RSeg.P1.out_v17, k1, h26]
  simp only [dblH, qrH]
  exact ⟨trivial, trivial, trivial⟩

end AeadNoLeaksK9S.Q128
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.S128Math
/-! # Seal ≤128-byte path: block states, row vectors, keystream slots, the Poly1305 key

The first part is copied from the main-loop prover's `MainMath.lean` (namespace `ML`), into this
module's own namespace so that the two proofs do not depend on each other. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S.Q128

open Arm64 AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem stB_eq (c : Ctx) (b : Nat) :
    stB c b = [C0, C1, C2, C3, kw c 0, kw c 1, kw c 2, kw c 3, kw c 4, kw c 5, kw c 6, kw c 7,
      BitVec.ofNat 32 b, nw c 0, nw c 1, nw c 2] := by
  simp [stB, initState, constants, leWords, List.range, List.range.loop, kw, nw, C0, C1, C2, C3]

theorem stB_length (c : Ctx) (b : Nat) : (stB c b).length = 16 := by rw [stB_eq]; rfl

/-! ## Rows as four lanes -/

theorem byte_app4 (b0 b1 b2 b3 : BitVec 8) :
    (b3.append (b2.append (b1.append b0))).extractLsb' 0 8 = b0 ∧
    (b3.append (b2.append (b1.append b0))).extractLsb' 8 8 = b1 ∧
    (b3.append (b2.append (b1.append b0))).extractLsb' 16 8 = b2 ∧
    (b3.append (b2.append (b1.append b0))).extractLsb' 24 8 = b3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.append_eq, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
      Bool.true_and] <;>
    interval_cases i <;> simp

theorem ser16 (bs : List (BitVec 8)) (h : bs.length = 16) :
    serialize [leWord bs 0, leWord bs 1, leWord bs 2, leWord bs 3] = bs := by
  match bs, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
    have e0 : serialize ([] : List (BitVec 32)) = [] := rfl
    simp only [serialize_cons, leWord, e0, List.append_nil,
      List.getElem!_cons_succ, List.getElem!_cons_zero, Nat.reduceMul, Nat.reduceAdd,
      (byte_app4 _ _ _ _).1, (byte_app4 _ _ _ _).2.1, (byte_app4 _ _ _ _).2.2.1, (byte_app4 _ _ _ _).2.2.2,
      List.cons_append, List.nil_append]

theorem ofLe_v4 (bs : List (BitVec 8)) (h : bs.length = 16) :
    ofLe bs = v4 (leWord bs 0) (leWord bs 1) (leWord bs 2) (leWord bs 3) := by
  apply BitVec.eq_of_toNat_eq
  rw [← TB.leBytesToNum_vbytes (v4 _ _ _ _), vbytes_v4, ser16 bs h]
  unfold ofLe
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := AeadNoLeaksK9Kern.leBytesToNum_lt bs
  rw [h] at this
  simpa using this

theorem sigmaV_eq : sigmaV = v4 C0 C1 C2 C3 := by decide

theorem getElem!_take' (l : List (BitVec 8)) (n i : Nat) (h : i < n) : (l.take n)[i]! = l[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, h, if_true]

theorem getElem!_drop' (l : List (BitVec 8)) (n i : Nat) : (l.drop n)[i]! = l[n + i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]

theorem leWord_take (l : List (BitVec 8)) (n i : Nat) (h : 4 * i + 4 ≤ n) :
    leWord (l.take n) i = leWord l i := by
  unfold leWord
  rw [getElem!_take' _ _ _ (by omega), getElem!_take' _ _ _ (by omega), getElem!_take' _ _ _ (by omega),
    getElem!_take' _ _ _ (by omega)]

theorem leWord_drop (l : List (BitVec 8)) (m i : Nat) :
    leWord (l.drop (4 * m)) i = leWord l (m + i) := by
  unfold leWord
  rw [getElem!_drop', getElem!_drop', getElem!_drop', getElem!_drop']
  simp only [show 4 * m + (4 * i + 3) = 4 * (m + i) + 3 by omega, show 4 * m + (4 * i + 2) = 4 * (m + i) + 2 by omega,
    show 4 * m + (4 * i + 1) = 4 * (m + i) + 1 by omega, show 4 * m + 4 * i = 4 * (m + i) by omega]

theorem keyV1_eq (c : Ctx) (hk : c.g.key.length = 32) : keyV1 c = v4 (kw c 0) (kw c 1) (kw c 2) (kw c 3) := by
  unfold keyV1
  rw [ofLe_v4 _ (by simp [hk]), leWord_take _ _ _ (by omega), leWord_take _ _ _ (by omega),
    leWord_take _ _ _ (by omega), leWord_take _ _ _ (by omega)]; rfl

theorem keyV2_eq (c : Ctx) (hk : c.g.key.length = 32) : keyV2 c = v4 (kw c 4) (kw c 5) (kw c 6) (kw c 7) := by
  unfold keyV2
  rw [ofLe_v4 _ (by simp [hk]), show (16 : Nat) = 4 * 4 from rfl, leWord_drop, leWord_drop, leWord_drop,
    leWord_drop]; rfl

theorem leWord_zeros_nonce (c : Ctx) (i : Nat) :
    leWord (zeros 4 ++ c.g.nonce) (1 + i) = nw c i := by
  rw [show nw c i = leWord ((zeros 4 ++ c.g.nonce).drop (4 * 1)) i by unfold nw; simp [zeros],
    leWord_drop]

theorem leWord_zeros0 (l : List (BitVec 8)) : leWord (zeros 4 ++ l) 0 = 0#32 := by
  simp [leWord, zeros]

theorem ctrV_eq (c : Ctx) (hn : c.g.nonce.length = 12) : ctrV c = v4 0#32 (nw c 0) (nw c 1) (nw c 2) := by
  unfold ctrV
  rw [ofLe_v4 _ (by simp [hn, zeros]), leWord_zeros0, show (1 : Nat) = 1 + 0 from rfl, leWord_zeros_nonce,
    show (2 : Nat) = 1 + 1 from rfl, leWord_zeros_nonce, show (3 : Nat) = 1 + 2 from rfl, leWord_zeros_nonce]

/-! ## Slots -/

theorem serialize_drop (l : List (BitVec 32)) (m : Nat) : (serialize l).drop (4 * m) = serialize (l.drop m) := by
  induction l generalizing m with
  | nil => simp [serialize]
  | cons w l ih =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [serialize_cons, List.drop_succ_cons, show 4 * (m + 1) = 4 + 4 * m by omega, ← List.drop_drop,
        List.drop_left' (by simp), ih]

theorem serialize_take (l : List (BitVec 32)) (m : Nat) : (serialize l).take (4 * m) = serialize (l.take m) := by
  induction l generalizing m with
  | nil => simp [serialize]
  | cons w l ih =>
    cases m with
    | zero => simp [serialize]
    | succ m =>
      rw [serialize_cons, List.take_succ_cons, serialize_cons, show 4 * (m + 1) = 4 + 4 * m by omega,
        List.take_append, List.take_of_length_le (by simp)]
      simp only [List.length_cons, List.length_nil, show 4 + 4 * m - (0 + 1 + 1 + 1 + 1) = 4 * m by omega, ih]

theorem ser_chunk (l : List (BitVec 32)) (h : l.length = 16) (r : Nat) (hr : r < 4) :
    ((serialize l).drop (16 * r)).take 16 = serialize [l[4 * r]!, l[4 * r + 1]!, l[4 * r + 2]!, l[4 * r + 3]!] := by
  rw [show 16 * r = 4 * (4 * r) by omega, show (16 : Nat) = 4 * 4 from rfl, serialize_drop, serialize_take,
    list16_eta l h]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

theorem getElem!_zipWith16 (f : BitVec 32 → BitVec 32 → BitVec 32) (a b : List (BitVec 32)) (ha : a.length = 16)
    (hb : b.length = 16) (i : Nat) (hi : i < 16) : (List.zipWith f a b)[i]! = f a[i]! b[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem (show i < a.length by omega), List.getElem?_eq_getElem (show i < b.length by omega)]
  rfl

/-- A slot whose rows are the words of `rounds 10 st + st` holds block `b`. -/
theorem slot_of_rows (c : Ctx) (s : State) (j b : Nat)
    (h : ∀ r, r < 4 → s.vregs.regs (BitVec.ofNat 5 (5 * r + j)) =
      v4 ((rounds 10 (stB c b))[4 * r]! + (stB c b)[4 * r]!)
        ((rounds 10 (stB c b))[4 * r + 1]! + (stB c b)[4 * r + 1]!)
        ((rounds 10 (stB c b))[4 * r + 2]! + (stB c b)[4 * r + 2]!)
        ((rounds 10 (stB c b))[4 * r + 3]! + (stB c b)[4 * r + 3]!)) :
    SlotOk c s j b := by
  intro r hr
  have l1 : (rounds 10 (stB c b)).length = 16 := by rw [rounds_length, stB_length]
  have l2 := stB_length c b
  rw [h r hr, vbytes_v4, Ctx.kb, chacha20Block_eq, ← stB,
    ser_chunk _ (by rw [List.length_zipWith, l1, l2]; rfl) r hr,
    getElem!_zipWith16 _ _ _ l1 l2 _ (by omega), getElem!_zipWith16 _ _ _ l1 l2 _ (by omega),
    getElem!_zipWith16 _ _ _ l1 l2 _ (by omega), getElem!_zipWith16 _ _ _ l1 l2 _ (by omega)]


/-- The bytes of row `r` of block `b`'s output. -/
theorem row_bytes (c : Ctx) (b r : Nat) (hr : r < 4) :
    vbytes (v4 ((rounds 10 (stB c b))[4 * r]! + (stB c b)[4 * r]!)
        ((rounds 10 (stB c b))[4 * r + 1]! + (stB c b)[4 * r + 1]!)
        ((rounds 10 (stB c b))[4 * r + 2]! + (stB c b)[4 * r + 2]!)
        ((rounds 10 (stB c b))[4 * r + 3]! + (stB c b)[4 * r + 3]!)) = ((c.kb b).drop (16 * r)).take 16 := by
  have l1 : (rounds 10 (stB c b)).length = 16 := by rw [rounds_length, stB_length]
  have l2 := stB_length c b
  rw [vbytes_v4, Ctx.kb, chacha20Block_eq, ← stB,
    ser_chunk _ (by rw [List.length_zipWith, l1, l2]; rfl) r hr,
    getElem!_zipWith16 _ _ _ l1 l2 _ (by omega), getElem!_zipWith16 _ _ _ l1 l2 _ (by omega),
    getElem!_zipWith16 _ _ _ l1 l2 _ (by omega), getElem!_zipWith16 _ _ _ l1 l2 _ (by omega)]

end AeadNoLeaksK9S.Q128
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.S128FF
/-! # The ≤128-byte path: rows after the set-up, the feed-forward, the Poly1305 key

`Ks128a` (`0xf4c–0xf88`): blocks A, B, C start as the states of blocks 1, 2, 0. `Ks128F`
(`0x112c–0x1168`): the initial rows added back give keystream blocks 1 and 2 in slots 0 and 1, the
first row of block 0 clamped into `x16, x17`, its second row (`s`) into `v27`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK9S.Q128

open Arm64 AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem one4 : insX 32 0 (((0x0001#16).zeroExtend 64) <<< 0) 0#128 = v4 1#32 0#32 0#32 0#32 := by decide

theorem init_rows (c : Ctx) (hk : c.g.key.length = 32) (hn : c.g.nonce.length = 12) (s : State)
    (h24 : s.vregs.regs 24#5 = sigmaV) (h28 : s.vregs.regs 28#5 = keyV1 c)
    (h29 : s.vregs.regs 29#5 = keyV2 c) (h30 : s.vregs.regs 30#5 = ctrV c) :
    rowsJ (runI iKs128a s) 0 = rows (rounds (10 - 10) (stB c 1)) ∧
      rowsJ (runI iKs128a s) 1 = rows (rounds (10 - 10) (stB c 2)) ∧
      rowsJ (runI iKs128a s) 2 = rows (rounds (10 - 10) (stB c 0)) := by
  rw [sigmaV_eq] at h24
  rw [keyV1_eq c hk] at h28
  rw [keyV2_eq c hk] at h29
  rw [ctrV_eq c hn] at h30
  simp only [rowsJ, Nat.reduceAdd, Nat.sub_self, rounds, Function.iterate_zero, id, rows, stB_eq,
    List.getElem!_cons_succ, List.getElem!_cons_zero, Ks128aSeg.out_v0, Ks128aSeg.out_v1, Ks128aSeg.out_v2,
    Ks128aSeg.out_v5, Ks128aSeg.out_v6, Ks128aSeg.out_v7, Ks128aSeg.out_v10, Ks128aSeg.out_v11,
    Ks128aSeg.out_v12, Ks128aSeg.out_v15, Ks128aSeg.out_v16, Ks128aSeg.out_v17, h24, h28, h29, h30, one4,
    add4s_v4]
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- Slots 0 and 1 after the feed-forward. -/
theorem ff_slots (c : Ctx) (hk : c.g.key.length = 32) (hn : c.g.nonce.length = 12) (t : State)
    (hA : rowsJ t 0 = rows (rounds 10 (stB c 1))) (hB : rowsJ t 1 = rows (rounds 10 (stB c 2)))
    (h24 : t.vregs.regs 24#5 = sigmaV) (h25 : t.vregs.regs 25#5 = v4 1#32 0#32 0#32 0#32)
    (h28 : t.vregs.regs 28#5 = keyV1 c) (h29 : t.vregs.regs 29#5 = keyV2 c)
    (h30 : t.vregs.regs 30#5 = ctrV c) :
    SlotOk c (runI iKs128F t) 0 1 ∧ SlotOk c (runI iKs128F t) 1 2 := by
  rw [sigmaV_eq] at h24
  rw [keyV1_eq c hk] at h28
  rw [keyV2_eq c hk] at h29
  rw [ctrV_eq c hn] at h30
  simp only [rowsJ, rows, Prod.mk.injEq, Nat.reduceAdd] at hA hB
  obtain ⟨e0, e5, e10, e15⟩ := hA
  obtain ⟨e1, e6, e11, e16⟩ := hB
  refine ⟨?_, ?_⟩ <;> apply slot_of_rows <;> intro r hr <;>
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_zero, Ks128FSeg.out_v0, Ks128FSeg.out_v1,
      Ks128FSeg.out_v5, Ks128FSeg.out_v6, Ks128FSeg.out_v10, Ks128FSeg.out_v11, Ks128FSeg.out_v15,
      Ks128FSeg.out_v16, e0, e1, e5, e6, e10, e11, e15, e16, h24, h25, h28, h29, h30, add4s_v4, stB_eq,
      List.getElem!_cons_succ, List.getElem!_cons_zero, BitVec.add_zero, BitVec.zero_add] <;> rfl

theorem and_mod (a b k : Nat) : (a &&& b) % 2 ^ k = (a % 2 ^ k) &&& (b % 2 ^ k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_and]
  cases decide (i < k) <;> simp

theorem and_div (a b k : Nat) : (a &&& b) / 2 ^ k = (a / 2 ^ k) &&& (b / 2 ^ k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_div_two_pow, Nat.testBit_and]

theorem Mk_toNat : Mk.toNat = 0x0ffffffc0ffffffc0ffffffc0fffffff := by decide

theorem clamp_clamp (x : Nat) : clamp (clamp x) = clamp x := by
  unfold clamp; rw [Nat.and_assoc, Nat.and_self]

/-- The Poly1305 key from the feed-forward. -/
theorem ff_key (c : Ctx) (t : State)
    (hC : rowsJ t 2 = rows (rounds 10 (stB c 0))) (h24 : t.vregs.regs 24#5 = sigmaV)
    (h27 : t.vregs.regs 27#5 = Mk) (h28 : t.vregs.regs 28#5 = keyV1 c) (hk : c.g.key.length = 32) :
    keyR (runI iKs128F t).regs.regs = c.rN ∧ ((runI iKs128F t).regs.regs 16#5).toNat < 2 ^ 60 ∧
      ((runI iKs128F t).regs.regs 17#5).toNat < 2 ^ 60 ∧
      (runI iKs128F t).vregs.regs 27#5 = BitVec.ofNat 128 c.sN := by
  rw [sigmaV_eq] at h24
  rw [keyV1_eq c hk] at h28
  simp only [rowsJ, rows, Prod.mk.injEq, Nat.reduceAdd] at hC
  obtain ⟨e2, e7, -, -⟩ := hC
  have hw : vbytes (add4s (t.vregs.regs 2#5) (t.vregs.regs 24#5)) = (c.kb 0).take 16 := by
    have := row_bytes c 0 0 (by omega)
    simp only [Nat.mul_zero, Nat.zero_add, List.drop_zero] at this
    rw [← this, e2, h24, add4s_v4]
    simp only [stB_eq, List.getElem!_cons_succ, List.getElem!_cons_zero]
  have hs : vbytes (add4s (t.vregs.regs 7#5) (t.vregs.regs 28#5)) = ((c.kb 0).drop 16).take 16 := by
    have := row_bytes c 0 1 (by omega)
    simp only [Nat.mul_one, Nat.reduceAdd] at this
    rw [← this, e7, h28, add4s_v4]
    simp only [stB_eq, List.getElem!_cons_succ, List.getElem!_cons_zero]
  obtain ⟨w, hwd⟩ : ∃ w, w = add4s (t.vregs.regs 2#5) (t.vregs.regs 24#5) := ⟨_, rfl⟩
  rw [← hwd] at hw
  have wv : w.toNat = leBytesToNum ((c.kb 0).take 16) := by rw [← TB.leBytesToNum_vbytes, hw]
  have hmk : (w &&& Mk).toNat = clamp w.toNat := by
    rw [BitVec.toNat_and, Mk_toNat]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold keyR
    rw [Ks128FSeg.out_x16, Ks128FSeg.out_x17, h27, ← hwd, umovL_val, hmk, wv]
    rfl
  · rw [Ks128FSeg.out_x16, h27, ← hwd, umovL_lane, hmk]
    unfold clamp
    simp only [Nat.zero_mul, pow_zero, Nat.div_one]
    rw [and_mod]
    have := Nat.and_le_right (n := w.toNat % 2 ^ 64) (m := 0x0ffffffc0ffffffc0ffffffc0fffffff % 2 ^ 64)
    have e : (0x0ffffffc0ffffffc0ffffffc0fffffff : Nat) % 2 ^ 64 = 0x0ffffffc0fffffff := by norm_num
    rw [e] at this ⊢
    omega
  · rw [Ks128FSeg.out_x17, h27, ← hwd, umovL_lane, hmk]
    unfold clamp
    simp only [Nat.one_mul]
    rw [and_div]
    have := Nat.and_le_right (n := w.toNat / 2 ^ 64) (m := 0x0ffffffc0ffffffc0ffffffc0fffffff / 2 ^ 64)
    have e : (0x0ffffffc0ffffffc0ffffffc0fffffff : Nat) / 2 ^ 64 = 0x0ffffffc0ffffffc := by norm_num
    rw [e] at this ⊢
    have := Nat.mod_le (w.toNat / 2 ^ 64 &&& 0x0ffffffc0ffffffc) (2 ^ 64)
    omega
  · rw [Ks128FSeg.out_v27]
    apply BitVec.eq_of_toNat_eq
    rw [← TB.leBytesToNum_vbytes, hs, BitVec.toNat_ofNat]
    unfold Ctx.sN
    have := AeadNoLeaksK9Kern.leBytesToNum_lt (((c.kb 0).drop 16).take 16)
    have hl : (((c.kb 0).drop 16).take 16).length = 16 := by
      simp [Ctx.kb, AeadNoLeaksK9S.chacha20Block_length]
    rw [hl] at this
    rw [Nat.mod_eq_of_lt (by simpa using this)]

end AeadNoLeaksK9S.Q128
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.T16Lib
/-! # Helpers for the last partial block of the seal kernel (`0xc4c–0xd4c`)

Byte lanes of `ext #15` (rotate up), `ins b[0]`, `ext #1` (rotate down), `and`, `umov w, b[0]`,
`ldrb` as byte lists (copied from the open kernel's `T16Math`), the gather step, the masked
keystream, the last ciphertext bytes, branch fetches and conditions. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S.S16

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## Byte lanes -/

/-! ## The gather step and the mask -/

/-! ## The keystream and the last ciphertext bytes -/

/-! ## Branches and conditions -/

theorem sub1_ofNat (a : Nat) (ha : 1 ≤ a) (ha' : a < 2 ^ 38) :
    BitVec.ofNat 64 a - (0x001#12).zeroExtend 64 = BitVec.ofNat 64 (a - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.reducePow]
  rw [show ((0x001#12 : BitVec 12).zeroExtend 64).toNat = 1 by decide]
  omega

/-! ## Frame facts -/

end AeadNoLeaksK9S.S16
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.S128Loop
/-! # The ≤128-byte path's rounds loop (`0xf8c–0x1128`, `b.hi 0xf8c`)

Ten passes of `Ks128R` (a double round on each of the three horizontal blocks and
`subs x6, x6, #1`), counted down in `x6` from 10. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksK9S.Q128

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem r_x (s : State) (i : BitVec 5) (h : i ≠ 6#5) : (runI iKs128R s).regs.regs i = s.regs.regs i := by
  rw [Ks128RSeg.runI_parts, Ks128RSeg.P3.x_keep _ _ (by simpa using h), Ks128RSeg.P2.x_keep _ _ (by simp),
    Ks128RSeg.P1.x_keep _ _ (by simp)]

theorem r_x6 (s : State) : (runI iKs128R s).regs.regs 6#5 = s.regs.regs 6#5 - (0x001#12).zeroExtend 64 := by
  rw [Ks128RSeg.runI_parts, Ks128RSeg.P3.out_x6, Ks128RSeg.P2.x_keep _ _ (by simp),
    Ks128RSeg.P1.x_keep _ _ (by simp)]

theorem r_flags (s : State) : (runI iKs128R s).pstate =
    (AddWithCarry64 (s.regs.regs 6#5) (~~~((0x001#12).zeroExtend 64)) true).2 := by
  rw [Ks128RSeg.runI_parts, Ks128RSeg.P3.out_flags, Ks128RSeg.P2.x_keep _ _ (by simp),
    Ks128RSeg.P1.x_keep _ _ (by simp)]

theorem r_v (s : State) (i : BitVec 5)
    (h : i ∉ ([0#5, 1#5, 2#5, 5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 15#5, 16#5, 17#5, 20#5] : List (BitVec 5))) :
    (runI iKs128R s).vregs.regs i = s.vregs.regs i := by
  rw [Ks128RSeg.runI_parts, Ks128RSeg.P3.v_keep _ _ (by simp at h ⊢; tauto), Ks128RSeg.P2.v_keep _ _ h,
    Ks128RSeg.P1.v_keep _ _ h]

theorem r_mem (s : State) : (runI iKs128R s).mem = s.mem := by
  rw [Ks128RSeg.runI_parts, Ks128RSeg.P3.out_mem, Ks128RSeg.P2.out_mem, Ks128RSeg.P1.out_mem]

theorem sBrR : Slice 16616 [0x54fff328#32] := by unfold Slice; decide +kernel

theorem fBrR {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl)
    {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 16616) = some (.bCond .HI 0xfffffffffffffe64#64) :=
  fetch1 hP sBrR (by decide +kernel) (by decide) (by decide) (by decide +kernel) hCL

theorem pcq (b : BitVec 64) (a a' : Nat) (off : BitVec 64)
    (h : BitVec.ofNat 64 a + off = BitVec.ofNat 64 a') :
    b + BitVec.ofNat 64 a + off = b + BitVec.ofNat 64 a' := by rw [BitVec.add_assoc, h]

theorem rstep (c : Ctx) (hc : Hyp c) (s1 : State) (h26 : s1.vregs.regs 26#5 = rol8C)
    (hal : s1.spAligned = true) (Q : State → Prop)
    (hx : ∀ s, RInv c s1 0x112c 10 s → Reach c.cpu c.p s Q) (d : Nat) (s : State) (hd : d < 10)
    (hi : RInv c s1 0xf8c d s)
    (ih : d + 1 < 10 → ∀ s', RInv c s1 0xf8c (d + 1) s' → Reach c.cpu c.p s' Q) :
    Reach c.cpu c.p s Q := by
  have hP := TB.hP hc
  have hcpu := TB.hcpu hc
  refine reachKs128R hP s _ hi.run hi.cl (by rw [hi.pc]; rfl) (by
    have : s.spAligned = s1.spAligned := by simp [State.spAligned, hi.sp]
    rw [this]; exact hal) ?_
  intro hrun hpc hcl hsp _
  have h26' : s.vregs.regs 26#5 = rol8C := by rw [hi.vk _ (by decide)]; exact h26
  obtain ⟨e0, e1, e2⟩ := round3 s h26'
  have rr : ∀ b, rows (rounds d (stB c b)) = rows (rounds d (stB c b)) := fun _ => rfl
  have hstep : ∀ b, dblH (rows (rounds d (stB c b))) = rows (rounds (d + 1) (stB c b)) := by
    intro b
    rw [dblH_rows _ (by rw [rounds_length, stB_length]), rounds_succ]
  have hr0 : rowsJ (runI iKs128R s) 0 = rows (rounds (d + 1) (stB c 1)) := by rw [e0, hi.r0, hstep]
  have hr1 : rowsJ (runI iKs128R s) 1 = rows (rounds (d + 1) (stB c 2)) := by rw [e1, hi.r1, hstep]
  have hr2 : rowsJ (runI iKs128R s) 2 = rows (rounds (d + 1) (stB c 0)) := by rw [e2, hi.r2, hstep]
  clear rr
  have hx6 : (runI iKs128R s).regs.regs 6#5 = BitVec.ofNat 64 (10 - (d + 1)) := by
    rw [r_x6, hi.x6, S16.sub1_ofNat _ (by omega) (by omega)]; congr 1
  have hcond : ConditionHolds .HI (runI iKs128R s).pstate = decide (d + 1 < 10) := by
    rw [r_flags, hi.x6, hi_cmp]
    simp only [BitVec.toNat_ofNat]
    rw [show ((0x001#12 : BitVec 12).zeroExtend 64).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
    simp only [decide_eq_decide]; omega
  have kx : ∀ i : BitVec 5, i ≠ 6#5 → (runI iKs128R s).regs.regs i = s1.regs.regs i :=
    fun i h => by rw [r_x s i h]; exact hi.xk i h
  have kv : ∀ i : BitVec 5,
      i ∉ ([0#5, 1#5, 2#5, 5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 15#5, 16#5, 17#5, 20#5] : List (BitVec 5)) →
      (runI iKs128R s).vregs.regs i = s1.vregs.regs i :=
    fun i h => by rw [r_v s i h]; exact hi.vk i h
  have km : (runI iKs128R s).mem = s1.mem := by rw [r_mem]; exact hi.mem
  have ksp : (runI iKs128R s).sp = s1.sp := by rw [hsp]; exact hi.sp
  refine reach_bcond hrun (by rw [hpc]; exact fBrR hP hcl) ?_
  rw [hcond]
  generalize runI iKs128R s = t at *
  have mk : ∀ (o : Nat) (q : BitVec 64), q = c.pcAt o → RInv c s1 o (d + 1) { t with pc := q } :=
    fun o q hq => ⟨hrun, hcl, hq, ksp, hx6, kx, kv, km, hr0, hr1, hr2⟩
  by_cases hlt : d + 1 < 10
  · rw [decide_eq_true hlt, if_pos rfl]
    exact ih hlt _ (mk 0xf8c (t.pc + 0xfffffffffffffe64#64) (by rw [hpc]; exact pcq _ _ _ _ (by decide)))
  · rw [decide_eq_false hlt]
    simp only [Bool.false_eq_true, if_false]
    have h10 : d + 1 = 10 := by omega
    have := mk 0x112c (t.pc + 4#64) (by rw [hpc]; exact pcq _ _ _ _ (by decide))
    rw [h10] at this
    exact hx _ this

theorem loop (c : Ctx) (hc : Hyp c) (s1 : State) (h26 : s1.vregs.regs 26#5 = rol8C)
    (hal : s1.spAligned = true) (Q : State → Prop)
    (hx : ∀ s, RInv c s1 0x112c 10 s → Reach c.cpu c.p s Q) :
    ∀ s, RInv c s1 0xf8c 0 s → Reach c.cpu c.p s Q := by
  have main : ∀ e d s, 10 - d ≤ e + 1 → d < 10 → RInv c s1 0xf8c d s → Reach c.cpu c.p s Q := by
    intro e
    induction e with
    | zero => intro d s he hd hi; exact rstep c hc s1 h26 hal Q hx d s hd hi (fun h => absurd h (by omega))
    | succ e ih =>
      intro d s he hd hi
      exact rstep c hc s1 h26 hal Q hx d s hd hi (fun h s' hi' => ih (d + 1) s' (by omega) h hi')
  intro s hi
  exact main 9 0 s (by omega) (by omega) hi

end AeadNoLeaksK9S.Q128
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.S128Ok
/-! # At most 128 bytes (`0xf4c–0x1170`)

Three horizontal blocks set up as blocks 1, 2, 0 (`Ks128a`), ten double rounds (`S128Loop`), the
feed-forward and the Poly1305 key (`Ks128F`), `bl .Lpoly_hash_ad_internal` (`hashAd_call`, the AD
carved out of the output region when it lies there, `pre_call`), then `b 0x94c` with blocks 1 and 2
in slots 0 and 1: `TailInv c 0 2`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK9S.Q128

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sCall : Slice 16684 [0x97fffb55#32] := by unfold Slice; decide +kernel
theorem sB : Slice 16688 [0x17fffdf7#32] := by unfold Slice; decide +kernel

theorem fB {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl)
    {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 16688) = some (.b 0xfffffffffffff7dc#64) :=
  fetch1 hP sB (by decide +kernel) (by decide) (by decide) (by decide +kernel) hCL

theorem notin_sub {i : BitVec 5} {l l' : List (BitVec 5)} (hs : ∀ x ∈ l', x ∈ l) (h : i ∉ l) : i ∉ l' :=
  fun h' => h (hs _ h')

theorem slot_tr {c : Ctx} {s s' : State} {j b : Nat} (hj : j < 2)
    (hv : ∀ i : BitVec 5, i ≠ 20#5 → s'.vregs.regs i = s.vregs.regs i) (h : SlotOk c s j b) :
    SlotOk c s' j b := by
  intro r hr
  rw [hv]
  · exact h r hr
  · intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    simp at this; omega

theorem acc0 : acc3 0#64 0#64 0#64 = 0 := by decide

theorem s128_ok (c : Ctx) (hc : Hyp c) (ht : KTail c) : KS128 c := by
  intro s0 hp hn
  have hP := TB.hP hc
  have hcpu := TB.hcpu hc
  have hpre := (TB.pre hc).1
  have hk : c.g.key.length = 32 := hpre.2.1
  have hnl : c.g.nonce.length = 12 := hpre.2.2.1
  have hadl : c.g.ad.length < 2 ^ 64 := by
    rw [← hpre.2.2.2.2.2.1]; exact BitVec.isLt _
  refine reachKs128a hP s0 _ hp.run hp.cl (by rw [hp.pc]; rfl) (TB.al hc hp.sp) ?_
  intro hrunS hpcS hclS hspS _
  have ir := init_rows c hk hnl s0 hp.v24 hp.v28 hp.v29 hp.v30
  have s1x6 : (runI iKs128a s0).regs.regs 6#5 = BitVec.ofNat 64 (10 - 0) := by
    rw [Ks128aSeg.out_x6]; decide
  have s1v25 : (runI iKs128a s0).vregs.regs 25#5 = v4 1#32 0#32 0#32 0#32 := by
    rw [Ks128aSeg.out_v25, one4]
  have s1x : ∀ i : BitVec 5, i ∉ ([6#5, 11#5] : List (BitVec 5)) →
      (runI iKs128a s0).regs.regs i = s0.regs.regs i := fun i h => Ks128aSeg.x_keep s0 i h
  have s1v : ∀ i : BitVec 5,
      i ∉ ([0#5, 1#5, 2#5, 5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 15#5, 16#5, 17#5, 25#5] : List (BitVec 5)) →
      (runI iKs128a s0).vregs.regs i = s0.vregs.regs i := fun i h => Ks128aSeg.v_keep s0 i h
  have s1m : (runI iKs128a s0).mem = s0.mem := Ks128aSeg.out_mem s0
  generalize hs1 : runI iKs128a s0 = s1 at *
  have s1sp : s1.sp = c.sp1 := by rw [hspS]; exact hp.sp
  refine loop c hc s1 (by rw [s1v _ (by decide)]; exact hp.v26) (TB.al hc s1sp) _ ?_ s1
    ⟨hrunS, hclS, by rw [hpcS]; rfl, rfl, s1x6, fun _ _ => rfl, fun _ _ => rfl, rfl, ir.1, ir.2.1, ir.2.2⟩
  intro s hr
  have sx : ∀ i : BitVec 5, i ∉ ([6#5, 11#5] : List (BitVec 5)) → s.regs.regs i = s0.regs.regs i :=
    fun i h => by rw [hr.xk i (by rintro rfl; exact h (by decide)), s1x i h]
  have sv : ∀ i : BitVec 5,
      i ∉ ([0#5, 1#5, 2#5, 5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 15#5, 16#5, 17#5, 20#5, 25#5] : List (BitVec 5)) →
      s.vregs.regs i = s0.vregs.regs i := fun i h => by
    rw [hr.vk i (notin_sub (by decide) h), s1v i (notin_sub (by decide) h)]
  have ssp : s.sp = c.sp1 := by rw [hr.sp, s1sp]
  have h24 : s.vregs.regs 24#5 = sigmaV := by rw [sv _ (by decide)]; exact hp.v24
  have h25 : s.vregs.regs 25#5 = v4 1#32 0#32 0#32 0#32 := by rw [hr.vk _ (by decide)]; exact s1v25
  have h27 : s.vregs.regs 27#5 = Mk := by rw [sv _ (by decide)]; exact hp.v27
  have h28 : s.vregs.regs 28#5 = keyV1 c := by rw [sv _ (by decide)]; exact hp.v28
  have h29 : s.vregs.regs 29#5 = keyV2 c := by rw [sv _ (by decide)]; exact hp.v29
  have h30 : s.vregs.regs 30#5 = ctrV c := by rw [sv _ (by decide)]; exact hp.v30
  have sl := ff_slots c hk hnl s hr.r0 hr.r1 h24 h25 h28 h29 h30
  have fk := ff_key c s hr.r2 h24 h27 h28 hk
  refine reachKs128F hP s _ hr.run hr.cl (by rw [hr.pc]; rfl) (TB.al hc ssp) ?_
  intro hrunF hpcF hclF hspF _
  have fx : ∀ i : BitVec 5, i ∉ ([6#5, 11#5, 16#5, 17#5] : List (BitVec 5)) →
      (runI iKs128F s).regs.regs i = s0.regs.regs i := fun i h => by
    rw [Ks128FSeg.x_keep s i (notin_sub (by decide) h), sx i (notin_sub (by decide) h)]
  have fm : (runI iKs128F s).mem = s0.mem := by rw [Ks128FSeg.out_mem, hr.mem, s1m]
  have fsp : (runI iKs128F s).sp = c.sp1 := by rw [hspF, ssp]
  have hal : (runI iKs128F s).sp &&& 0b1111#64 = 0#64 := by
    have := TB.al hc fsp; simpa [State.spAligned] using this
  have h3 : (runI iKs128F s).regs.regs 3#5 = c.adPtr := by rw [fx _ (by decide), hp.x3]
  have f31 : (runI iKs128F s).vregs.regs 31#5 = lenV c := by
    rw [Ks128FSeg.v_keep s _ (by decide), sv _ (by decide)]; exact hp.v31
  obtain ⟨ro, F, hB, hmF, hback⟩ := pre_call c hc hp.mem
  generalize ht' : runI iKs128F s = t at *
  refine Reach.congr (mkS_self t) ?_
  rw [hpcF]
  refine hashAd_call hc.entry.1 sCall (off := 0xffffffffffffed54#64) (by decide +kernel)
    ⟨by decide, by decide⟩ (by decide) (by decide) hrunF hclF hal (ro := ro) (ad := c.g.ad) (F := F)
    (by rw [fx _ (by decide), hp.x4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hadl])
    (by rw [← keyR, fk.1]; exact clamp_clamp _)
    (by rw [fx _ (by decide)]; exact hp.x15) (by rw [fx _ (by decide), hp.x10]; decide)
    (by rw [h3]; exact hB) (by rw [h3, fm]; exact hmF) ?_
  intro sb r' ps' m' v' hrun' hcl' h10' hacc' hkeep hv' hm'
  have rk : ∀ i : BitVec 5, i.toNat ∉ hashAdWrites → i ≠ 30#5 → r' i = t.regs.regs i :=
    fun i h1 h2 => by rw [hkeep i h1, upd_ne _ _ h2]
  have r16 : r' 16#5 = t.regs.regs 16#5 := rk _ (by decide) (by decide)
  have r17 : r' 17#5 = t.regs.regs 17#5 := rk _ (by decide) (by decide)
  have ek : keyR r' = c.rN := by unfold keyR; rw [r16, r17]; exact fk.1
  rw [h3] at hm'
  rw [show c.env.pl.base + BitVec.ofNat 64 16684 + 4#64 = c.env.pl.base + BitVec.ofNat 64 16688 from
    pcq _ _ _ _ (by decide)]
  refine reach_b hrun' (fB hP hcl') ?_
  refine ht 0 2 _ ⟨⟨hrun', hcl', fsp, ?_, ?_, ?_, ?_⟩, ?_, by omega, by omega, by omega, by omega,
    ?_, ?_, ?_, ?_, ?_, hback _ hm'⟩
  · show r' 5#5 = _
    rw [rk _ (by decide) (by decide), fx _ (by decide)]; exact hp.x5
  · show r' 15#5 = _
    rw [rk _ (by decide) (by decide), fx _ (by decide)]; exact hp.x15
  · intro k h1 h2
    show r' k = _
    have hw : k.toNat ∉ hashAdWrites := by
      simp only [hashAdWrites, List.mem_cons, List.not_mem_nil, or_false]; omega
    have h30 : k ≠ 30#5 := by rintro rfl; simp at h2
    have hl : k ∉ ([6#5, 11#5, 16#5, 17#5] : List (BitVec 5)) := by
      intro hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> simp at h1
    rw [rk _ hw h30, fx _ hl]; exact hp.cs k h1 h2
  · show v' 31#5 = _
    rw [hv' _ (by decide)]; exact f31
  · exact pcq _ _ _ _ (by decide)
  · show r' 0#5 = _
    rw [rk _ (by decide) (by decide), fx _ (by decide), hp.x0]; simp
  · show r' 1#5 = _
    rw [rk _ (by decide) (by decide), fx _ (by decide), hp.x1]; simp
  · show r' 2#5 = _
    rw [rk _ (by decide) (by decide), fx _ (by decide), hp.x2, Nat.sub_zero]
  · intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact slot_tr (by omega) hv' sl.1
    · exact slot_tr (by omega) hv' sl.2
  · refine ⟨ek, ?_, ?_, ?_, h10', ?_⟩
    · show (r' 16#5).toNat < _; rw [r16]; exact fk.2.1
    · show (r' 17#5).toNat < _; rw [r17]; exact fk.2.2.1
    · show v' 27#5 = _; rw [hv' _ (by decide)]; exact fk.2.2.2
    · show accR r' % _ = _
      have e8 : t.regs.regs 8#5 = 0#64 := by rw [fx _ (by decide)]; exact hp.x8
      have e9 : t.regs.regs 9#5 = 0#64 := by rw [fx _ (by decide)]; exact hp.x9
      have e10 : t.regs.regs 10#5 = 0#64 := by rw [fx _ (by decide)]; exact hp.x10
      rw [e8, e9, e10, acc0, show (t.regs.regs 16#5).toNat + 2 ^ 64 * (t.regs.regs 17#5).toNat = c.rN
        from fk.1] at hacc'
      unfold accR
      rw [List.take_zero, List.append_nil]
      exact hacc'

end AeadNoLeaksK9S.Q128

namespace AeadNoLeaksK9S

theorem s128_ok_oai (c : Ctx) (hc : Hyp c) (ht : KTail c) : KS128 c := Q128.s128_ok c hc ht

end AeadNoLeaksK9S
end

theorem solution : type_of% @AeadNoLeaksK9S.s128_ok_oai := @AeadNoLeaksK9S.s128_ok_oai
