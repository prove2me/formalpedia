-- Prove2me | solution 1 for AesGcmDebianAll.internalOk_generic_aes_gcm_cipher_update_of_gcmOk
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T09:53:44.661238+00:00
-- url     : https://prove2.me/submissions/3951af15-5465-49aa-9ae9-97088ef182ab

import Definitions.hex_43.hex_6e.Def_AesGcmDebianAll_Cpu
import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math
import Definitions.hex_20.hex_68.Def_AesGcmDebianAll_PlacedObj
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Theorems.hex_02.hex_22.Thm_UserSpace_range_of_owns
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Theorems.hex_53.hex_1c.Thm_AesGcmDebianAll_ghashWord_pmull_of_gcmOk_v2
import Theorems.hex_cc.hex_ff.Thm_AesGcmDebianAll_publicOk_armv8_aes_gcm_encrypt_decrypt

section
section
/-! # GCTR, GHASH, counters and byte lists: the splitting facts used by `cipher_update` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllProvUpd

open AesGcmDebian AesGcmDebianAll AesGcmDebian.Fips197 AesGcmDebian.Sp80038D

theorem bytesOfBlock_length (v : BitVec 128) : (bytesOfBlock v).length = 16 := by
  simp [bytesOfBlock]

theorem blockOfBytes_bytesOfBlock (v : BitVec 128) : blockOfBytes (bytesOfBlock v) = v := by
  simp only [blockOfBytes, bytesOfBlock, List.range, List.range.loop, List.map_cons, List.map_nil,
    List.foldl_cons, List.foldl_nil, Nat.reduceSub, Nat.reduceMul]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem incN_add (a b : Nat) (X : BitVec 128) : incN a (incN b X) = incN (b + a) X := by
  induction b generalizing X with
  | zero => simp [incN]
  | succ b ih =>
    rw [show b + 1 + a = (b + a) + 1 by omega]
    exact ih (inc32 X)

theorem incN_succ' (n : Nat) (X : BitVec 128) : incN (n + 1) X = inc32 (incN n X) := by
  have := incN_add 1 n X
  exact this.symm

/-! ## 16-byte chunks -/

theorem chunks16_append (a b : List (BitVec 8)) (h : a.length % 16 = 0) :
    chunks16 (a ++ b) = chunks16 a ++ chunks16 b := by
  unfold chunks16
  have e : ((a ++ b).length + 15) / 16 = (a.length + 15) / 16 + (b.length + 15) / 16 := by
    rw [List.length_append]; omega
  rw [e, List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    have h16 : 16 * i + 16 ≤ a.length := by omega
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by
      rw [List.length_drop]; omega)]
  · refine List.map_congr_left fun i _ => ?_
    have : 16 * ((a.length + 15) / 16 + i) = a.length + 16 * i := by omega
    simp only [Function.comp, this]
    rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
      show a.length + 16 * i - a.length = 16 * i by omega]

theorem ghashFrom_ghashBytes (H : BitVec 128) (M c : List (BitVec 8)) (h : M.length % 16 = 0) :
    ghashFrom H (bytesOfBlock (ghashBytes H M)) c = bytesOfBlock (ghashBytes H (M ++ c)) := by
  unfold ghashFrom ghashBytes ghash
  rw [blockOfBytes_bytesOfBlock, chunks16_append M c h, List.map_append, List.foldl_append]

theorem zeroPad16_length (a : List (BitVec 8)) : (zeroPad16 a).length % 16 = 0 := by
  simp [zeroPad16]; omega

/-! ## GCTR, byte by byte -/

/-- Byte `j` of the key stream from the counter block `icb`. -/
def stream (key : List (BitVec 8)) (icb : BitVec 128) (j : Nat) : BitVec 8 :=
  (encrypt key (bytesOfBlock (incN (j / 16) icb))).getD (j % 16) 0

theorem encrypt_length (key inp : List (BitVec 8))
    (h : (expandedKey key).length = 16 * (rounds key.length + 1)) :
    (encrypt key inp).length = 16 := by
  unfold encrypt cipher xorBytes
  simp only [List.length_zipWith, List.length_take, List.length_drop, h]
  have : (shiftRows (subBytes (List.foldl (fun s j => List.zipWith (· ^^^ ·) (mixColumns (shiftRows (subBytes s)))
      (List.take 16 (List.drop (16 * (j + 1)) (expandedKey key)))) (List.zipWith (· ^^^ ·) inp
      (List.take 16 (List.drop (16 * 0) (expandedKey key))))
      (List.range (rounds key.length - 1))))).length = 16 := by
    simp [shiftRows]
  rw [this]; omega

section
variable (key : List (BitVec 8)) (hk : (expandedKey key).length = 16 * (rounds key.length + 1))
include hk

/-- `X` XORed with the key stream from position `0`. -/
theorem gctr_fold (icb : BitVec 128) (X : List (BitVec 8)) (n : Nat) (hn : n ≤ (X.length + 15) / 16) :
    ((List.range n).map fun i => (X.drop (16 * i)).take 16).foldl
      (fun (acc : List (BitVec 8) × BitVec 128) Xi =>
        (acc.1 ++ xorBytes Xi (encrypt key (bytesOfBlock acc.2)), inc32 acc.2)) ([], icb) =
    ((X.take (16 * n)).mapIdx (fun j b => b ^^^ stream key icb j), incN n icb) := by
  induction n with
  | zero => simp [incN]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Prod.mk.injEq]
    refine ⟨?_, (incN_succ' n icb).symm⟩
    rw [show 16 * (n + 1) = 16 * n + 16 by omega, List.take_add, List.mapIdx_append]
    congr 1
    have hl : (X.take (16 * n)).length = 16 * n := by rw [List.length_take]; omega
    apply List.ext_getElem
    · simp [xorBytes, encrypt_length key _ hk]
    intro j h1 h2
    simp only [xorBytes, List.getElem_zipWith, List.getElem_mapIdx, hl]
    have hj : j < 16 := by
      simp only [List.length_mapIdx, List.length_take] at h2; omega
    congr 1
    unfold stream
    rw [show (j + 16 * n) / 16 = n by omega, show (j + 16 * n) % 16 = j by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [encrypt_length key _ hk]; exact hj),
      Option.getD_some]

theorem gctr_eq (icb : BitVec 128) (X : List (BitVec 8)) :
    gctr key icb X = X.mapIdx (fun j b => b ^^^ stream key icb j) := by
  unfold gctr chunks16
  rw [gctr_fold key hk icb X _ (Nat.le_refl _)]
  show (X.take _).mapIdx _ = _
  rw [List.take_of_length_le (by omega)]

theorem ctrBytes_eq (iv : List (BitVec 8)) (off : Nat) (x : List (BitVec 8)) :
    ctrBytes key iv off x =
      x.mapIdx (fun j b => b ^^^ stream key (inc32 (preCounter key iv)) (off + j)) := by
  unfold ctrBytes
  rw [gctr_eq key hk]
  apply List.ext_getElem
  · simp [xorBytes]
  intro j h1 h2
  simp only [xorBytes, List.getElem_zipWith, List.getElem_drop, List.getElem_mapIdx,
    List.getElem_replicate]
  exact congrArg _ (by simp)

theorem ctrBytes_length (iv : List (BitVec 8)) (off : Nat) (x : List (BitVec 8)) :
    (ctrBytes key iv off x).length = x.length := by
  rw [ctrBytes_eq key hk]; simp

theorem ctrBytes_append (iv : List (BitVec 8)) (off : Nat) (a b : List (BitVec 8)) :
    ctrBytes key iv off (a ++ b) = ctrBytes key iv off a ++ ctrBytes key iv (off + a.length) b := by
  simp only [ctrBytes_eq key hk, List.mapIdx_append]
  congr 1
  apply List.ext_getElem (by simp)
  intro j _ _
  simp only [List.getElem_mapIdx]
  rw [show off + (j + a.length) = off + a.length + j by omega]

/-- At a block boundary the bulk kernel's `GCTR` is the message's key stream. -/
theorem gctr_incN (iv : List (BitVec 8)) (off : Nat) (hoff : off % 16 = 0) (x : List (BitVec 8)) :
    gctr key (incN (1 + off / 16) (preCounter key iv)) x = ctrBytes key iv off x := by
  have e : ∀ (X : BitVec 128) (n : Nat), incN n (inc32 X) = incN (1 + n) X := fun X n => by
    rw [show inc32 X = incN 1 X by simp only [incN], incN_add]
  have h : ∀ j, stream key (incN (1 + off / 16) (preCounter key iv)) j =
      stream key (inc32 (preCounter key iv)) (off + j) := by
    intro j
    unfold stream
    rw [show (off + j) % 16 = j % 16 by omega, e, incN_add,
      show 1 + off / 16 + j / 16 = 1 + (off + j) / 16 by omega]
  rw [gctr_eq key hk, ctrBytes_eq key hk]
  simp only [h]

end

/-! ## Little-endian fields -/

theorem uAt_congr (n : Nat) (a b : List (BitVec 8)) (off : Nat)
    (h : ∀ i < n, a.getD (off + i) 0 = b.getD (off + i) 0) : uAt n a off = uAt n b off := by
  unfold uAt
  suffices ∀ l : List Nat, (∀ i ∈ l, i < n) →
      l.foldr (fun i acc => acc * 256 + (a.getD (off + i) 0).toNat) 0 =
      l.foldr (fun i acc => acc * 256 + (b.getD (off + i) 0).toNat) 0 from
    this _ (fun i hi => List.mem_range.mp hi)
  intro l
  induction l with
  | nil => intro _; rfl
  | cons c l ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)), h c (hl c (by simp))]

end AesGcmAllProvUpd

end
end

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
theorem pointsToBytesRO_cons (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (a ↦ᵣ (b :: bs)) = (a ↦₈ᵣ b) ∗ ((a + 1#64) ↦ᵣ bs) := rfl
theorem pointsToBytesRO_nil (a : BitVec 64) : (a ↦ᵣ ([] : List (BitVec 8))) = emp := rfl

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

theorem pointsToBytesRO_append (a : BitVec 64) (xs ys : List (BitVec 8)) :
    (a ↦ᵣ (xs ++ ys)) = (a ↦ᵣ xs) ∗ ((a + BitVec.ofNat 64 xs.length) ↦ᵣ ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToBytesRO_nil]
  | cons x xs ih =>
    rw [List.cons_append, pointsToBytesRO_cons, pointsToBytesRO_cons, ih, sepConj_assoc]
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

theorem pure_sepConj_eq (φ : Prop) (hφ : φ) (P : SepProp) : (⌜φ⌝ ∗ P) = P := by
  ext h; rw [pure_sepConj_holds]; exact ⟨fun h => h.2, fun h => ⟨hφ, h⟩⟩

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

namespace AesGcmAllFw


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

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AesGcmAllFw

end
end

section
section
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmAllFw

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

/-- One step, keeping track of the loaded code. -/
theorem Reach.mkC {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running) (hCL : p.CodeLoaded m)
    (hf : p.fetchMem m pc = some i)
    (h : p.CodeLoaded (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)).mem →
      Reach cpu p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q := by
  have hst : Step p (mkS s0 pc r sp ps m v) (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) :=
    Step.exec hrun hf
  exact Reach.exec hrun hf hg (h (Arm64Facts.steps_codeLoaded_v2 (Steps.step hst (Steps.refl _)) hCL))

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- `pc + 4` at an address `base + k`. -/
theorem pc4 (b : BitVec 64) (k : Nat) :
    b + BitVec.ofNat 64 k + 4#64 = b + BitVec.ofNat 64 (k + 4) :=
  pc_add b k 4

/-! ## Loops -/

end AesGcmAllFw

end
end

section
section
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmAllLib.program pl ex`. No hook has its entry point inside the text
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

namespace AesGcmAllFw

open Arm64 Arm64.Obj AesGcmDebianAll

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  opensslDebianAesGcmAllLib.program pl ex

abbrev T : CodeBlock := opensslDebianAesGcmAllText

theorem lib_text : opensslDebianAesGcmAllLib.text = opensslDebianAesGcmAllText := by
  unfold opensslDebianAesGcmAllLib; rfl

theorem text_code : opensslDebianAesGcmAllText.code = opensslDebianAesGcmAllPlacedCode := by
  unfold opensslDebianAesGcmAllText; rfl

theorem code_length : opensslDebianAesGcmAllPlacedCode.length = 79792 := by decide +kernel

theorem text_length : opensslDebianAesGcmAllLib.text.code.length = 79792 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmAllText.align = 32 := by unfold opensslDebianAesGcmAllText; rfl

theorem text_weak : opensslDebianAesGcmAllText.weakRefs = [] := by unfold opensslDebianAesGcmAllText; rfl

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
    (opensslDebianAesGcmAllLib.text.patched pl).length = 79792 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = opensslDebianAesGcmAllLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

theorem placeable {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    opensslDebianAesGcmAllLib.Placeable pl := h.1
theorem gotRelaxed {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    GotRelaxed pl := h.2.1

theorem textPlaceable {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    opensslDebianAesGcmAllText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    pl.base.toNat + 79792 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) (e : String)
    (he : e ∈ opensslDebianAesGcmAllText.externs) : 79792 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((opensslDebianAesGcmAllText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (opensslDebianAesGcmAllText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 79792) :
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
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 79792) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (opensslDebianAesGcmAllLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 79792 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := opensslDebianAesGcmAllLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((opensslDebianAesGcmAllLib.text.patched pl).drop off).take 4)[k]'(by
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
    (hP : opensslDebianAesGcmAllLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 79792) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (opensslDebianAesGcmAllText.patchedWord pl off) := by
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
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 79792 by omega), Option.isSome_none,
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
    (h : opensslDebianAesGcmAllText.relocAt? off = none) :
    opensslDebianAesGcmAllText.patchedWord pl off = opensslDebianAesGcmAllText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (opensslDebianAesGcmAllPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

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
    (hi : i < W.length) : opensslDebianAesGcmAllText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 79792)
    (hr : opensslDebianAesGcmAllText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : opensslDebianAesGcmAllText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmAllText.symbols = some off) :
    opensslDebianAesGcmAllLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AesGcmAllFw

end
end

section
section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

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

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_cbz (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 false (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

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

theorem ex_sub_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc_sub,
    hd, hn, hk]

theorem ex_add_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    awc_false_fst, hd, hn, hk]

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

theorem ex_str64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ha, hn,
    Memory.writeSized, AddrMode.baseReg]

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
theorem ne_cmp (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  simp only [ConditionHolds, res_eq]; simp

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

end AesGcmAllFw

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

namespace AesGcmAllFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmDebianAll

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

theorem reloc_range {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) :
    off % 4 = 0 ∧ off + 4 ≤ 79792 ∧
      T.relocInRange pl r.kind off (pl.base + BitVec.ofNat 64 off) (T.relocTarget pl off r) := by
  have := (textPlaceable hP).relocs_ok r (reloc_mem h)
  rw [reloc_off h, show T.code = opensslDebianAesGcmAllPlacedCode from text_code, code_length] at this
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
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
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
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .call26)
    (hb : T.b2bNext? r = none) (hw : T.wordAt off = 0x94000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.bl (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  rw [fetch_branch hP hCL h (Or.inl hk) hb hw (by decide)]; rfl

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
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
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
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {off : Nat}
    {r1 r2 : RelocEntry} (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.gotPairAt off = true) (hd : gotDirect pl off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8))
      (upd r n (T.target pl r1)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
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

end AesGcmAllFw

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

namespace AesGcmAllFw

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

theorem readable_of_rw {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) : Readable m a bs := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := sat_bytes_read hs j hj
  exact ⟨h1, by rw [h2]; rfl, h3⟩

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

end AesGcmAllFw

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

namespace AesGcmAllFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmDebianAll VerifiedLibraries.Musl

/-! ## Judgments -/

/-- The goal of a run: the final state of the subroutine entered at `s0`. -/
def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ roData pl ∗ R)

/-- A return from an abstract state: `pc` the entry `x30`, `sp` and the callee-saved registers
those of entry, and the postcondition in memory. -/
theorem done_of_mkS {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 s1 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hrun : s1.status = .Running)
    (hpc : pc = s0.regs.regs 30#5) (hsp : sp = s0.sp)
    (hr : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : m ⊨ spec.post x s0 (mkS s1 pc r sp ps m v) ∗ roData pl ∗ R) :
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
    (hcont : ∀ sf : State, Ret p r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach cpu p sf Q) :
    Reach cpu p (mkS sb tgt r sp ps m v) Q := by
  unfold V2.subroutine_ok at hOk
  have h := hOk x F (mkS sb tgt r sp ps m v) rfl hrun hpre
    (by simpa [State.spAligned] using hal)
  unfold V2.reaches_outcome at h
  obtain ⟨sf, hsteps, hout⟩ := h hCL
  refine Reach.steps hsteps ?_
  obtain ⟨h1, h2⟩ := ret_of_outcome hpan hexit hoom hout (hpres sf hsteps)
  exact hcont sf h1 h2

/-- A call to a function of the library through its `internalOk` judgment, at its entry: the
callee's precondition (with `UserSpace.within`) and the read-only data objects, with caller frame
`F`. -/
theorem call_internal {α : Type} {cpu : V2.Cpu} {name : String} {spec : V2.Cpu → Placement → Spec α}
    (x : α)
    (hI : internalOk name spec) {pl : Placement} {ex : String → Option (State → State)}
    (hE : EnvOk pl ex) {off : Nat} (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hpan : ∀ x s s', (spec cpu pl).onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', (spec cpu pl).onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', (spec cpu pl).onOom x s s' = ⌜False⌝)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = pl.base + BitVec.ofNat 64 off)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P pl ex).CodeLoaded m)
    (hpres : ∀ sf, V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) sf →
      (P pl ex).CodeLoaded sf.mem)
    (hpre : m ⊨ UserSpace.within ((spec cpu pl).pre x (mkS sb tgt r sp ps m v) ∗ roData pl) ∗ F)
    (hcont : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ (spec cpu pl).post x (mkS sb tgt r sp ps m v) sf ∗
        roData pl ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hOk := hI.2 cpu pl ex hE
  rw [fnAddr_of hsym, ← htgt] at hOk
  refine call_entry (UserSpace.Spec.within (withData pl (spec cpu pl))) x hOk hpan hexit hoom F hrun
    hal hCL hpres hpre fun sf h1 h2 => ?_
  exact hcont sf h1 (Satisfies.of_eq h2 (by simp only [UserSpace.Spec.within, withData, sepConj_assoc]))

/-! ## Hooks -/

end AesGcmAllFw

end
end

section
section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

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

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

end exec

end AesGcmAllFw

end
end

section
section
/-! # The three input/output modes of the contracts (`ioPre`, `ioPost`) -/

set_option autoImplicit false

namespace AesGcmAllFw

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmDebian

end AesGcmAllFw

end
end

section
section
/-! # Abstract states with `RegFile` / `VRegFile` (the pilot's style), over the framework

`mkS s0 pc m ps rf vf` is the entry state `s0` with `pc`, memory, flags, general and vector
registers replaced; `Reach cpu pl ex Q s`: from `s` the placed program reaches a state satisfying `Q`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmDebian
open AesGcmAllFw (P)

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

end AesGcmPort

end
end

section
section
/-! # One `Reach` transformer per instruction shape

Each `r_*` lemma reduces `Reach` at an abstract state to `Reach` at its successor, with the new
register value in a clean form (vector results through `Ghash.lo`/`hi`/`pm`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

open Arm64 Arm64.Obj
open AesGcmAllFw (P lo hi pm revD trunc64_eq_lo ext8_eq)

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
  have _ := (@AesGcmAllFw.lo, @AesGcmAllFw.hi, @AesGcmAllFw.pm, @AesGcmAllFw.revD)
  have _ := @AesGcmAllFw.trunc64_eq_lo
  have _ := @AesGcmAllFw.ext8_eq
  have _ := @AesGcmAllFw.lo_append
  have _ := @AesGcmAllFw.hi_append
  have _ := @AesGcmAllFw.hi_lo_self
  ⟨()⟩

end AesGcmPort

end
end

section
section
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

open Arm64 Arm64.Obj AesGcmDebian
open AesGcmAllFw (lo hi revD lo_append hi_append)

end AesGcmPort

end
end

section
section
/-! # The shared stepping library for Debian's AArch64 AES-GCM (everything)

Import this module, or the parts: `MkS` (abstract states), `Exec` (`Reach`, loop rules),
`Program` (environment, hooks, fetch through code slices), `Int` / `Vec` (instruction lemmas),
`Reloc` (relocated instructions), `Mem` (loads and stores in owned bytes), `Call` (judgments,
calls, hooks). Namespace `AesGcmAllFw` (heap and separation-logic lemmas are in `Arm64`). -/

end
end

section
section
/-! # `generic_aes_gcm_cipher_update` (text offset 65344): code, relocations, extra instructions -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllProvUpd

open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll AesGcmAllFw

variable {cpu : V2.Cpu}

/-- The 153 words of the function. -/
def W : List (BitVec 32) :=
  [0xd503233f, 0xa9bc7bfd, 0x910003fd, 0xa90153f3, 0xaa0003f3, 0xaa0203f4, 0xa9025bf5, 0xaa0303f5,
   0xaa0103f6, 0x39415000, 0xf9415e64, 0x36000540, 0xb4001064, 0xa90363f7, 0xf107fc5f, 0x540009e9,
   0x90000002, 0xf9400042, 0x90000000, 0xf9400000, 0xeb02009f, 0xfa401084, 0x54000901, 0xf9413262,
   0x9103e277, 0x90000000, 0xf9400000, 0xeb00005f, 0x54000861, 0xb9427278, 0xaa0303e2, 0xaa1703e0,
   0x4b1803f8, 0x92400f18, 0xaa1803e3, 0x94000000, 0x35000e40, 0xf9414263, 0x8b1802a1, 0xcb180282,
   0x8b1802c0, 0xaa1703e4, 0x9104e265, 0x94000000, 0x8b000318, 0xf9409a61, 0x8b1802d6, 0xf9415e64,
   0x8b000021, 0x8b1802b5, 0xcb180294, 0xf9009a61, 0x1400002b, 0xb4000a64, 0xa90363f7, 0xf107fc5f,
   0x54000769, 0x90000002, 0xf9400042, 0x90000000, 0xf9400000, 0xeb02009f, 0xfa401084, 0x54000681,
   0xf9413262, 0x9103e277, 0x90000000, 0xf9400000, 0xeb00005f, 0x540005e1, 0xb9427278, 0xaa0303e2,
   0xaa1703e0, 0x4b1803f8, 0x92400f18, 0xaa1803e3, 0x94000000, 0x35000920, 0xf9414263, 0x8b1802a1,
   0xcb180282, 0x8b1802c0, 0xaa1703e4, 0x9104e265, 0x94000000, 0x8b000318, 0xf9409a61, 0x8b1802d6,
   0xf9415e64, 0x8b000021, 0x8b1802b5, 0xcb180294, 0xf9009a61, 0x14000017, 0x9103e277, 0xaa1703e0,
   0xaa1403e3, 0xaa1503e2, 0xaa1603e1, 0x94000000, 0x7100001f, 0xa94363f7, 0x1a9f17e0, 0xa94153f3,
   0xa9425bf5, 0xa8c47bfd, 0xd50323bf, 0xd2800001, 0xd2800002, 0xd2800003, 0xd2800004, 0xd2800005,
   0xd2800010, 0xd2800011, 0xd65f03c0, 0x9103e277, 0xaa1403e3, 0xaa1503e2, 0xaa1603e1, 0xaa1703e0,
   0x94000000, 0x7100001f, 0xa94363f7, 0x1a9f17e0, 0xa94153f3, 0xa9425bf5, 0xa8c47bfd, 0xd50323bf,
   0xd2800001, 0xd2800002, 0xd2800003, 0xd2800004, 0xd2800005, 0xd2800010, 0xd2800011, 0xd65f03c0,
   0xaa0203e3, 0x9103e260, 0xaa1503e2, 0x94000000, 0x7100001f, 0x1a9f17e0, 0x17ffffd9, 0xaa0203e3,
   0x9103e260, 0xaa1503e2, 0x94000000, 0x7100001f, 0x1a9f17e0, 0x17ffffd2, 0xa94363f7, 0x52800000,
   0x17ffffcf]

theorem sl : Slice 65344 W := by unfold Slice W; decide +kernel

/-- No relocation at the offsets `[F, F + len)`. -/
def noRel (F len : Nat) : Bool :=
  opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)

theorem nr1 : noRel 65344 64 = true := by unfold noRel; decide +kernel
theorem nr2 : noRel 65424 20 = true := by unfold noRel; decide +kernel
theorem nr3 : noRel 65452 32 = true := by unfold noRel; decide +kernel
theorem nr4 : noRel 65488 28 = true := by unfold noRel; decide +kernel
theorem nr5 : noRel 65520 52 = true := by unfold noRel; decide +kernel
theorem nr6 : noRel 65588 20 = true := by unfold noRel; decide +kernel
theorem nr7 : noRel 65616 32 = true := by unfold noRel; decide +kernel
theorem nr8 : noRel 65652 28 = true := by unfold noRel; decide +kernel
theorem nr9 : noRel 65684 56 = true := by unfold noRel; decide +kernel
theorem nr10 : noRel 65744 80 = true := by unfold noRel; decide +kernel
theorem nr11 : noRel 65828 60 = true := by unfold noRel; decide +kernel

section
variable {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
  (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
include hP hCL

/-- Fetch of an unrelocated instruction of the function, in the relocation-free segment
`[F, F + len)`. -/
theorem fi {F len : Nat} (h : noRel F len = true) (off i : Nat) (w : BitVec 32) (ins : Instr)
    (hw : W[i]? = some w)
    (hoff : off = 65344 + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 79792 ∧ F ≤ off ∧ off < F + len)
    (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins :=
  fetch_slice hP hCL sl i off hw ⟨hoff.1, hoff.2.1, hoff.2.2.1⟩
    (relocAt_none_of_range h hoff.2.2.2.1 hoff.2.2.2.2) hd

end

theorem wordAt_i (i off : Nat) (w : BitVec 32) (hw : W[i]? = some w) (hoff : off = 65344 + 4 * i) :
    T.wordAt off = w := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp hw
  rw [hoff]; show opensslDebianAesGcmAllText.wordAt (65344 + 4 * i) = w
  rw [wordAt_of_slice sl i hi, e]

/-! ## GOT accesses to functions of the block, and calls -/

/-- The relocations of a GOT access to `sym` at `off`. -/
def gotChk (off : Nat) (sym : String) : Bool :=
  match T.relocAt? off, T.relocAt? (off + 4) with
  | some r1, some _ => (r1.kind == .adrGotPage) && (r1.sym == sym) && (r1.addend == 0)
  | _, _ => false

/-- The relocation half of `gotPairAt` at `off`. -/
def gotRel (off : Nat) : Bool :=
  match T.relocAt? off, T.relocAt? (off + 4) with
  | some r1, some r2 => (r1.kind == .adrGotPage) && (r2.kind == .ld64GotLo12Nc) &&
      (r1.sym == r2.sym) && (r1.addend == 0) && (r2.addend == 0)
  | _, _ => false

/-- The word half of `gotPairAt`. -/
def gotWords (w1 w2 : BitVec 32) : Bool :=
  isAdrpWord w1 && isLdr64UnsignedWord w2 && ((w1 &&& 0x1f#32) == (w2 &&& 0x1f#32)) &&
    (((w2 >>> 5) &&& 0x1f#32) == (w1 &&& 0x1f#32)) && ((w1 &&& 0x1f#32) != 0x1f#32)

theorem gotPair_of {off i : Nat} {w1 w2 : BitVec 32} (hr : gotRel off = true)
    (hw1 : W[i]? = some w1) (hw2 : W[i + 1]? = some w2) (hoff : off = 65344 + 4 * i)
    (h : gotWords w1 w2 = true) : T.gotPairAt off = true := by
  have e1 := wordAt_i i off w1 hw1 hoff
  have e2 := wordAt_i (i + 1) (off + 4) w2 hw2 (by omega)
  unfold gotRel at hr
  unfold CodeBlock.gotPairAt
  unfold gotWords at h
  split at hr
  · rename_i r1 r2 h1 h2
    rw [h1, h2]
    simp only [Bool.and_eq_true] at hr h ⊢
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := hr
    obtain ⟨⟨⟨⟨f, g⟩, i'⟩, j⟩, k⟩ := h
    rw [e1, e2]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, i'⟩, j⟩, k⟩
  · cases hr

theorem got_fn {pl : Placement} {ex : String → Option (State → State)}
    (hE : AesGcmDebianAll.EnvOk pl ex) {off o i : Nat} {sym : String} {n : BitVec 5} {w1 w2 : BitVec 32}
    (hc : gotChk off sym = true) (hg : T.gotPairAt off = true)
    (hsym : lookup sym opensslDebianAesGcmAllText.symbols = some o)
    (hmem : sym ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (hw1 : W[i]? = some w1) (hw2 : W[i + 1]? = some w2) (hoff : off = 65344 + 4 * i)
    (hrd : w1.extractLsb' 0 5 = n)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8))
      (upd r n (pl.base + BitVec.ofNat 64 o)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  unfold gotChk at hc
  split at hc
  · rename_i r1 r2 h1 h2
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨k, es⟩, ea⟩ := hc
    have hd : AesGcmDebianAll.gotDirect pl off = true := by
      have := gotRelaxed hE r1 (reloc_mem h1) k
      rwa [reloc_off h1] at this
    refine got_direct (placeable hE) h1 h2 hg hd (wordAt_i i off w1 hw1 hoff)
      (wordAt_i (i + 1) (off + 4) w2 hw2 (by omega)) hrd hrun hCL ?_
    rw [target_symbol es ea hsym]
    exact h
  · cases hc

/-- The relocation of a `bl sym` at `off`. -/
def blChk (off : Nat) (sym : String) : Bool :=
  match T.relocAt? off with
  | some r => (r.kind == .call26) && (r.sym == sym) && (r.addend == 0) && (T.b2bNext? r).isNone
  | none => false

/-- `bl sym` at `off`, for a function `sym` of the block at offset `o`. -/
theorem bl_fn {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {off o i : Nat} {sym : String}
    (hc : blChk off sym = true) (hsym : lookup sym opensslDebianAesGcmAllText.symbols = some o)
    (hw : W[i]? = some 0x94000000#32) (hoff : off = 65344 + 4 * i)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 o)
      (upd r 30#5 (pl.base + BitVec.ofNat 64 (off + 4))) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  unfold blChk at hc
  split at hc
  · rename_i r1 h1
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
    obtain ⟨⟨⟨k, es⟩, ea⟩, hb⟩ := hc
    have f := fetch_bl hP hCL h1 k hb (wordAt_i i off _ hw hoff)
    refine Reach.mk hrun f ?_
    rw [ex_bl, target_symbol es ea hsym, pc4,
      show pl.base + BitVec.ofNat 64 off + (pl.base + BitVec.ofNat 64 o -
        (pl.base + BitVec.ofNat 64 off)) = pl.base + BitVec.ofNat 64 o by
        rw [BitVec.add_comm, BitVec.sub_add_cancel]]
    exact h
  · cases hc

/-! ## The remaining instruction shapes -/

section exec
variable (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
  (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)

theorem ex_ldrb_imm (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldrw_imm (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_tbz (t : BitVec 5) (ht : t ≠ 31#5) (bit : Nat) (off : BitVec 64) :
    execInstWithSvc svc (.tbz .W32 false (.gpr t) bit off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).getLsbD bit = false then pc + off else pc + 4#64) r sp ps m v := by
  cases h : (r t).getLsbD bit <;> simp [execInstWithSvc, ht, h]

/-- `ccmp xn, xm, #0100, ne` after `cmp xn, xk`: when `x_n` is `x_k` or `x_m`, `Z` is set. -/
theorem ex_ccmp (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.condCompareReg .W64 true (.gpr n) (.gpr k) 0x4#4 .NE)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (if ConditionHolds .NE ps then (AddWithCarry64 (r n) (~~~(r k)) true).2
          else PState.ofBits4 0x4#4) m v := by
  cases h : ConditionHolds .NE ps <;>
    simp [execInstWithSvc, h, evalAddSub, State.readReg, hn, hk, State.setPState, mkS,
      State.advancePC, State.readReg64, RegFile.read]

theorem ex_neg32 (d k : BitVec 5) (hd : d ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W32 .SUB (.gpr d) .xzr (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((0#32 - (r k).truncate 32).zeroExtend 64)) sp ps m v := by
  have e : ∀ y : BitVec 32, (AddWithCarry32 0#32 (~~~y) true).1 = 0#32 - y := by
    intro y
    simp only [AddWithCarry32, if_true]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := y.isLt
    omega
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, shiftVal,
    shift32, e, hd, hk]

theorem ex_cbnz32 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) (h0 : (r t).truncate 32 = 0#32) :
    execInstWithSvc svc (.cbz .W32 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.readReg32, ht, h0]

theorem ex_cmpw0 (n : BitVec 5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.addSubImm .W32 .SUBS .xzr (.gpr n) 0x000#12 false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry32 ((r n).truncate 32) (~~~(0#32)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, hn]

/-- `cset wd, eq` (`csinc wd, wzr, wzr, ne`) when `Z` is set. -/
theorem ex_cset_eq (d : BitVec 5) (hd : d ≠ 31#5) (h : ps.z = true) :
    execInstWithSvc svc (.condSelect .W32 .CSINC (.gpr d) .xzr .xzr .NE) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 1#64) sp ps m v := by
  have c : ConditionHolds .NE ps = false := by simp [ConditionHolds, h]
  simp [execInstWithSvc, c, State.readReg, State.readReg32, State.writeReg, hd]

end exec

theorem cmpw0_z : (AddWithCarry32 0#32 (~~~(0#32)) true).2.z = true := by decide

end AesGcmAllProvUpd

end
end

section
section
/-! # Stack cells, little-endian fields, and splitting buffers -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllProvUpd

open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll AesGcmAllFw

/-! ## Stack cells -/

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

/-! ## Little-endian fields -/

theorem read64_uAt {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) :
    (m.read64 (a + BitVec.ofNat 64 off)).toNat = uAt 8 bs off := by
  have e : ∀ j < 8, (bs.getD (off + j) 0).toNat =
      (m.read64 (a + BitVec.ofNat 64 off)).toNat / 2 ^ (8 * j) % 256 := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      ← read64_of h off hn j hj, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hlt := (m.read64 (a + BitVec.ofNat 64 off)).isLt
  simp only [uAt, List.range, List.range.loop, List.foldr_cons, List.foldr_nil]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega),
    e 5 (by omega), e 6 (by omega), e 7 (by omega)]
  simp only [Nat.reduceMul, Nat.reducePow]
  omega

theorem read32_uAt {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 4 ≤ bs.length) :
    (m.read32 (a + BitVec.ofNat 64 off)).toNat = uAt 4 bs off := by
  have e : ∀ j < 4, (bs.getD (off + j) 0).toNat =
      (m.read32 (a + BitVec.ofNat 64 off)).toNat / 2 ^ (8 * j) % 256 := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      ← read32_of h off hn j hj, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hlt := (m.read32 (a + BitVec.ofNat 64 off)).isLt
  simp only [uAt, List.range, List.range.loop, List.foldr_cons, List.foldr_nil]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]
  simp only [Nat.reduceMul, Nat.reducePow]
  omega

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

theorem uAt8_inj (l : List (BitVec 8)) (hl : l.length = 8) (v : BitVec 64)
    (h : uAt 8 l 0 = v.toNat) : l = unpack64 v := by
  obtain ⟨w, hw⟩ := eight_bytes l hl
  rw [← hw, uAt8_unpack] at h
  rw [← hw, BitVec.eq_of_toNat_eq h]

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

/-! ## Splitting the input and output buffers -/

theorem pure_pair (P Q : Prop) (hPQ : P ↔ Q) (X Y : SepProp) :
    (⌜P⌝ ∗ (X ∗ Y)) = (⌜P⌝ ∗ X) ∗ (⌜Q⌝ ∗ Y) := by
  by_cases h : P
  · rw [pure_sepConj_eq P h, pure_sepConj_eq P h, pure_sepConj_eq Q (hPQ.mp h)]
  · ext k
    rw [pure_sepConj_holds, sepConj_assoc, pure_sepConj_holds]
    simp [h]

theorem ioPre_append (io : Option Bool) (i o : BitVec 64) (a b oa ob : List (BitVec 8))
    (h : oa.length = a.length) (k : Nat) (hk : k = a.length) :
    ioPre io i o (a ++ b) (oa ++ ob) =
      ioPre io i o a oa ∗ ioPre io (i + BitVec.ofNat 64 k) (o + BitVec.ofNat 64 k) b ob := by
  subst hk
  cases io with
  | none =>
    simp only [ioPre]
    rw [pointsToBytes_append]
    refine pure_pair _ _ ⟨fun e => by rw [e], fun e => ?_⟩ _ _
    exact (BitVec.add_left_inj _).mp e
  | some ro =>
    cases ro <;> simp only [ioPre, bytesIn, if_true, if_false, Bool.false_eq_true] <;>
      simp only [pointsToBytes_append, pointsToBytesRO_append, h] <;> ac_rfl

theorem ioPost_append (io : Option Bool) (i o : BitVec 64) (a b ya yb : List (BitVec 8))
    (h : ya.length = a.length) (k : Nat) (hk : k = a.length) :
    ioPost io i o (a ++ b) (ya ++ yb) =
      ioPost io i o a ya ∗ ioPost io (i + BitVec.ofNat 64 k) (o + BitVec.ofNat 64 k) b yb := by
  subst hk
  cases io with
  | none => simp only [ioPost]; rw [pointsToBytes_append, h]
  | some ro =>
    cases ro <;> simp only [ioPost, bytesIn, if_true, if_false, Bool.false_eq_true] <;>
      simp only [pointsToBytes_append, pointsToBytesRO_append, h] <;> ac_rfl

theorem ioPost_nil (io : Option Bool) (i o : BitVec 64) : ioPost io i o [] [] = emp := by
  cases io with
  | none => rfl
  | some ro =>
    cases ro <;> simp only [ioPost, bytesIn, if_true, if_false, Bool.false_eq_true,
      pointsToBytes_nil, pointsToBytesRO_nil, emp_sepConj]

end AesGcmAllProvUpd

end
end

section
section
/-! # The bound `UserSpace.within` through separating conjunctions and the stack region

A callee's precondition is stated under `UserSpace.within`, which bounds the heap of the
precondition below `2^48`. A caller that owns the buffers inside its own `within` assertion keeps the
bound by splitting it with the conjunction (`within_split`, `within_merge`), and recovers it for a
region it has written to from the region's range (`memRegion_within`). -/

set_option autoImplicit false

namespace AesGcmAllArm

open Arm64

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


theorem memRegion_range (a : BitVec 64) (n : Nat) :
    UserSpace.within (memRegion a n) ⊢ ⌜0 < n → UserSpace.Range a n⌝ ∗ memRegion a n := by
  intro h ⟨hh, hok⟩
  obtain ⟨m, hm⟩ := SepProp.holds_sepExists_iff.mp hh
  have hr : h = regionHeap a n m := hm
  refine SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, h, Heap.disjoint_empty_left h,
    (Heap.union_empty_left h).symm, ⟨rfl, fun hn => ?_⟩, SepProp.holds_sepExists_iff.mpr ⟨m, hm⟩⟩
  refine UserSpace.range_of_owns hok hn fun i hi => ?_
  rw [hr]
  simp only [regionHeap]
  have : InRegion a n (a + BitVec.ofNat 64 i) := by
    unfold InRegion
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) hi
  simp [this]

theorem memRegion_within (a : BitVec 64) (n : Nat) :
    ⌜UserSpace.Range a n⌝ ∗ memRegion a n ⊢ UserSpace.within (memRegion a n) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, ⟨he, hr⟩, hm⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨m, hm⟩ := SepProp.holds_sepExists_iff.mp hm
  have e1 : h₁ = Heap.empty := he
  subst e1
  rw [Heap.union_empty_left]
  refine ⟨SepProp.holds_sepExists_iff.mpr ⟨m, hm⟩, ?_⟩
  have hr' : h₂ = regionHeap a n m := hm
  intro x hx
  rcases hx with hx | hx
  · rw [hr'] at hx
    simp only [regionHeap] at hx
    by_cases hin : InRegion a n x
    · unfold UserSpace.Addr
      unfold InRegion at hin
      unfold UserSpace.Range at hr
      have hxa : x = a + (x - a) := by bv_omega
      have := congrArg BitVec.toNat hxa
      rw [BitVec.toNat_add] at this
      have hlt := (x - a).isLt
      have ha := a.isLt
      omega
    · simp [hin] at hx
  · rw [hr'] at hx; simp [regionHeap] at hx

end AesGcmAllArm

end
end

section
section
/-! # Bounded assertions: the `UserSpace.within` side of a call

A callee's precondition is stated under `UserSpace.within`. `Bnd P` says every heap satisfying `P` has
all its bytes below `2^48`; it is closed under `∗` and holds for owned bytes in a `UserSpace.Range`.
`within_pre` turns `P ∗ F` and `Bnd P` into `within P ∗ F`. At a function entry, `Rng_of_within`
recovers the `Range` of an owned block from `within`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

open AesGcmAllArm in
/-- Every heap satisfying `P` is below `2^48`. -/
def Bnd (P : SepProp) : Prop := ∀ h : Heap, P.holds h → UserSpace.HeapOk h

theorem Bnd_sep {P Q : SepProp} (hp : Bnd P) (hq : Bnd Q) : Bnd (P ∗ Q) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp', hq'⟩ := SepProp.holds_sepConj_iff.mp hh
  exact AesGcmAllArm.heapOk_union.mpr ⟨hp _ hp', hq _ hq'⟩

theorem Bnd_pure (p : Prop) : Bnd ⌜p⌝ := by
  intro h hh
  rw [hh.1]; exact AesGcmAllArm.heapOk_empty

theorem Bnd_exists {α : Type} {P : α → SepProp} (hp : ∀ x, Bnd (P x)) : Bnd (∃∗ x, P x) := by
  intro h hh
  obtain ⟨x, hx⟩ := SepProp.holds_sepExists_iff.mp hh
  exact hp x h hx

theorem Bnd_emp : Bnd emp := by
  intro h hh
  rw [hh]; exact AesGcmAllArm.heapOk_empty

theorem Range_add_ofNat {a : BitVec 64} {n o k : Nat} (h : UserSpace.Range a n) (hk : o + k ≤ n) :
    UserSpace.Range (a + BitVec.ofNat 64 o) k := by
  unfold UserSpace.Range at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 := a.isLt
  have : o % 2 ^ 64 = o := Nat.mod_eq_of_lt (by omega)
  rw [this, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Range_mono {a : BitVec 64} {n k : Nat} (h : UserSpace.Range a n) (hk : k ≤ n) :
    UserSpace.Range a k := by
  unfold UserSpace.Range at *; omega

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

theorem Bnd_memRegion (a : BitVec 64) (n : Nat) (h : UserSpace.Range a n) : Bnd (memRegion a n) := by
  intro x hx
  have := AesGcmAllArm.memRegion_within a n x
    (SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, x, Heap.disjoint_empty_left x,
      (Heap.union_empty_left x).symm, ⟨rfl, h⟩, hx⟩)
  exact this.2


theorem Bnd_memRegion' (a : BitVec 64) (n : Nat) (h : 0 < n → UserSpace.Range a n) :
    Bnd (memRegion a n) := by
  by_cases hn : n = 0
  · subst hn
    intro x hx
    obtain ⟨m, hm⟩ := SepProp.holds_sepExists_iff.mp hx
    have hr : x = regionHeap a 0 m := hm
    intro y hy
    rcases hy with hy | hy <;> rw [hr] at hy <;> simp [regionHeap, InRegion] at hy
  · exact Bnd_memRegion a n (h (by omega))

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
  sat_sep_mono h (AesGcmAllArm.within_elim X)

theorem within_split' {P Q R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (P ∗ Q) ∗ R) :
    m ⊨ UserSpace.within P ∗ UserSpace.within Q ∗ R := by
  have := sat_sep_mono h (AesGcmAllArm.within_split P Q)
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
  exact UserSpace.range_of_owns hok hn (bytes_phys bs a h₁ hp)

theorem rng_bytesIn {ro : Bool} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (bytesIn ro a bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  unfold bytesIn at h
  cases ro
  · exact rng_bytes h hn
  · obtain ⟨h0, hh, hm⟩ := h
    obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
    exact UserSpace.range_of_owns hok hn (bytesRO_phys bs a h₁ hp)

theorem rng_memRegion {a : BitVec 64} {n : Nat} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (memRegion a n) ∗ F) (hn : 0 < n) : UserSpace.Range a n := by
  have := sat_sep_mono h (AesGcmAllArm.memRegion_range a n)
  rw [sepConj_assoc, sat_pure_sep] at this
  exact this.1 hn

theorem rng_stack {s : State} {n : Nat} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (stackFrame s n) ∗ F) (hn : 0 < n) :
    UserSpace.Range (s.sp - BitVec.ofNat 64 n) n := rng_memRegion h hn

theorem within_pure {p : Prop} {R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within ⌜p⌝ ∗ R) :
    p ∧ m ⊨ R := by
  have := unwithin h
  rw [sat_pure_sep] at this
  exact this

theorem within_exists {α : Type} {P : α → SepProp} {R : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (∃∗ x, P x) ∗ R) : ∃ x, m ⊨ UserSpace.within (P x) ∗ R := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨x, hx⟩ := SepProp.holds_sepExists_iff.mp hp
  exact ⟨x, _, SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hx, hok⟩, hf⟩, hm⟩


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
  exact UserSpace.range_of_owns hok hn (bytesRO_phys bs a h₁ hp)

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


/-- `publicOk_ofW` for an internal function. -/
theorem internalOk_ofW {α : Type} {name : String} {spec : V2.Cpu → Placement → Spec α} (off : Nat)
    (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (h : ∀ (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ UserSpace.within ((spec cpu pl).pre x s0 ∗ roData pl) ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach cpu (P pl ex) s0 (Done pl (spec cpu pl) x R s0)) :
    internalOk name spec := by
  refine ⟨hmem, fun cpu pl ex hE => ?_⟩
  unfold V2.subroutine_ok
  intro x R s0 hpc hrun hpre hal
  unfold V2.reaches_outcome
  intro hCL
  obtain ⟨sf, hst, hr, hcc, hpost⟩ := h cpu pl ex hE x R s0 (by rw [hpc, fnAddr_of hsym]) hrun hpre
    (by simpa [State.spAligned] using hal) hCL
  exact ⟨sf, hst, Or.inl ⟨hr, hcc, Satisfies.of_eq hpost
    (by simp only [UserSpace.Spec.within, withData, sepConj_assoc])⟩⟩


theorem Bnd_pure_sep {p : Prop} {Q : SepProp} (h : p → Bnd Q) : Bnd (⌜p⌝ ∗ Q) := by
  intro x hx
  obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hx
  have e1 : h₁ = Heap.empty := hp.1
  rw [e1, Heap.union_empty_left]
  exact h hp.2 _ hq

end AesGcmAll128.B

end
end

section
section
/-! # AES key expansion: FIPS 197 `KEYEXPANSION` word by word, and OpenSSL's register steps -/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace AesGcmDebianAll.CaesKey

open AesGcmDebian.Fips197

abbrev Word := List (BitVec 8)

/-- The temporary word of Algorithm 2 for index `i`. -/
def temp (nk i : Nat) (prev : Word) : Word :=
  if i % nk = 0 then xorBytes (subWord (rotWord prev)) (rcon (i / nk))
  else if 6 < nk ∧ i % nk = 4 then subWord prev
  else prev

def kstep (nk : Nat) (w : List Word) (k : Nat) : List Word :=
  w ++ [xorBytes (w.getD (nk + k - nk) []) (temp nk (nk + k) (w.getLastD []))]

def kw0 (key : List (BitVec 8)) : List Word :=
  (List.range (key.length / 4)).map fun i => (key.drop (4 * i)).take 4

def kfold (key : List (BitVec 8)) (n : Nat) : List Word :=
  (List.range n).foldl (kstep (key.length / 4)) (kw0 key)

theorem keyExpansion_eq (key : List (BitVec 8)) :
    keyExpansion key = kfold key (4 * (key.length / 4 + 6) + 4 - key.length / 4) := rfl

theorem kfold_succ (key : List (BitVec 8)) (n : Nat) :
    kfold key (n + 1) = kstep (key.length / 4) (kfold key n) n := by
  simp [kfold, List.range_succ, List.foldl_append]

theorem kw0_length (key : List (BitVec 8)) : (kw0 key).length = key.length / 4 := by simp [kw0]

theorem kfold_length (key : List (BitVec 8)) (n : Nat) :
    (kfold key n).length = key.length / 4 + n := by
  induction n with
  | zero => simp [kfold, kw0_length]
  | succ n ih => rw [kfold_succ]; simp [kstep, ih]; omega

/-- Word `i` of the expanded key (independent of how far the fold has run). -/
def W (key : List (BitVec 8)) (i : Nat) : Word := (kfold key i).getD i []

theorem kfold_getD (key : List (BitVec 8)) (i n : Nat) (hk : 0 < key.length / 4)
    (h : i < key.length / 4 + n) :
    (kfold key n).getD i [] = W key i := by
  have stab : ∀ n m, i < key.length / 4 + n → n ≤ m →
      (kfold key m).getD i [] = (kfold key n).getD i [] := by
    intro n m hn hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [kfold_succ, kstep, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [kfold_length]; omega), ← List.getD_eq_getElem?_getD, ih]
  unfold W
  by_cases hi : n ≤ i
  · exact (stab n i h hi).symm
  · exact stab i n (by omega) (by omega)

theorem W_init (key : List (BitVec 8)) (i : Nat) (h : i < key.length / 4) :
    W key i = (key.drop (4 * i)).take 4 := by
  rw [← kfold_getD key i 0 (by omega) (by omega)]
  simp [kfold, kw0, h]

theorem W_rec (key : List (BitVec 8)) (i : Nat) (hk : 0 < key.length / 4) (h : key.length / 4 ≤ i) :
    W key i = xorBytes (W key (i - key.length / 4)) (temp (key.length / 4) i (W key (i - 1))) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = key.length / 4 + n := ⟨i - key.length / 4, by omega⟩
  rw [← kfold_getD key (key.length / 4 + n) (n + 1) hk (by omega), kfold_succ, kstep,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [kfold_length]),
    kfold_length]
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have h1 : key.length / 4 + n - key.length / 4 = n := by omega
  rw [h1, kfold_getD key n n hk (by omega)]
  congr 2
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, kfold_length,
    ← List.getD_eq_getElem?_getD, kfold_getD key _ n hk (by omega)]

theorem keyExpansion_eq_map (key : List (BitVec 8)) (hk : 0 < key.length / 4) :
    keyExpansion key = (List.range (4 * (key.length / 4 + 7 - 1) + 4)).map (W key) ∨
      4 * (key.length / 4 + 6) + 4 < key.length / 4 := by
  by_cases h : key.length / 4 ≤ 4 * (key.length / 4 + 6) + 4
  · left
    apply List.ext_getElem
    · rw [keyExpansion_eq, kfold_length]; simp; omega
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_range, ← kfold_getD key i
        (4 * (key.length / 4 + 6) + 4 - key.length / 4) hk
        (by rw [keyExpansion_eq, kfold_length] at h1; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [← keyExpansion_eq]; exact h1)]
      rfl
  · right; omega

theorem W_length (key : List (BitVec 8)) (hk : KeyLenOk key.length) (i : Nat)
    (hi : i < 4 * (key.length / 4 + 6) + 4) : (W key i).length = 4 := by
  have hk0 : 4 ≤ key.length / 4 ∧ key.length % 4 = 0 := by
    rcases hk with h | h | h <;> omega
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h : i < key.length / 4
    · rw [W_init key i h]; simp; omega
    · rw [W_rec key i (by omega) (by omega)]
      have a := ih (i - key.length / 4) (by omega) (by omega)
      have b := ih (i - 1) (by omega) (by omega)
      have t : (temp (key.length / 4) i (W key (i - 1))).length = 4 := by
        unfold temp
        split
        · simp [xorBytes, subWord, rotWord, rcon, b]
        · split
          · simp [subWord, b]
          · exact b
      simp [xorBytes, a, t]

theorem flatten_map_range_length (f : Nat → Word) (n : Nat) (h : ∀ i < n, (f i).length = 4) :
    ((List.range n).map f).flatten.length = 4 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append,
      ih (fun i hi => h i (by omega))]
    simp [h n (by omega)]; omega

theorem expandedKey_eq (key : List (BitVec 8)) (hk : KeyLenOk key.length) :
    expandedKey key = ((List.range (4 * (key.length / 4 + 6) + 4)).map (W key)).flatten := by
  have hk0 : 4 ≤ key.length / 4 := by rcases hk with h | h | h <;> omega
  unfold expandedKey
  rcases keyExpansion_eq_map key (by omega) with h | h
  · rw [h, show 4 * (key.length / 4 + 7 - 1) + 4 = 4 * (key.length / 4 + 6) + 4 by omega]
  · omega

theorem expandedKey_length (key : List (BitVec 8)) (hk : KeyLenOk key.length) :
    (expandedKey key).length = 16 * (key.length / 4 + 7) := by
  rw [expandedKey_eq key hk, flatten_map_range_length _ _ (fun i hi => W_length key hk i hi)]
  omega

end AesGcmDebianAll.CaesKey

end
end

section
section
/-! # Facts for mission D's `cipher_update`: key schedules of both formats, bounds, the CTR function -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllProvUpd

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmAll128.B
open AesGcmDebian (uAt ioPre ioPost bytesIn)
open AesGcmDebian.Fips197 (KeyLenOk rounds expandedKey)

/-! ## Key schedules -/

theorem keyOk_len {impl : AesImpl} {key ks : List (BitVec 8)} (h : KeyOk impl key ks) :
    KeyLenOk key.length := by
  cases impl
  · exact h.1
  · exact h.1

theorem keyOk_ks_len {impl : AesImpl} {key ks : List (BitVec 8)} (h : KeyOk impl key ks) :
    ks.length = 244 := by
  cases impl
  · exact h.2.1
  · exact h.2.1

theorem keyOk_exp {impl : AesImpl} {key ks : List (BitVec 8)} (h : KeyOk impl key ks) :
    (expandedKey key).length = 16 * (rounds key.length + 1) := by
  have := AesGcmDebianAll.CaesKey.expandedKey_length key (keyOk_len h)
  rw [this]; unfold rounds; omega

/-! ## Bounds -/

theorem Bnd_ioPre (io : Option Bool) (inp out : BitVec 64) (x o : List (BitVec 8))
    (hx : 0 < x.length → UserSpace.Range inp x.length)
    (ho : 0 < o.length → UserSpace.Range out o.length) : Bnd (ioPre io inp out x o) := by
  cases io with
  | none => exact Bnd_pure_sep fun _ => Bnd_bytes' _ _ hx
  | some ro => exact Bnd_sep (Bnd_bytesIn' _ _ _ hx) (Bnd_bytes' _ _ ho)

theorem rng_ioPre {io : Option Bool} {inp out : BitVec 64} {x o : List (BitVec 8)} {F : SepProp}
    {m : Memory} (ho : o.length = x.length)
    (h : m ⊨ UserSpace.within (ioPre io inp out x o) ∗ F) :
    (0 < x.length → UserSpace.Range inp x.length) ∧ (0 < o.length → UserSpace.Range out o.length) := by
  cases io with
  | none =>
    simp only [ioPre] at h
    have h2 := within_split' h
    obtain ⟨he, h3⟩ := within_pure h2
    have hr := fun hn => rng_bytes (F := F) h3 hn
    refine ⟨hr, fun hn => ?_⟩
    rw [← he, ho]
    exact hr (by omega)
  | some ro =>
    simp only [ioPre] at h
    have h2 := within_split' h
    refine ⟨fun hn => rng_bytesIn (F := UserSpace.within (out ↦ₛ o) ∗ F)
      (Satisfies.of_eq h2 rfl) hn, fun hn => ?_⟩
    exact rng_bytes (F := UserSpace.within (bytesIn ro inp x) ∗ F)
      (Satisfies.of_eq h2 (by ac_rfl)) hn

/-! ## The CTR function of the bulk path -/

theorem base_add_toNat {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) {a : Nat}
    (ha : a < 79792) : (pl.base + BitVec.ofNat 64 a).toNat = pl.base.toNat + a := by
  have hnw := base_nowrap hP
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a) (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem add_ofNat_inj {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) {a b : Nat}
    (ha : a < 79792) (hb : b < 79792) (h : pl.base + BitVec.ofNat 64 a = pl.base + BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rw [base_add_toNat hP ha, base_add_toNat hP hb] at this
  omega

theorem add_ofNat_ne_zero {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) {a : Nat}
    (ha0 : 0 < a) (ha : a < 79792) : pl.base + BitVec.ofNat 64 a ≠ 0#64 := by
  intro e
  have := congrArg BitVec.toNat e
  rw [base_add_toNat hP ha] at this
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem sym_bsaes : lookup "ossl_bsaes_ctr32_encrypt_blocks" opensslDebianAesGcmAllText.symbols =
    some 76192 := by decide +kernel

/-- A CTR function that is one of the two `aes_v8` functions belongs to a context keyed for the ARMv8
AES code. -/
theorem ctr_impl_v8 {cpu : V2.Cpu} {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl)
    {impl : AesImpl} {q : BitVec 64}
    (hc : CtrFnOk cpu pl impl q ∨ (impl = .c ∧ q = 0#64))
    (hq : q = pl.base + BitVec.ofNat 64 7872 ∨ q = pl.base + BitVec.ofNat 64 5248) : impl = .v8 := by
  cases impl with
  | v8 => rfl
  | c =>
    exfalso
    rcases hc with hc | ⟨_, hc⟩
    · unfold CtrFnOk at hc
      rw [fnAddr_of sym_bsaes] at hc
      rcases hq with hq | hq <;> rw [hq] at hc <;>
        have := add_ofNat_inj hP (by omega) (by omega) hc <;> omega
    · rcases hq with hq | hq <;> rw [hq] at hc
      · exact add_ofNat_ne_zero hP (by omega) (by omega) hc
      · exact add_ofNat_ne_zero hP (by omega) (by omega) hc

end AesGcmAllProvUpd

end
end

section
section
set_option autoImplicit false
namespace AesGcmAllGcm128Frozen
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


/-- Keeping the cells of every read-execute byte. -/
def KeepRx (m m' : Memory) : Prop := ∀ a, m.perm a = some Perm.rx → m'.cells a = m.cells a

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

abbrev Wr (m : Memory) (b : BitVec 64) : Prop :=
  ((fun p : Option Perm => p.w && !p.x) (m.perm b)) = true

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

end AesGcmAllGcm128Frozen

end
end

section
section
/-! # The walk through `generic_aes_gcm_cipher_update` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmAllProvUpd

theorem steps_cl' {cpu : Arm64.V2.Cpu} {p : Arm64.Program} {s sf : Arm64.State}
    (h : Arm64.V2.Steps Arm64.V2.isa cpu p s sf) (hL : p.CodeLoaded s.mem) : p.CodeLoaded sf.mem :=
  AesGcmAllGcm128Frozen.steps_cl h p hL

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep provUpdateSpec provRepOf provEng ProvRep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmAll128.B AesGcmDebian.Sp80038D

/-- The data of one run: placement, hooks, representation, entry state, frame, the ghost state of
the contract, and the engine's other fields (`ctr = q`, the `AES_KEY` `ks`, the padding). -/
structure Run where
  pl : Placement
  ex : String → Option (State → State)
  cpu : V2.Cpu
  Rep : GcmRep
  cfg : GcmCfg
  s0 : State
  R : SepProp
  pm : List (BitVec 8)
  key : List (BitVec 8)
  iv : List (BitVec 8)
  A : List (BitVec 8)
  ct : Option (List (BitVec 8))
  io : Option Bool
  x : List (BitVec 8)
  o : List (BitVec 8)
  cap : BitVec 32
  q : BitVec 64
  ks : List (BitVec 8)
  rest : List (BitVec 8)

namespace Run
variable (g : Run)
abbrev c : BitVec 64 := g.s0.regs.regs 0#5
abbrev inp : BitVec 64 := g.s0.regs.regs 1#5
abbrev out : BitVec 64 := g.s0.regs.regs 3#5
/-- The stack pointer inside the function. -/
abbrev T : BitVec 64 := g.s0.sp - 64#64
abbrev C : List (BitVec 8) := g.ct.getD []
/-- The output bytes of the first `|xd|` input bytes. -/
abbrev Y (xd : List (BitVec 8)) : List (BitVec 8) := ctrBytes g.key g.iv g.C.length xd
abbrev D : SepProp := roData g.pl
def Keep : SepProp :=
  (g.c ↦ₛ g.pm) ∗ ((g.c + 696#64) ↦₆₄ g.q) ∗ ((g.c + 948#64) ↦ₛ g.rest) ∗ g.R
/-- The eight saved stack cells; `a`, `b` are the contents of the `x23`, `x24` slots. -/
def Sav (a b : BitVec 64) : SepProp :=
  (g.T ↦₆₄ g.s0.regs.regs 29#5) ∗ ((g.T + 8#64) ↦₆₄ g.s0.regs.regs 30#5) ∗
  ((g.T + 16#64) ↦₆₄ g.s0.regs.regs 19#5) ∗ ((g.T + 24#64) ↦₆₄ g.s0.regs.regs 20#5) ∗
  ((g.T + 32#64) ↦₆₄ g.s0.regs.regs 21#5) ∗ ((g.T + 40#64) ↦₆₄ g.s0.regs.regs 22#5) ∗
  ((g.T + 48#64) ↦₆₄ a) ∗ ((g.T + 56#64) ↦₆₄ b)
/-- The memory during the run: the `gcm` bytes `cb`, the key, the buffers `IO`, and the rest. -/
def Mem (m : Memory) (cb : List (BitVec 8)) (IO : SepProp) (a b : BitVec 64) : Prop :=
  m ⊨ ((g.c + 248#64) ↦ₛ cb) ∗ ((g.c + 704#64) ↦ₛ g.ks) ∗ IO ∗ capRes g.pl g.cap ∗
    memRegion (g.s0.sp - 1952#64) 1888 ∗ g.D ∗ g.Sav a b ∗ g.Keep
/-- The final state of the run. -/
def Fin (sf : State) : Prop :=
  Done g.pl (provUpdateSpec 1952 (provRepOf g.Rep) g.cpu g.pl)
    (g.pm, g.key, g.iv, g.A, g.ct, g.io, g.x, g.o, g.cap) g.R g.s0 sf
/-- `x25`–`x28` are those of entry. -/
def Hi (r : BitVec 5 → BitVec 64) : Prop :=
  ∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat < 29 → r k = g.s0.regs.regs k
/-- The low halves of `v8`–`v15` are those of entry. -/
def VK (v : BitVec 5 → BitVec 128) : Prop :=
  ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
    (v k).truncate 64 = (g.s0.vregs.regs k).truncate 64
end Run

/-- The ciphertext among input `x` and output `y`. -/
def cOf (enc : Bool) (y x : List (BitVec 8)) : List (BitVec 8) := if enc then y else x

structure Hyp (g : Run) : Prop where
  env : EnvOk g.pl g.ex
  gcm : GcmOk g.Rep
  pm : g.pm.length = 88
  len : (g.s0.regs.regs 2#5).toNat = g.x.length
  olen : g.o.length = g.x.length
  lim : g.C.length + g.x.length ≤ 2 ^ 36 - 32
  base : BaseCpu g.cpu
  cfgc : CfgCpu g.cpu g.cfg
  cap : CapSound g.cpu g.cap
  ks : KeyOk g.cfg.impl g.key g.ks
  q : CtrFnOk g.cpu g.pl g.cfg.impl g.q ∨ (g.cfg.impl = .c ∧ g.q = 0#64)
  rc : UserSpace.Range (g.c + 248#64) 448
  rk : UserSpace.Range (g.c + 704#64) 244
  rx : 0 < g.x.length → UserSpace.Range g.inp g.x.length
  ro : 0 < g.o.length → UserSpace.Range g.out g.o.length
  rs : UserSpace.Range (g.s0.sp - 1952#64) 1952
  rcap : UserSpace.Range (g.pl.ρ "OPENSSL_armcap_P") 4
  rd : Bnd (roData g.pl)
  rest : g.rest.length = 12
  al : g.s0.sp &&& 0b1111#64 = 0#64
  run : g.s0.status = .Running
  nw : NoSignedWrap (g.s0.regs.regs 1#5) g.x.length

namespace Run
variable {g : Run}

theorem Hi.upd {r : BitVec 5 → BitVec 64} (h : g.Hi r) (j : BitVec 5) (y : BitVec 64)
    (hj : j.toNat < 25 ∨ 29 ≤ j.toNat) : g.Hi (AesGcmAllFw.upd r j y) := by
  intro k h1 h2
  rw [upd_ne]
  · exact h k h1 h2
  · intro e; subst e; omega

theorem Hi.ret {r : BitVec 5 → BitVec 64} (h : g.Hi r) {sf : State} (hk : KeptRegs sf r) :
    g.Hi sf.regs.regs := fun k h1 h2 => (hk k (by omega) (by omega)).trans (h k h1 h2)

theorem VK.ret {v : BitVec 5 → BitVec 128} (h : g.VK v) {sf : State}
    (hk : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (sf.vregs.regs k).truncate 64 = (v k).truncate 64) : g.VK sf.vregs.regs :=
  fun k h1 h2 => (hk k h1 h2).trans (h k h1 h2)

end Run

theorem mkS_self (s : State) :
    s = mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs := rfl

/-! ## The epilogue -/

theorem sav_read {g : Run} {m : Memory} {a b : BitVec 64} {G : SepProp} (h : m ⊨ g.Sav a b ∗ G) :
    (m.canRead (g.T + 48#64) 8 = true ∧ m.canRead (g.T + 56#64) 8 = true ∧
      m.read64 (g.T + 48#64) = a ∧ m.read64 (g.T + 56#64) = b) ∧
    (m.canRead (g.T + 16#64) 8 = true ∧ m.canRead (g.T + 24#64) 8 = true ∧
      m.read64 (g.T + 16#64) = g.s0.regs.regs 19#5 ∧
      m.read64 (g.T + 24#64) = g.s0.regs.regs 20#5) ∧
    (m.canRead (g.T + 32#64) 8 = true ∧ m.canRead (g.T + 40#64) 8 = true ∧
      m.read64 (g.T + 32#64) = g.s0.regs.regs 21#5 ∧
      m.read64 (g.T + 40#64) = g.s0.regs.regs 22#5) ∧
    (m.canRead g.T 8 = true ∧ m.canRead (g.T + 8#64) 8 = true ∧
      m.read64 g.T = g.s0.regs.regs 29#5 ∧ m.read64 (g.T + 8#64) = g.s0.regs.regs 30#5) := by
  unfold Run.Sav at h
  simp only [sepConj_assoc] at h
  refine ⟨sat_ldp (a := g.T + 48#64) (b := g.T + 56#64) (F := (g.T ↦₆₄ g.s0.regs.regs 29#5) ∗ ((g.T + 8#64) ↦₆₄ g.s0.regs.regs 30#5) ∗
      ((g.T + 16#64) ↦₆₄ g.s0.regs.regs 19#5) ∗ ((g.T + 24#64) ↦₆₄ g.s0.regs.regs 20#5) ∗
      ((g.T + 32#64) ↦₆₄ g.s0.regs.regs 21#5) ∗ ((g.T + 40#64) ↦₆₄ g.s0.regs.regs 22#5) ∗ G)
      (Satisfies.of_eq h (by ac_rfl)),
    sat_ldp (a := g.T + 16#64) (b := g.T + 24#64) (F := (g.T ↦₆₄ g.s0.regs.regs 29#5) ∗ ((g.T + 8#64) ↦₆₄ g.s0.regs.regs 30#5) ∗
      ((g.T + 48#64) ↦₆₄ a) ∗ ((g.T + 56#64) ↦₆₄ b) ∗
      ((g.T + 32#64) ↦₆₄ g.s0.regs.regs 21#5) ∗ ((g.T + 40#64) ↦₆₄ g.s0.regs.regs 22#5) ∗ G)
      (Satisfies.of_eq h (by ac_rfl)),
    sat_ldp (a := g.T + 32#64) (b := g.T + 40#64) (F := (g.T ↦₆₄ g.s0.regs.regs 29#5) ∗ ((g.T + 8#64) ↦₆₄ g.s0.regs.regs 30#5) ∗
      ((g.T + 48#64) ↦₆₄ a) ∗ ((g.T + 56#64) ↦₆₄ b) ∗
      ((g.T + 16#64) ↦₆₄ g.s0.regs.regs 19#5) ∗ ((g.T + 24#64) ↦₆₄ g.s0.regs.regs 20#5) ∗ G)
      (Satisfies.of_eq h (by ac_rfl)),
    sat_ldp (a := g.T) (b := g.T + 8#64) (F := ((g.T + 16#64) ↦₆₄ g.s0.regs.regs 19#5) ∗ ((g.T + 24#64) ↦₆₄ g.s0.regs.regs 20#5) ∗
      ((g.T + 32#64) ↦₆₄ g.s0.regs.regs 21#5) ∗ ((g.T + 40#64) ↦₆₄ g.s0.regs.regs 22#5) ∗
      ((g.T + 48#64) ↦₆₄ a) ∗ ((g.T + 56#64) ↦₆₄ b) ∗ G)
      (Satisfies.of_eq h (by ac_rfl))⟩

/-- The fifteen instructions from the `cmp w0, #0` after the last call to the `ret`. -/
def epiW : List (BitVec 32) :=
  [0x7100001f, 0xa94363f7, 0x1a9f17e0, 0xa94153f3, 0xa9425bf5, 0xa8c47bfd, 0xd50323bf, 0xd2800001,
   0xd2800002, 0xd2800003, 0xd2800004, 0xd2800005, 0xd2800010, 0xd2800011, 0xd65f03c0]

/-- The twelve instructions from the `ldp x19, x20` to the `ret`: the state at the `ldp x19, x20`
with `w0 = 1` and `x23`, `x24` those of entry. -/
theorem finishT (g : Run) (h : Hyp g) (E i0 : Nat) (hE : E = 65344 + 4 * i0)
    {F len : Nat} (hs : noRel F len = true) (hF : F ≤ E) (hlen : E + 48 ≤ F + len)
    (hbound : E + 48 ≤ 79792)
    (hw : ∀ k < 12, W[i0 + k]? = epiW[k + 3]?)
    (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running)
    (hr0 : (r 0#5).truncate 32 = 1#32) (hr23 : r 23#5 = g.s0.regs.regs 23#5)
    {a b : BitVec 64}
    (hr24 : r 24#5 = g.s0.regs.regs 24#5) (hHi : g.Hi r) (hv : g.VK v)
    (hCL : (P g.pl g.ex).CodeLoaded m)
    (cb' : List (BitVec 8)) (hcb : cb'.length = 448)
    (hRep : g.Rep g.cfg g.pl (g.c + 248#64) (g.c + 704#64) cb'
      ⟨g.key, some g.iv, g.A, some (g.C ++ cOf (encBit g.pm) (g.Y g.x) g.x)⟩)
    (hm : g.Mem m cb' (ioPost g.io g.inp g.out g.x (g.Y g.x)) a b) :
    Reach g.cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 E) r g.T ps m v) g.Fin := by
  set cpu : V2.Cpu := g.cpu with hcpu
  have hP := placeable h.env
  have hTal : g.T &&& 0b1111#64 = 0#64 := al16_sub _ 64 (by decide) (by decide) h.al
  have f : ∀ (k off : Nat) (w : BitVec 32) (ins : Instr), epiW[k + 3]? = some w → off = E + 4 * k →
      k < 12 → decode w = some ins →
      (P g.pl g.ex).fetchMem m (g.pl.base + BitVec.ofNat 64 off) = some ins := by
    intro k off w ins hk ho hk15 hd
    exact fi hP hCL hs off (i0 + k) w ins (by rw [hw k hk15, hk]) (by omega) hd
  unfold Run.Mem at hm
  obtain ⟨c1, c2, c3, c4⟩ := sav_read (g := g) (m := m) (a := a)
    (b := b) (G := ((g.c + 248#64) ↦ₛ cb') ∗ ((g.c + 704#64) ↦ₛ g.ks) ∗
      ioPost g.io g.inp g.out g.x (g.Y g.x) ∗ capRes g.pl g.cap ∗
      memRegion (g.s0.sp - 1952#64) 1888 ∗ g.D ∗ g.Keep) (Satisfies.of_eq hm (by ac_rfl))
  -- ldp x19, x20
  have e16 : g.T + 16#64 + 8#64 = g.T + 24#64 := by rw [BitVec.add_assoc]; rfl
  refine Reach.mk hrun (f 0 E _
    (.ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) rfl (by omega) (by omega) rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal c2.1 (by rw [e16]; exact c2.2.1), e16,
    c2.2.2.1, c2.2.2.2, pc4]
  -- ldp x21, x22
  have e32 : g.T + 32#64 + 8#64 = g.T + 40#64 := by rw [BitVec.add_assoc]; rfl
  refine Reach.mk hrun (f 1 (E + 4) _
    (.ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)) rfl (by omega) (by omega) rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal c3.1 (by rw [e32]; exact c3.2.1), e32,
    c3.2.2.1, c3.2.2.2, pc4]
  -- ldp x29, x30
  refine Reach.mk hrun (f 2 (E + 4 + 4) _
    (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x40#64)) rfl (by omega) (by omega) rfl) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hTal c4.1 c4.2.1, c4.2.2.1, c4.2.2.2, pc4,
    show g.T + 0x40#64 = g.s0.sp from BitVec.sub_add_cancel _ _]
  -- autiasp
  refine Reach.mk hrun (f 3 (E + 4 + 4 + 4) _ (.hint 0x1d#7) rfl (by omega) (by omega)
    rfl) ?_
  rw [ex_hint, pc4]
  refine Reach.mk hrun (f 4 (E + 4 + 4 + 4 + 4) _
    (.moveWide .W64 .MOVZ (.gpr 1#5) 0x0000#16 0) rfl (by omega) (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide) _, pc4]
  refine Reach.mk hrun (f 5 (E + 4 + 4 + 4 + 4 + 4) _
    (.moveWide .W64 .MOVZ (.gpr 2#5) 0x0000#16 0) rfl (by omega) (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide) _, pc4]
  refine Reach.mk hrun (f 6 (E + 4 + 4 + 4 + 4 + 4 + 4) _
    (.moveWide .W64 .MOVZ (.gpr 3#5) 0x0000#16 0) rfl (by omega) (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide) _, pc4]
  refine Reach.mk hrun (f 7 (E + 4 + 4 + 4 + 4 + 4 + 4 + 4) _
    (.moveWide .W64 .MOVZ (.gpr 4#5) 0x0000#16 0) rfl (by omega) (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide) _, pc4]
  refine Reach.mk hrun (f 8 (E + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) _
    (.moveWide .W64 .MOVZ (.gpr 5#5) 0x0000#16 0) rfl (by omega) (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide) _, pc4]
  refine Reach.mk hrun (f 9 (E + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) _
    (.moveWide .W64 .MOVZ (.gpr 16#5) 0x0000#16 0) rfl (by omega) (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide) _, pc4]
  refine Reach.mk hrun (f 10 (E + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) _
    (.moveWide .W64 .MOVZ (.gpr 17#5) 0x0000#16 0) rfl (by omega) (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide) _, pc4]
  refine Reach.mk hrun (f 11 (E + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) _
    (.ret (.gpr 30#5)) rfl (by omega) (by omega) rfl) ?_
  rw [ex_ret]
  refine Reach.done (done_of_mkS hrun ?_ rfl ?_ hv ?_)
  · simp [upd_apply]
  · intro k h1 h2
    by_cases hk : 25 ≤ k.toNat ∧ k.toNat < 29
    · have : k = 25#5 ∨ k = 26#5 ∨ k = 27#5 ∨ k = 28#5 := by
        simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
      rcases this with e | e | e | e <;> subst e <;> simp [upd_apply] <;> exact hHi _ (by decide) (by decide)
    · have : k = 19#5 ∨ k = 20#5 ∨ k = 21#5 ∨ k = 22#5 ∨ k = 23#5 ∨ k = 24#5 ∨ k = 29#5 := by
        simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
      rcases this with e | e | e | e | e | e | e <;> subst e <;> simp [upd_apply, hr23, hr24]
  -- the postcondition
  have hk := keyOk_exp h.ks
  have e248 : g.c + 248#64 + 448#64 = g.c + 696#64 := by rw [BitVec.add_assoc]; rfl
  have e456 : g.c + 248#64 + 456#64 = g.c + 704#64 := by rw [BitVec.add_assoc]; rfl
  have e700 : g.c + 248#64 + 700#64 = g.c + 948#64 := by rw [BitVec.add_assoc]; rfl
  have hksl : g.ks.length = 244 := keyOk_ks_len h.ks
  set eb := cb' ++ (unpack64 g.q ++ (g.ks ++ g.rest)) with heb
  have hebl : eb.length = 712 := by simp [heb, hcb, hksl, h.rest]
  have ebytes : ((g.c + 248#64) ↦ₛ eb) = ((g.c + 248#64) ↦ₛ cb') ∗ ((g.c + 696#64) ↦₆₄ g.q) ∗
      ((g.c + 704#64) ↦ₛ g.ks) ∗ ((g.c + 948#64) ↦ₛ g.rest) := by
    rw [heb, pointsToBytes_append, pointsToBytes_append, pointsToBytes_append, pointsTo64_eq_bytes]
    simp only [hcb, unpack64_length, hksl, add_add_ofNat, Nat.reduceAdd]

  have hprov : provRepOf g.Rep g.cpu g.pl g.c eb
      ⟨g.key, some g.iv, g.A, some (g.C ++ if encBit g.pm then g.Y g.x else g.x)⟩ := by
    have t1 : eb.take 448 = cb' := List.take_left' hcb
    have t2 : (eb.drop 456).take 244 = g.ks := by
      rw [heb, ← List.append_assoc, List.drop_left' (by simp [hcb]), List.take_left' hksl]
    have t3 : uAt 8 eb 448 = g.q.toNat := by
      rw [← uAt_take_drop 8 eb 448 8 (Nat.le_refl _), heb, List.drop_left' hcb,
        List.take_left' (unpack64_length _), uAt8_unpack]
    refine ⟨g.cfg, h.cfgc, by rw [t1]; exact hRep, by rw [t2]; exact h.ks, ?_⟩
    rw [t3, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rcases h.q with hq | ⟨hi, hq⟩
    · exact Or.inl hq
    · exact Or.inr ⟨hi, by rw [hq]; rfl⟩
  have hsf : memRegion (g.s0.sp - 1952#64) 1888 ∗ g.Sav a b ⊢
      memRegion (g.s0.sp - 1952#64) 1952 := by
    unfold Run.Sav
    have step : ∀ (n : Nat) (a : BitVec 64) (w : BitVec 64), n + 8 < 2 ^ 64 →
        a = g.s0.sp - 1952#64 + BitVec.ofNat 64 n →
        memRegion (g.s0.sp - 1952#64) n ∗ (a ↦₆₄ w) ⊢ memRegion (g.s0.sp - 1952#64) (n + 8) := by
      intro n a w hn ha
      exact Entails.trans (sepConj_mono (Entails.refl _) (cell_region a w))
        (memRegion_merge _ _ n 8 ha (by omega) (by omega))
    have s1 := step 1888 g.T (g.s0.regs.regs 29#5) (by omega) (by unfold Run.T; bv_omega)
    have s2 := step 1896 (g.T + 8#64) (g.s0.regs.regs 30#5) (by omega) (by unfold Run.T; bv_omega)
    have s3 := step 1904 (g.T + 16#64) (g.s0.regs.regs 19#5) (by omega) (by unfold Run.T; bv_omega)
    have s4 := step 1912 (g.T + 24#64) (g.s0.regs.regs 20#5) (by omega) (by unfold Run.T; bv_omega)
    have s5 := step 1920 (g.T + 32#64) (g.s0.regs.regs 21#5) (by omega) (by unfold Run.T; bv_omega)
    have s6 := step 1928 (g.T + 40#64) (g.s0.regs.regs 22#5) (by omega) (by unfold Run.T; bv_omega)
    have s7 := step 1936 (g.T + 48#64) a (by omega) (by unfold Run.T; bv_omega)
    have s8 := step 1944 (g.T + 56#64) b (by omega) (by unfold Run.T; bv_omega)
    simp only [← sepConj_assoc]
    exact Entails.trans (sepConj_mono (Entails.trans (sepConj_mono (Entails.trans (sepConj_mono
      (Entails.trans (sepConj_mono (Entails.trans (sepConj_mono (Entails.trans (sepConj_mono
      (Entails.trans (sepConj_mono s1 (Entails.refl _)) s2) (Entails.refl _)) s3) (Entails.refl _))
      s4) (Entails.refl _)) s5) (Entails.refl _)) s6) (Entails.refl _)) s7) (Entails.refl _)) s8
  have hm2 : m ⊨ (memRegion (g.s0.sp - 1952#64) 1888 ∗
      g.Sav a b) ∗
      ((g.c ↦ₛ g.pm) ∗ ((g.c + 248#64) ↦ₛ eb) ∗ ioPost g.io g.inp g.out g.x (g.Y g.x) ∗
        capRes g.pl g.cap ∗ g.D ∗ g.R) :=
    Satisfies.of_eq hm (by rw [ebytes]; unfold Run.Keep; ac_rfl)
  have hm3 := sat_sep_mono hm2 hsf
  simp only [provUpdateSpec]
  have e0 : g.s0.readReg64 .x0 = g.c := rfl
  have e1 : g.s0.readReg64 .x1 = g.inp := rfl
  have e3 : g.s0.readReg64 .x3 = g.out := rfl
  simp only [e0, e1, e3, sepConj_assoc]
  rw [sat_pure_sep]
  refine ⟨?_, ?_⟩
  · simpa [State.readReg32, Reg.x0, upd_apply] using hr0
  unfold provEng
  rw [show ∀ (X : SepProp) (Z : List (BitVec 8) → SepProp) (U : SepProp),
      (X ∗ ((∃∗ b, Z b) ∗ U)) = ((∃∗ b, Z b) ∗ (X ∗ U)) from fun _ _ _ => sepConj_left_comm _ _ _,
    sepExists_sepConj, sat_sepExists]
  refine ⟨eb, ?_⟩
  simp only [sepConj_assoc]
  rw [sat_pure_sep]
  refine ⟨⟨hebl, hprov⟩, ?_⟩
  exact Satisfies.of_eq hm3 (by simp only [stackFrame, Run.D, Run.Y, Run.C]; ac_rfl)


theorem finish (g : Run) (h : Hyp g) (E i0 : Nat) (hE : E = 65344 + 4 * i0)
    {F len : Nat} (hs : noRel F len = true) (hF : F ≤ E) (hlen : E + 60 ≤ F + len)
    (hbound : E + 60 ≤ 79792)
    (hw : ∀ k < 15, W[i0 + k]? = epiW[k]?)
    (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running)
    (hr0 : (r 0#5).truncate 32 = 0#32) (hHi : g.Hi r) (hv : g.VK v)
    (hCL : (P g.pl g.ex).CodeLoaded m)
    (cb' : List (BitVec 8)) (hcb : cb'.length = 448)
    (hRep : g.Rep g.cfg g.pl (g.c + 248#64) (g.c + 704#64) cb'
      ⟨g.key, some g.iv, g.A, some (g.C ++ cOf (encBit g.pm) (g.Y g.x) g.x)⟩)
    (hm : g.Mem m cb' (ioPost g.io g.inp g.out g.x (g.Y g.x)) (g.s0.regs.regs 23#5)
      (g.s0.regs.regs 24#5)) :
    Reach g.cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 E) r g.T ps m v) g.Fin := by
  set cpu : V2.Cpu := g.cpu with hcpu
  have hP := placeable h.env
  have hTal : g.T &&& 0b1111#64 = 0#64 := al16_sub _ 64 (by decide) (by decide) h.al
  have f : ∀ (k off : Nat) (w : BitVec 32) (ins : Instr), epiW[k]? = some w → off = E + 4 * k →
      k < 15 → decode w = some ins →
      (P g.pl g.ex).fetchMem m (g.pl.base + BitVec.ofNat 64 off) = some ins := by
    intro k off w ins hk ho hk15 hd
    exact fi hP hCL hs off (i0 + k) w ins (by rw [hw k hk15, hk]) (by omega) hd
  have hm' := hm
  unfold Run.Mem at hm'
  -- cmp w0, #0
  refine Reach.mk hrun (f 0 E _ (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0x000#12 false) rfl (by omega)
    (by omega) rfl) ?_
  rw [ex_cmpw0 _ _ _ _ _ _ _ _ _ (by decide), hr0, pc4]
  -- ldp x23, x24
  obtain ⟨c1, c2, c3, c4⟩ := sav_read (g := g) (m := m) (a := g.s0.regs.regs 23#5)
    (b := g.s0.regs.regs 24#5) (G := ((g.c + 248#64) ↦ₛ cb') ∗ ((g.c + 704#64) ↦ₛ g.ks) ∗
      ioPost g.io g.inp g.out g.x (g.Y g.x) ∗ capRes g.pl g.cap ∗
      memRegion (g.s0.sp - 1952#64) 1888 ∗ g.D ∗ g.Keep) (Satisfies.of_eq hm' (by ac_rfl))
  have e48 : g.T + 48#64 + 8#64 = g.T + 56#64 := by rw [BitVec.add_assoc]; rfl
  refine Reach.mk hrun (f 1 (E + 4) _ (.ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset .sp 0x30#64)) rfl
    (by omega) (by omega) rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal c1.1 (by rw [e48]; exact c1.2.1), e48,
    c1.2.2.1, c1.2.2.2, pc4]
  -- cset w0, eq
  refine Reach.mk hrun (f 2 (E + 4 + 4) _ (.condSelect .W32 .CSINC (.gpr 0#5) .xzr .xzr .NE) rfl
    (by omega) (by omega) rfl) ?_
  rw [ex_cset_eq _ _ _ _ _ _ _ _ _ (by decide) cmpw0_z, pc4]
  refine finishT g h (E + 4 + 4 + 4) (i0 + 3) (by omega) hs (by omega) (by omega) (by omega)
    (fun k hk => by rw [show i0 + 3 + k = i0 + (k + 3) by omega, hw (k + 3) (by omega)]) sb _ _
    m v hrun ?_ ?_ ?_ ?_ hv hCL cb' hcb hRep hm
  · simp [upd_apply]
  · simp [upd_apply]
  · simp [upd_apply]
  · exact (hHi.upd 23#5 _ (by decide)).upd 24#5 _ (by decide) |>.upd 0#5 _ (by decide)

/-! ## Calling the `gcm128` functions -/

theorem crypt_pre {enc ctr : Bool} {frame : Nat} {Rep : GcmRep} {cpu : V2.Cpu} {cfg : GcmCfg}
    {pl : Placement} {sb : State}
    {tgt : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {kp : BitVec 64} {ks key iv A : List (BitVec 8)}
    {ct : Option (List (BitVec 8))} {io : Option Bool} {x o cb : List (BitVec 8)} {D F : SepProp}
    (hcfg : CfgCpu cpu cfg) (hks : KeyOk cfg.impl key ks) (h3 : (r 3#5).toNat = x.length)
    (ho : o.length = x.length) (hl : (ct.getD []).length + x.length ≤ 2 ^ 36 - 32)
    (h4 : ctr = true → CtrFnOk cpu pl cfg.impl (r 4#5))
    (hcb : cb.length = 448) (hR : Rep cfg pl (r 0#5) kp cb ⟨key, some iv, A, ct⟩)
    (h : m ⊨ (r 0#5 ↦ₛ cb) ∗ (kp ↦ₛ ks) ∗ ioPre io (r 1#5) (r 2#5) x o ∗
      memRegion (sp - BitVec.ofNat 64 frame) frame ∗ D ∗ F) :
    m ⊨ (gcmCryptSpec enc ctr frame Rep cpu pl).pre (cfg, false, kp, ks, key, iv, A, ct, io, x, o)
      (mkS sb tgt r sp ps m v) ∗ D ∗ F := by
  have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = r 0#5 := rfl
  have e1 : (mkS sb tgt r sp ps m v).readReg64 .x1 = r 1#5 := rfl
  have e2 : (mkS sb tgt r sp ps m v).readReg64 .x2 = r 2#5 := rfl
  have e3 : (mkS sb tgt r sp ps m v).readReg64 .x3 = r 3#5 := rfl
  have e4 : (mkS sb tgt r sp ps m v).readReg64 .x4 = r 4#5 := rfl
  simp only [gcmCryptSpec, e0, e1, e2, e3, e4, sepConj_assoc]
  rw [sat_pure_sep]
  refine ⟨⟨hcfg, hks, h3, ho, hl, h4⟩, ?_⟩
  unfold gcmCtx
  rw [sepExists_sepConj, sat_sepExists]
  refine ⟨cb, ?_⟩
  simp only [sepConj_assoc]
  rw [sat_pure_sep]
  refine ⟨⟨hcb, hR⟩, ?_⟩
  exact Satisfies.of_eq h (by simp only [stackFrame, mkS_sp, bytesIn, Bool.false_eq_true, if_false])

theorem crypt_post {enc ctr : Bool} {frame : Nat} {Rep : GcmRep} {cpu : V2.Cpu} {cfg : GcmCfg}
    {pl : Placement} {sb sf : State}
    {tgt : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {kp : BitVec 64} {ks key iv A : List (BitVec 8)}
    {ct : Option (List (BitVec 8))} {io : Option Bool} {x o : List (BitVec 8)} {D F : SepProp}
    (h : sf.mem ⊨ (gcmCryptSpec enc ctr frame Rep cpu pl).post (cfg, false, kp, ks, key, iv, A, ct, io, x, o)
      (mkS sb tgt r sp ps m v) sf ∗ D ∗ F) :
    (sf.regs.regs 0#5).truncate 32 = 0#32 ∧
    ∃ cb : List (BitVec 8), cb.length = 448 ∧
      Rep cfg pl (r 0#5) kp cb ⟨key, some iv, A, some (ct.getD [] ++
        cOf enc (ctrBytes key iv (ct.getD []).length x) x)⟩ ∧
      (cfg = bulkCfg → (ct.getD [] ++ cOf enc (ctrBytes key iv (ct.getD []).length x) x).length % 16 = 0 →
        GcmView pl kp cb key iv A (ct.getD [] ++ cOf enc (ctrBytes key iv (ct.getD []).length x) x)) ∧
      (sf.mem ⊨ (r 0#5 ↦ₛ cb) ∗ (kp ↦ₛ ks) ∗
        ioPost io (r 1#5) (r 2#5) x (ctrBytes key iv (ct.getD []).length x) ∗
        memRegion (sp - BitVec.ofNat 64 frame) frame ∗ D ∗ F) := by
  have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = r 0#5 := rfl
  have e1 : (mkS sb tgt r sp ps m v).readReg64 .x1 = r 1#5 := rfl
  have e2 : (mkS sb tgt r sp ps m v).readReg64 .x2 = r 2#5 := rfl
  simp only [gcmCryptSpec, e0, e1, e2, sepConj_assoc] at h
  rw [sat_pure_sep] at h
  obtain ⟨h0, h⟩ := h
  refine ⟨h0, ?_⟩
  unfold gcmCtxV at h
  rw [sepExists_sepConj, sat_sepExists] at h
  obtain ⟨cb, h⟩ := h
  simp only [sepConj_assoc] at h
  rw [sat_pure_sep] at h
  obtain ⟨⟨hcb, hR, hV⟩, h⟩ := h
  refine ⟨cb, hcb, hR, hV, ?_⟩
  exact Satisfies.of_eq h (by simp only [stackFrame, mkS_sp, bytesIn, Bool.false_eq_true, if_false])

theorem Bnd_gcmCtx (Rep : GcmRep) (cfg : GcmCfg) (pl : Placement) (c ks : BitVec 64) (st : GcmAbs)
    (hr : UserSpace.Range c 448) : Bnd (gcmCtx Rep cfg pl c ks st) := by
  unfold gcmCtx
  refine Bnd_exists fun cb => Bnd_pure_sep fun hh => Bnd_bytes' _ _ fun _ => ?_
  rw [hh.1]; exact hr

/-- `crypt_pre` with the callee's precondition under `UserSpace.within`. -/
theorem crypt_pre_w {enc ctr : Bool} {frame : Nat} {Rep : GcmRep} {cpu : V2.Cpu} {cfg : GcmCfg}
    {pl : Placement} {sb : State}
    {tgt : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {kp : BitVec 64} {ks key iv A : List (BitVec 8)}
    {ct : Option (List (BitVec 8))} {io : Option Bool} {x o cb : List (BitVec 8)} {D F : SepProp}
    (hcfg : CfgCpu cpu cfg) (hks : KeyOk cfg.impl key ks) (h3 : (r 3#5).toNat = x.length)
    (ho : o.length = x.length) (hl : (ct.getD []).length + x.length ≤ 2 ^ 36 - 32)
    (h4 : ctr = true → CtrFnOk cpu pl cfg.impl (r 4#5))
    (hcb : cb.length = 448) (hR : Rep cfg pl (r 0#5) kp cb ⟨key, some iv, A, ct⟩)
    (hrc : UserSpace.Range (r 0#5) 448) (hrk : UserSpace.Range kp 244)
    (hrx : 0 < x.length → UserSpace.Range (r 1#5) x.length)
    (hro : 0 < o.length → UserSpace.Range (r 2#5) o.length)
    (hrs : UserSpace.Range (sp - BitVec.ofNat 64 frame) frame) (hD : Bnd D)
    (h : m ⊨ (r 0#5 ↦ₛ cb) ∗ (kp ↦ₛ ks) ∗ ioPre io (r 1#5) (r 2#5) x o ∗
      memRegion (sp - BitVec.ofNat 64 frame) frame ∗ D ∗ F) :
    m ⊨ UserSpace.within ((gcmCryptSpec enc ctr frame Rep cpu pl).pre
      (cfg, false, kp, ks, key, iv, A, ct, io, x, o) (mkS sb tgt r sp ps m v) ∗ D) ∗ F := by
  have hraw := crypt_pre (enc := enc) (ctr := ctr) (sb := sb) (tgt := tgt) (ps := ps) (v := v)
    hcfg hks h3 ho hl h4 hcb hR h
  refine within_pre ?_ (Satisfies.of_eq hraw (by rw [sepConj_assoc]))
  have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = r 0#5 := rfl
  have e1 : (mkS sb tgt r sp ps m v).readReg64 .x1 = r 1#5 := rfl
  have e2 : (mkS sb tgt r sp ps m v).readReg64 .x2 = r 2#5 := rfl
  have e3 : (mkS sb tgt r sp ps m v).readReg64 .x3 = r 3#5 := rfl
  have e4 : (mkS sb tgt r sp ps m v).readReg64 .x4 = r 4#5 := rfl
  have hks244 := keyOk_ks_len hks
  simp only [gcmCryptSpec, e0, e1, e2, e3, e4, sepConj_assoc, stackFrame, mkS_sp, bytesIn,
    Bool.false_eq_true, if_false]
  refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_gcmCtx _ _ _ _ _ _ hrc) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
    (Bnd_sep (Bnd_ioPre _ _ _ _ _ hrx hro) (Bnd_sep (Bnd_memRegion' _ _ fun _ => hrs) hD))))
  rw [hks244]; exact hrk

/-! ## The last call: `CRYPTO_gcm128_{en,de}crypt_ctr32` on the rest -/

/-- The state before the arguments of the last call are moved: `xd` is done, `xr` remains. -/
structure AtTail (g : Run) (sb : State) (r : BitVec 5 → BitVec 64) (m : Memory)
    (v : BitVec 5 → BitVec 128) : Prop where
  run : sb.status = .Running
  hi : g.Hi r
  vk : g.VK v
  code : (P g.pl g.ex).CodeLoaded m
  r4 : r 4#5 = g.q
  r23 : r 23#5 = g.c + 248#64
  qok : CtrFnOk g.cpu g.pl g.cfg.impl g.q
  data : ∃ (xd xr od orr cb : List (BitVec 8)) (ct1 : Option (List (BitVec 8))),
    g.x = xd ++ xr ∧ g.o = od ++ orr ∧ od.length = xd.length ∧ cb.length = 448 ∧
    ct1.getD [] = g.C ++ cOf (encBit g.pm) (g.Y xd) xd ∧
    g.Rep g.cfg g.pl (g.c + 248#64) (g.c + 704#64) cb ⟨g.key, some g.iv, g.A, ct1⟩ ∧
    (r 20#5).toNat = xr.length ∧ r 21#5 = g.out + BitVec.ofNat 64 xd.length ∧
    r 22#5 = g.inp + BitVec.ofNat 64 xd.length ∧
    g.Mem m cb (ioPost g.io g.inp g.out xd (g.Y xd) ∗
      ioPre g.io (g.inp + BitVec.ofNat 64 xd.length) (g.out + BitVec.ofNat 64 xd.length) xr orr)
      (g.s0.regs.regs 23#5) (g.s0.regs.regs 24#5)

theorem tail_call (g : Run) (h : Hyp g) (B o i i0 : Nat) {name : String}
    (hI : internalOk name (gcmCryptSpec (encBit g.pm) true 1888 g.Rep)) (hq : CtrFnOk g.cpu g.pl g.cfg.impl g.q)
    (hsym : lookup name opensslDebianAesGcmAllText.symbols = some o)
    (hbl : blChk B name = true) (hw : W[i]? = some 0x94000000#32) (hB : B = 65344 + 4 * i)
    (hE : B + 4 = 65344 + 4 * i0)
    {F len : Nat} (hs : noRel F len = true) (hF : F ≤ B + 4) (hlen : B + 4 + 60 ≤ F + len)
    (hbound : B + 4 + 60 ≤ 79792)
    (hwe : ∀ k < 15, W[i0 + k]? = epiW[k]?)
    (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running) (hHi : g.Hi r) (hv : g.VK v)
    (hCL : (P g.pl g.ex).CodeLoaded m)
    (xd xr od orr cb : List (BitVec 8)) (ct1 : Option (List (BitVec 8)))
    (hx : g.x = xd ++ xr) (ho : g.o = od ++ orr) (hod : od.length = xd.length)
    (hcb : cb.length = 448)
    (hct1 : ct1.getD [] = g.C ++ cOf (encBit g.pm) (g.Y xd) xd)
    (hR : g.Rep g.cfg g.pl (g.c + 248#64) (g.c + 704#64) cb ⟨g.key, some g.iv, g.A, ct1⟩)
    (r0 : r 0#5 = g.c + 248#64) (r1 : r 1#5 = g.inp + BitVec.ofNat 64 xd.length)
    (r2 : r 2#5 = g.out + BitVec.ofNat 64 xd.length) (r3 : (r 3#5).toNat = xr.length)
    (r4 : r 4#5 = g.q)
    (hm : g.Mem m cb (ioPost g.io g.inp g.out xd (g.Y xd) ∗
      ioPre g.io (g.inp + BitVec.ofNat 64 xd.length) (g.out + BitVec.ofNat 64 xd.length) xr orr)
      (g.s0.regs.regs 23#5) (g.s0.regs.regs 24#5)) :
    Reach g.cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 B) r g.T ps m v) g.Fin := by
  set cpu : V2.Cpu := g.cpu with hcpu
  have hP := placeable h.env
  have hk := keyOk_exp h.ks
  have hTal : g.T &&& 0b1111#64 = 0#64 := al16_sub _ 64 (by decide) (by decide) h.al
  have hxl : g.x.length = xd.length + xr.length := by rw [hx, List.length_append]
  have horr : orr.length = xr.length := by
    have e := h.olen; rw [ho, hx, List.length_append, List.length_append] at e; omega
  have hol : g.o.length = xd.length + orr.length := by rw [ho, List.length_append, hod]
  have hcl : (ct1.getD []).length = g.C.length + xd.length := by
    rw [hct1, List.length_append]
    unfold cOf; split
    · rw [ctrBytes_length _ hk]
    · rfl
  refine bl_fn hP hbl hsym hw hB hrun hCL ?_
  unfold Run.Mem at hm
  have eT : g.T - BitVec.ofNat 64 1888 = g.s0.sp - 1952#64 := by unfold Run.T; bv_omega
  have hrs : UserSpace.Range (g.T - BitVec.ofNat 64 1888) 1888 := by
    rw [eT]; exact Range_mono h.rs (by omega)
  refine call_internal (cpu := cpu) (g.cfg, false, g.c + 704#64, g.ks, g.key, g.iv, g.A, ct1, g.io, xr, orr)
    hI h.env hsym (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (ioPost g.io g.inp g.out xd (g.Y xd) ∗ capRes g.pl g.cap ∗
      g.Sav (g.s0.regs.regs 23#5) (g.s0.regs.regs 24#5) ∗ g.Keep) hrun hTal hCL
    (fun sf hh => steps_cl' hh hCL) ?_ ?_
  · refine crypt_pre_w (D := roData g.pl) h.cfgc h.ks ?_ horr ?_ ?_ hcb ?_ ?_ ?_ ?_ ?_ ?_ h.rd ?_
    · simpa [upd_apply] using r3
    · have := h.lim; omega
    · intro _
      have e4 : upd r 30#5 (g.pl.base + BitVec.ofNat 64 (B + 4)) 4#5 = g.q := by
        simpa [upd_apply] using r4
      rw [e4]
      exact hq
    · simpa [upd_apply, r0] using hR
    · simp only [upd_apply, reduceIte, BitVec.reduceEq, r0]; exact h.rc
    · exact h.rk
    · intro hn
      simp only [upd_apply, reduceIte, BitVec.reduceEq, r1]
      exact Range_add_ofNat (h.rx (by omega)) (o := xd.length) (k := xr.length) (by omega)
    · intro hn
      simp only [upd_apply, reduceIte, BitVec.reduceEq, r2]
      refine Range_add_ofNat (h.ro (by omega)) (o := xd.length) (k := orr.length) (by omega)
    · exact hrs
    · refine Satisfies.of_eq hm ?_
      simp (config := { decide := true }) only [upd_apply, if_false, r0, r1, r2, eT, Run.D]
      ac_rfl
  intro sf hret hpost
  obtain ⟨h0, cb', hcb', hR', _, hm'⟩ := crypt_post hpost
  simp (config := { decide := true }) only [upd_apply, if_false, r0, r1, r2, eT] at hm' hR'
  have hpc : sf.pc = g.pl.base + BitVec.ofNat 64 (B + 4) := by rw [hret.pc]; simp [upd_apply]
  refine Reach.congr (mkS_self sf).symm ?_
  rw [hpc, hret.sp]
  have hHi' : g.Hi sf.regs.regs := (hHi.upd 30#5 _ (by decide)).ret hret.kept
  have hyr : g.Y g.x = g.Y xd ++ ctrBytes g.key g.iv (ct1.getD []).length xr := by
    unfold Run.Y
    rw [hx, ctrBytes_append _ hk, hcl]
  have hylen : (g.Y xd).length = xd.length := ctrBytes_length _ hk _ _ _
  refine finish g h (B + 4) i0 hE hs hF hlen hbound hwe sf _ _ _ _ hret.running h0 hHi'
    (hv.ret hret.vkept) hret.code cb' hcb' ?_ ?_
  · have e : g.C ++ cOf (encBit g.pm) (g.Y g.x) g.x = ct1.getD [] ++
        cOf (encBit g.pm) (ctrBytes g.key g.iv (ct1.getD []).length xr) xr := by
      rw [hyr, hct1]
      unfold cOf
      cases encBit g.pm
      · simp only [Bool.false_eq_true, if_false, List.append_assoc]; rw [← hx]
      · simp only [if_true, List.append_assoc]
    rw [e]; exact hR'
  · unfold Run.Mem
    refine Satisfies.of_eq hm' ?_
    have e : ioPost g.io g.inp g.out g.x (g.Y g.x) = ioPost g.io g.inp g.out xd (g.Y xd) ∗
        ioPost g.io (g.inp + BitVec.ofNat 64 xd.length) (g.out + BitVec.ofNat 64 xd.length) xr
          (ctrBytes g.key g.iv (ct1.getD []).length xr) := by
      rw [hyr]
      conv => lhs; arg 4; rw [hx]
      exact ioPost_append _ _ _ _ _ _ _ hylen _ rfl
    rw [e]
    simp only [Run.D]
    ac_rfl

end AesGcmAllProvUpd

end
end

section
section
/-! # The bulk path of `generic_aes_gcm_cipher_update` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmAllProvUpd

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep provUpdateSpec provRepOf provEng ProvRep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmAll128.B AesGcmDebian.Sp80038D

/-! ## The bulk path -/

/-- The 24 instructions of the bulk path, from the load of `mres` to the branch to the tail. -/
def bulkW (cbzW bW : BitVec 32) : List (BitVec 32) :=
  [0xb9427278, 0xaa0303e2, 0xaa1703e0, 0x4b1803f8, 0x92400f18, 0xaa1803e3, 0x94000000, cbzW,
   0xf9414263, 0x8b1802a1, 0xcb180282, 0x8b1802c0, 0xaa1703e4, 0x9104e265, 0x94000000, 0x8b000318,
   0xf9409a61, 0x8b1802d6, 0xf9415e64, 0x8b000021, 0x8b1802b5, 0xcb180294, 0xf9009a61, bW]

/-- The `gcm` bytes, in the pieces the bulk path reads and writes. -/
def pieces (a s : List (BitVec 8)) (l : BitVec 64) (xi t : List (BitVec 8)) : List (BitVec 8) :=
  a ++ (s ++ (unpack64 l ++ (xi ++ t)))

theorem pieces_mem (p : BitVec 64) (a s : List (BitVec 8)) (l : BitVec 64) (xi u ht w : List (BitVec 8))
    (ha : a.length = 16) (hs : s.length = 40) (hxi : xi.length = 16) (hu : u.length = 16)
    (hht : ht.length = 192) :
    (p ↦ₛ pieces a s l xi (u ++ (ht ++ w))) = (p ↦ₛ a) ∗ ((p + 16#64) ↦ₛ s) ∗
      ((p + 56#64) ↦₆₄ l) ∗ ((p + 64#64) ↦ₛ xi) ∗ ((p + 80#64) ↦ₛ u) ∗
      (((p + 64#64) + 32#64) ↦ₛ ht) ∗ ((p + 288#64) ↦ₛ w) := by
  unfold pieces
  simp only [pointsToBytes_append, pointsTo64_eq_bytes, ha, hs, hxi, hu, hht, unpack64_length,
    add_add_ofNat, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem noSignedWrap_sub {a : BitVec 64} {n r k : Nat} (h : NoSignedWrap a n) (hr : r + k ≤ n) :
    NoSignedWrap (a + BitVec.ofNat 64 r) k := by
  unfold NoSignedWrap at h ⊢
  have ha := BitVec.toInt_eq_toNat_cond a
  have hb := BitVec.toInt_eq_toNat_cond (a + BitVec.ofNat 64 r)
  have hn := BitVec.toNat_add a (BitVec.ofNat 64 r)
  rw [BitVec.toNat_ofNat] at hn
  have := a.isLt
  split_ifs at ha hb <;> omega

theorem bulk (g : Run) (h : Hyp g) (E0 i0 : Nat) (hE : E0 = 65344 + 4 * i0)
    {cbzW bW : BitVec 32} {cbzOff bOff : BitVec 64} (T0 : Nat)
    (hW : (W.drop i0).take 24 = bulkW cbzW bW)
    (hcbz : decode cbzW = some (.cbz .W32 true (.gpr 0#5) cbzOff))
    (hb : decode bW = some (.b bOff))
    (hT : BitVec.ofNat 64 (E0 + 92) + bOff = BitVec.ofNat 64 T0)
    {F1 n1 F2 n2 F3 n3 : Nat} (s1 : noRel F1 n1 = true) (s2 : noRel F2 n2 = true)
    (s3 : noRel F3 n3 = true) (h1 : F1 ≤ E0 ∧ E0 + 24 ≤ F1 + n1)
    (h2 : F2 ≤ E0 + 28 ∧ E0 + 56 ≤ F2 + n2) (h3 : F3 ≤ E0 + 60 ∧ E0 + 96 ≤ F3 + n3)
    (hbound : E0 + 96 ≤ 79792)
    {nameG nameA : String} {oG oA : Nat}
    (hG : internalOk nameG (gcmCryptSpec (encBit g.pm) false (if encBit g.pm then 256 else 224)
      g.Rep))
    (hsymG : lookup nameG opensslDebianAesGcmAllText.symbols = some oG)
    (hblG : blChk (E0 + 24) nameG = true)
    (hA : internalOk nameA (armv8GcmSpec 144 (encBit g.pm)))
    (hsymA : lookup nameA opensslDebianAesGcmAllText.symbols = some oA)
    (hblA : blChk (E0 + 56) nameA = true)
    (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running) (hHi : g.Hi r) (hv : g.VK v)
    (hCL : (P g.pl g.ex).CodeLoaded m) (h512 : 512 ≤ g.x.length) (hcfg : g.cfg = bulkCfg)
    (cb : List (BitVec 8)) (hcb : cb.length = 448)
    (hR : g.Rep g.cfg g.pl (g.c + 248#64) (g.c + 704#64) cb ⟨g.key, some g.iv, g.A, g.ct⟩)
    (r1 : r 1#5 = g.inp) (r3 : r 3#5 = g.out) (r19 : r 19#5 = g.c)
    (r20 : r 20#5 = g.s0.regs.regs 2#5) (r21 : r 21#5 = g.out) (r22 : r 22#5 = g.inp)
    (r23 : r 23#5 = g.c + 248#64)
    (hm : g.Mem m cb (ioPre g.io g.inp g.out g.x g.o) (g.s0.regs.regs 23#5)
      (g.s0.regs.regs 24#5))
    (hk' : ∀ (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128), AtTail g sb r m v →
      Reach g.cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 T0) r g.T ps m v) g.Fin) :
    Reach g.cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 E0) r g.T ps m v) g.Fin := by
  set cpu : V2.Cpu := g.cpu with hcpu
  have hP := placeable h.env
  have hk := keyOk_exp h.ks
  have hTal : g.T &&& 0b1111#64 = 0#64 := al16_sub _ 64 (by decide) (by decide) h.al
  have hxlt : g.x.length < 2 ^ 64 := by have := h.lim; omega
  have wk : ∀ k < 24, W[i0 + k]? = (bulkW cbzW bW)[k]? := by
    intro k hk
    rw [← hW, List.getElem?_take, if_pos hk, List.getElem?_drop]
  obtain ⟨hM, hVS, _⟩ := h.gcm
  have hks8 : KeySchedOk g.key g.ks := by have := h.ks; rw [hcfg] at this; exact this
  have hRb : g.Rep bulkCfg g.pl (g.c + 248#64) (g.c + 704#64) cb ⟨g.key, some g.iv, g.A, g.ct⟩ := by
    rw [← hcfg]; exact hR
  have hbase : BaseCpu g.cpu := h.base
  have hqok : CtrFnOk g.cpu g.pl g.cfg.impl g.q := by
    rcases h.q with hq | ⟨hi, _⟩
    · exact hq
    · rw [hcfg] at hi; exact absurd hi (by decide)
  have haes : g.cpu.has V2.Hwcap.AES = true := by have := h.cfgc; rw [hcfg] at this; exact this.2.1 rfl
  have hpmull : g.cpu.has V2.Hwcap.PMULL = true := by have := h.cfgc; rw [hcfg] at this; exact this.2.2 rfl
  have f1 : ∀ (m : Memory), (P g.pl g.ex).CodeLoaded m → ∀ (k off : Nat) (w : BitVec 32)
      (ins : Instr), (bulkW cbzW bW)[k]? = some w → off = E0 + 4 * k → k < 6 → decode w = some ins →
      (P g.pl g.ex).fetchMem m (g.pl.base + BitVec.ofNat 64 off) = some ins := by
    intro m hCL k off w ins hkk ho hk6 hd
    exact fi hP hCL s1 off (i0 + k) w ins (by rw [wk k (by omega), hkk]) (by omega) hd
  have f2 : ∀ (m : Memory), (P g.pl g.ex).CodeLoaded m → ∀ (k off : Nat) (w : BitVec 32)
      (ins : Instr), (bulkW cbzW bW)[k]? = some w → off = E0 + 4 * k → 7 ≤ k ∧ k < 14 →
      decode w = some ins →
      (P g.pl g.ex).fetchMem m (g.pl.base + BitVec.ofNat 64 off) = some ins := by
    intro m hCL k off w ins hkk ho hk6 hd
    exact fi hP hCL s2 off (i0 + k) w ins (by rw [wk k (by omega), hkk]) (by omega) hd
  have f3 : ∀ (m : Memory), (P g.pl g.ex).CodeLoaded m → ∀ (k off : Nat) (w : BitVec 32)
      (ins : Instr), (bulkW cbzW bW)[k]? = some w → off = E0 + 4 * k → 15 ≤ k ∧ k < 24 →
      decode w = some ins →
      (P g.pl g.ex).fetchMem m (g.pl.base + BitVec.ofNat 64 off) = some ins := by
    intro m hCL k off w ins hkk ho hk6 hd
    exact fi hP hCL s3 off (i0 + k) w ins (by rw [wk k (by omega), hkk]) (by omega) hd
  unfold Run.Mem at hm
  -- ldr w24, [x19, #0x270]
  have hrd : Readable m (g.c + 248#64) cb := readable_of_rw hm
  have e270 : g.c + 0x270#64 = g.c + 248#64 + BitVec.ofNat 64 376 := by
    rw [BitVec.add_assoc]; rfl
  have c270 : m.canRead (g.c + 0x270#64) 4 = true := by
    rw [e270]; exact canRead_slice hrd 376 4 (by omega)
  have v270 : (m.read32 (g.c + 0x270#64)).toNat % 16 = g.C.length % 16 := by
    rw [e270, read32_uAt hrd 376 (by omega)]
    exact hM _ _ _ _ _ _ _ _ _ hR
  refine Reach.mk hrun (f1 m hCL 0 E0 _
    (.ldr .W32 .W32 false (.gpr 24#5) (.Offset (.gpr 19#5) 0x270#64)) rfl (by omega) (by omega) rfl)
    ?_
  rw [ex_ldrw_imm _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) _ (by rw [r19]; exact c270), r19, pc4]
  generalize hmres : m.read32 (g.c + 0x270#64) = mres at v270 ⊢
  refine Reach.mk hrun (f1 m hCL 1 (E0 + 4) _
    (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 3#5) .LSL 0) rfl (by omega) (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (f1 m hCL 2 (E0 + 4 + 4) _
    (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 23#5) .LSL 0) rfl (by omega) (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (f1 m hCL 3 (E0 + 4 + 4 + 4) _
    (.addSubShift .W32 .SUB (.gpr 24#5) .xzr (.gpr 24#5) .LSL 0) rfl (by omega) (by omega) rfl) ?_
  rw [ex_neg32 _ _ _ _ _ _ _ _ _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (f1 m hCL 4 (E0 + 4 + 4 + 4 + 4) _
    (.logicalImm .W64 .AND (.gpr 24#5) (.gpr 24#5) 0xf#64) rfl (by omega) (by omega) rfl) ?_
  rw [ex_and_imm _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (f1 m hCL 5 (E0 + 4 + 4 + 4 + 4 + 4) _
    (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 24#5) .LSL 0) rfl (by omega) (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_true, if_false, r3, r23]
  obtain ⟨res, hres⟩ : ∃ res : Nat, res = (16 - g.C.length % 16) % 16 := ⟨_, rfl⟩
  have hresv : (BitVec.zeroExtend 64 (0#32 - BitVec.truncate 32 (BitVec.zeroExtend 64 mres)) &&&
      0xf#64) = BitVec.ofNat 64 res := by
    apply BitVec.eq_of_toNat_eq
    have e : (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
    rw [BitVec.toNat_and, e, Nat.and_two_pow_sub_one_eq_mod]
    have := mres.isLt
    simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [hresv]
  have hres16 : res < 16 := by omega
  have hrx : res ≤ g.x.length := by omega
  -- split the buffers at `res`
  obtain ⟨x1, xr0, hx1, hx1l⟩ : ∃ x1 xr0, g.x = x1 ++ xr0 ∧ x1.length = res :=
    ⟨g.x.take res, g.x.drop res, (List.take_append_drop _ _).symm, by rw [List.length_take]; omega⟩
  obtain ⟨o1, or0, ho1, ho1l⟩ : ∃ o1 or0, g.o = o1 ++ or0 ∧ o1.length = res :=
    ⟨g.o.take res, g.o.drop res, (List.take_append_drop _ _).symm, by
      rw [List.length_take, h.olen]; omega⟩
  have hxl : g.x.length = res + xr0.length := by rw [hx1, List.length_append, hx1l]
  have hor0 : or0.length = xr0.length := by
    have e := h.olen; rw [ho1, hx1, List.length_append, List.length_append] at e; omega
  rw [hx1, ho1, ioPre_append g.io g.inp g.out x1 xr0 o1 or0 (by omega) res hx1l.symm] at hm
  -- call CRYPTO_gcm128_{en,de}crypt
  refine bl_fn hP (off := E0 + 4 + 4 + 4 + 4 + 4 + 4) (i := i0 + 6)
    (by rw [show E0 + 4 + 4 + 4 + 4 + 4 + 4 = E0 + 24 by omega]; exact hblG) hsymG
    (by rw [wk 6 (by omega)]; rfl) (by omega) hrun hCL ?_
  obtain ⟨frG, hfrG, hfr1, hfr2⟩ : ∃ n, n = (if encBit g.pm then 256 else 224) ∧ n ≤ 1888 ∧
      n % 16 = 0 := ⟨_, rfl, by split <;> omega, by split <;> omega⟩
  rw [← hfrG] at hG
  have eF : g.s0.sp - 1952#64 + BitVec.ofNat 64 (1888 - frG) = g.T - BitVec.ofNat 64 frG := by
    unfold Run.T
    apply BitVec.eq_of_toNat_eq
    have := g.s0.sp.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hrsG : UserSpace.Range (g.T - BitVec.ofNat 64 frG) frG := by
    rw [← eF]; exact Range_add_ofNat h.rs (o := 1888 - frG) (k := frG) (by omega)
  have hsplit : memRegion (g.s0.sp - 1952#64) 1888 ⊢
      memRegion (g.s0.sp - 1952#64) (1888 - frG) ∗ memRegion (g.T - BitVec.ofNat 64 frG) frG := by
    have e := eF
    have := memRegion_split (g.s0.sp - 1952#64) (1888 - frG) frG (by omega)
    rw [show 1888 - frG + frG = 1888 by omega, e] at this
    exact this
  have hmerge : memRegion (g.s0.sp - 1952#64) (1888 - frG) ∗
      memRegion (g.T - BitVec.ofNat 64 frG) frG ⊢ memRegion (g.s0.sp - 1952#64) 1888 := by
    have e : g.T - BitVec.ofNat 64 frG = g.s0.sp - 1952#64 + BitVec.ofNat 64 (1888 - frG) := by
      unfold Run.T
      apply BitVec.eq_of_toNat_eq
      have := g.s0.sp.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have := memRegion_merge (g.s0.sp - 1952#64) _ (1888 - frG) frG e (by omega) (by omega)
    rwa [show 1888 - frG + frG = 1888 by omega] at this
  have hm1 := sat_sep_mono (Satisfies.of_eq hm
    (Q := memRegion (g.s0.sp - 1952#64) 1888 ∗ (((g.c + 248#64) ↦ₛ cb) ∗ ((g.c + 704#64) ↦ₛ g.ks) ∗
      ioPre g.io g.inp g.out x1 o1 ∗
      ioPre g.io (g.inp + BitVec.ofNat 64 res) (g.out + BitVec.ofNat 64 res) xr0 or0 ∗
      capRes g.pl g.cap ∗ g.D ∗ g.Sav (g.s0.regs.regs 23#5) (g.s0.regs.regs 24#5) ∗ g.Keep))
    (by ac_rfl)) hsplit
  refine call_internal (cpu := cpu) (g.cfg, false, g.c + 704#64, g.ks, g.key, g.iv, g.A, g.ct, g.io, x1, o1)
    hG h.env hsymG (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (memRegion (g.s0.sp - 1952#64) (1888 - frG) ∗
      ioPre g.io (g.inp + BitVec.ofNat 64 res) (g.out + BitVec.ofNat 64 res) xr0 or0 ∗
      capRes g.pl g.cap ∗ g.Sav (g.s0.regs.regs 23#5) (g.s0.regs.regs 24#5) ∗ g.Keep)
    hrun hTal hCL (fun sf hh => steps_cl' hh hCL) ?_ ?_
  · refine crypt_pre_w (D := roData g.pl) h.cfgc h.ks ?_ (by omega) ?_ (fun c => by cases c) hcb ?_ ?_ ?_ ?_ ?_ hrsG h.rd ?_
    · simp (config := { decide := true }) only [upd_apply, if_true, if_false, BitVec.toNat_ofNat]
      omega
    · show g.C.length + x1.length ≤ 2 ^ 36 - 32
      have := h.lim; omega
    · simpa (config := { decide := true }) only [upd_apply, if_true, if_false] using hR
    · simp (config := { decide := true }) only [upd_apply, if_true, if_false]; exact h.rc
    · exact h.rk
    · intro hn
      simp (config := { decide := true }) only [upd_apply, if_true, if_false, r1]
      exact Range_mono (h.rx (by omega)) (by omega)
    · intro hn
      simp (config := { decide := true }) only [upd_apply, if_true, if_false, r3]
      have := h.olen
      exact Range_mono (h.ro (by omega)) (by omega)
    · refine Satisfies.of_eq hm1 ?_
      simp (config := { decide := true }) only [upd_apply, if_true, if_false, r1, r3, Run.D]
      ac_rfl
  intro sf hret hpost
  obtain ⟨h0, cb1, hcb1, hR1, hV1, hm2⟩ := crypt_post hpost
  simp (config := { decide := true }) only [upd_apply, if_true, if_false, r1, r3] at hm2 hR1 hV1
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = g.C ++ cOf (encBit g.pm) (g.Y x1) x1 := ⟨_, rfl⟩
  have hY1 : ctrBytes g.key g.iv (g.ct.getD []).length x1 = g.Y x1 := rfl
  rw [hY1, show g.ct.getD [] = g.C from rfl, ← hC1] at hR1 hV1
  rw [hY1] at hm2
  have hC1l : C1.length = g.C.length + res := by
    rw [hC1, List.length_append]
    unfold cOf; split
    · rw [ctrBytes_length _ hk, hx1l]
    · rw [hx1l]
  have hC16 : C1.length % 16 = 0 := by omega
  have hview := hV1 hcfg hC16
  have hpc : sf.pc = g.pl.base + BitVec.ofNat 64 (E0 + 28) := by
    rw [hret.pc]; simp only [upd_same]
  refine Reach.congr (mkS_self sf).symm ?_
  rw [hpc, hret.sp]
  have q19 : sf.regs.regs 19#5 = g.c := by
    rw [hret.kept 19#5 (by decide) (by decide)]; simpa (config := { decide := true }) only [upd_apply, if_false] using r19
  have q20 : sf.regs.regs 20#5 = g.s0.regs.regs 2#5 := by
    rw [hret.kept 20#5 (by decide) (by decide)]; simpa (config := { decide := true }) only [upd_apply, if_false] using r20
  have q21 : sf.regs.regs 21#5 = g.out := by
    rw [hret.kept 21#5 (by decide) (by decide)]; simpa (config := { decide := true }) only [upd_apply, if_false] using r21
  have q22 : sf.regs.regs 22#5 = g.inp := by
    rw [hret.kept 22#5 (by decide) (by decide)]; simpa (config := { decide := true }) only [upd_apply, if_false] using r22
  have q23 : sf.regs.regs 23#5 = g.c + 248#64 := by
    rw [hret.kept 23#5 (by decide) (by decide)]; simpa (config := { decide := true }) only [upd_apply, if_false] using r23
  have q24 : sf.regs.regs 24#5 = BitVec.ofNat 64 res := by
    rw [hret.kept 24#5 (by decide) (by decide)]; simp (config := { decide := true }) only [upd_apply, if_true, if_false]
  have hHi1 : g.Hi sf.regs.regs := by
    intro k k1 k2
    rw [hret.kept k (by omega) (by omega)]
    have ne : ∀ j : BitVec 5, j.toNat < 25 ∨ 29 ≤ j.toNat → k ≠ j := by
      intro j hj e; subst e; omega
    simp only [upd_apply, if_neg (ne 30#5 (by decide)), if_neg (ne 24#5 (by decide)),
      if_neg (ne 3#5 (by decide)), if_neg (ne 0#5 (by decide)), if_neg (ne 2#5 (by decide))]
    exact hHi k k1 k2
  have hv1 : g.VK sf.vregs.regs := hv.ret hret.vkept
  have hCL1 := hret.code
  have hrun1 := hret.running
  generalize sf.regs.regs = r' at q19 q20 q21 q22 q23 q24 hHi1 h0 ⊢
  generalize sf.vregs.regs = v' at hv1 ⊢
  generalize sf.pstate = ps'
  generalize hm' : sf.mem = m1 at hm2 hCL1 ⊢
  clear hm1 hm hpost hret hpc hm'
  -- cbz w0 (not taken)
  refine Reach.mk hrun1 (f2 m1 hCL1 7 (E0 + 28) _ (.cbz .W32 true (.gpr 0#5) cbzOff) rfl
    (by omega) (by omega) hcbz) ?_
  rw [ex_cbnz32 _ _ _ _ _ _ _ _ _ (by decide) _ h0, pc4]
  -- the context, in pieces
  obtain ⟨_, vY, vA, vL, vX, vH, vG, vm, va, vK⟩ := hview
  obtain ⟨a0, ha0⟩ : ∃ a, a = cb1.take 16 := ⟨_, rfl⟩
  obtain ⟨sm, hsm⟩ : ∃ a, a = (cb1.drop 16).take 40 := ⟨_, rfl⟩
  obtain ⟨xi, hxi⟩ : ∃ a, a = (cb1.drop 64).take 16 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ a, a = (cb1.drop 80).take 16 := ⟨_, rfl⟩
  obtain ⟨ht, hht⟩ : ∃ a, a = (cb1.drop 96).take 192 := ⟨_, rfl⟩
  obtain ⟨wt, hwt⟩ : ∃ a, a = cb1.drop 288 := ⟨_, rfl⟩
  have la0 : a0.length = 16 := by rw [ha0, List.length_take]; omega
  have lsm : sm.length = 40 := by rw [hsm, List.length_take, List.length_drop]; omega
  have lxi : xi.length = 16 := by rw [hxi, List.length_take, List.length_drop]; omega
  have lu : u.length = 16 := by rw [hu, List.length_take, List.length_drop]; omega
  have lht : ht.length = 192 := by rw [hht, List.length_take, List.length_drop]; omega
  have lL : ((cb1.drop 56).take 8) = unpack64 (BitVec.ofNat 64 C1.length) := by
    refine uAt8_inj _ (by rw [List.length_take, List.length_drop]; omega) _ ?_
    rw [uAt_take_drop 8 cb1 56 8 (Nat.le_refl _), vL, BitVec.toNat_ofNat]
    have := h.lim; omega
  have hcbp : cb1 = pieces a0 sm (BitVec.ofNat 64 C1.length) xi (u ++ (ht ++ wt)) := by
    unfold pieces
    rw [← lL, ha0, hsm, hxi, hu, hht, hwt]
    have step : ∀ (n k : Nat), (cb1.drop n).take k ++ cb1.drop (n + k) = cb1.drop n := by
      intro n k
      rw [← List.drop_drop, List.take_append_drop]
    rw [step 96 192, step 80 16, step 64 16, step 56 8, step 16 40, List.take_append_drop]
  have vY' : a0 = bytesOfBlock (incN (1 + C1.length / 16) (preCounter g.key g.iv)) := by
    rw [ha0]; exact vY
  have vX' : xi = bytesOfBlock (ghashBytes (hashKey g.key) (zeroPad16 g.A ++ C1)) := by
    rw [hxi]; exact vX
  have vH' : ht = htable (hashKey g.key) := by rw [hht]; exact vH
  -- ldr x3, [x19, #0x280]
  have hrd1 : Readable m1 (g.c + 248#64) cb1 := readable_of_rw hm2
  have e280 : g.c + 0x280#64 = g.c + 248#64 + BitVec.ofNat 64 392 := by
    rw [BitVec.add_assoc]; rfl
  have c280 : m1.canRead (g.c + 0x280#64) 8 = true := by
    rw [e280]; exact canRead_slice hrd1 392 8 (by omega)
  have v280 : m1.read64 (g.c + 0x280#64) = g.c + 704#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [e280, read64_uAt hrd1 392 (by omega), vK]
  refine Reach.mk hrun1 (f2 m1 hCL1 8 (E0 + 28 + 4) _
    (.ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 19#5) 0x280#64)) rfl (by omega) (by omega) rfl)
    ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by rw [q19]; exact c280), q19, v280, pc4]
  refine Reach.mk hrun1 (f2 m1 hCL1 9 (E0 + 28 + 4 + 4) _
    (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 21#5) (.gpr 24#5) .LSL 0) rfl (by omega) (by omega) rfl)
    ?_
  rw [ex_add_shift0 _ _ _ (by decide) (by decide) (by decide), pc4]
  refine Reach.mk hrun1 (f2 m1 hCL1 10 (E0 + 28 + 4 + 4 + 4) _
    (.addSubShift .W64 .SUB (.gpr 2#5) (.gpr 20#5) (.gpr 24#5) .LSL 0) rfl (by omega) (by omega) rfl)
    ?_
  rw [ex_sub_shift0 _ _ _ (by decide) (by decide) (by decide), pc4]
  refine Reach.mk hrun1 (f2 m1 hCL1 11 (E0 + 28 + 4 + 4 + 4 + 4) _
    (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 22#5) (.gpr 24#5) .LSL 0) rfl (by omega) (by omega) rfl)
    ?_
  rw [ex_add_shift0 _ _ _ (by decide) (by decide) (by decide), pc4]
  refine Reach.mk hrun1 (f2 m1 hCL1 12 (E0 + 28 + 4 + 4 + 4 + 4 + 4) _
    (.logicalShift .W64 .ORR (.gpr 4#5) .xzr (.gpr 23#5) .LSL 0) rfl (by omega) (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun1 (f2 m1 hCL1 13 (E0 + 28 + 4 + 4 + 4 + 4 + 4 + 4) _
    (.addSubImm .W64 .ADD (.gpr 5#5) (.gpr 19#5) 0x138#12 false) rfl (by omega) (by omega) rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  have e138 : g.c + (0x138#12).zeroExtend 64 = g.c + 248#64 + 64#64 := by
    rw [BitVec.add_assoc]; rfl
  simp (config := { decide := true }) only [upd_apply, if_true, if_false, q19, q20, q21, q22, q23,
    q24, e138]
  -- the whole blocks
  obtain ⟨n, hn⟩ : ∃ n, n = 16 * (xr0.length / 16) := ⟨_, rfl⟩
  have hnle : n ≤ xr0.length := by omega
  obtain ⟨x2, x3, hx2, hx2l⟩ : ∃ x2 x3, xr0 = x2 ++ x3 ∧ x2.length = n :=
    ⟨xr0.take n, xr0.drop n, (List.take_append_drop _ _).symm, by rw [List.length_take]; omega⟩
  obtain ⟨o2, o3, ho2, ho2l⟩ : ∃ o2 o3, or0 = o2 ++ o3 ∧ o2.length = n :=
    ⟨or0.take n, or0.drop n, (List.take_append_drop _ _).symm, by
      rw [List.length_take, hor0]; omega⟩
  rw [hx2, ho2, ioPre_append g.io _ _ x2 x3 o2 o3 (by omega) n hx2l.symm, add_add_ofNat,
    add_add_ofNat] at hm2
  have hx3l : xr0.length = n + x3.length := by rw [hx2, List.length_append, hx2l]
  have e2 : (g.s0.regs.regs 2#5 - BitVec.ofNat 64 res).toNat = xr0.length := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, h.len]; omega
  refine bl_fn hP (off := E0 + 28 + 4 + 4 + 4 + 4 + 4 + 4 + 4) (i := i0 + 14)
    (by rw [show E0 + 28 + 4 + 4 + 4 + 4 + 4 + 4 + 4 = E0 + 56 by omega]; exact hblA) hsymA
    (by rw [wk 14 (by omega)]; rfl) (by omega) hrun1 hCL1 ?_
  have eT144 : g.T - BitVec.ofNat 64 144 = g.s0.sp - 1952#64 + BitVec.ofNat 64 1744 := by
    unfold Run.T; bv_omega
  have hsplitA : memRegion (g.s0.sp - 1952#64) 1888 ⊢
      memRegion (g.s0.sp - 1952#64) 1744 ∗ memRegion (g.T - BitVec.ofNat 64 144) 144 := by
    rw [eT144]; exact memRegion_split _ 1744 144 (by omega)
  have hmergeA : memRegion (g.s0.sp - 1952#64) 1744 ∗ memRegion (g.T - BitVec.ofNat 64 144) 144 ⊢
      memRegion (g.s0.sp - 1952#64) 1888 :=
    memRegion_merge _ _ 1744 144 eT144 (by omega) (by omega)
  have hm3 : m1 ⊨ memRegion (g.s0.sp - 1952#64) 1888 ∗ (((g.c + 248#64) ↦ₛ cb1) ∗
      ((g.c + 704#64) ↦ₛ g.ks) ∗ ioPost g.io g.inp g.out x1 (g.Y x1) ∗
      ioPre g.io (g.inp + BitVec.ofNat 64 res) (g.out + BitVec.ofNat 64 res) x2 o2 ∗
      ioPre g.io (g.inp + BitVec.ofNat 64 (res + n)) (g.out + BitVec.ofNat 64 (res + n)) x3 o3 ∗
      capRes g.pl g.cap ∗ g.D ∗ g.Sav (g.s0.regs.regs 23#5) (g.s0.regs.regs 24#5) ∗ g.Keep) := by
    have := sat_sep_mono (Satisfies.of_eq hm2
      (Q := (memRegion (g.s0.sp - 1952#64) (1888 - frG) ∗
        memRegion (g.T - BitVec.ofNat 64 frG) frG) ∗ (((g.c + 248#64) ↦ₛ cb1) ∗
        ((g.c + 704#64) ↦ₛ g.ks) ∗ ioPost g.io g.inp g.out x1 (g.Y x1) ∗
        ioPre g.io (g.inp + BitVec.ofNat 64 res) (g.out + BitVec.ofNat 64 res) x2 o2 ∗
        ioPre g.io (g.inp + BitVec.ofNat 64 (res + n)) (g.out + BitVec.ofNat 64 (res + n)) x3 o3 ∗
        capRes g.pl g.cap ∗ g.D ∗ g.Sav (g.s0.regs.regs 23#5) (g.s0.regs.regs 24#5) ∗ g.Keep))
      (by simp only [Run.D]; ac_rfl)) hmerge
    exact this
  have hm4 := sat_sep_mono hm3 hsplitA
  have hcbp2 : cb1 = pieces a0 sm (BitVec.ofNat 64 C1.length) xi (u ++ (ht ++ wt)) := hcbp
  rw [show ((g.c + 248#64) ↦ₛ cb1) = ((g.c + 248#64) ↦ₛ
      pieces a0 sm (BitVec.ofNat 64 C1.length) xi (u ++ (ht ++ wt))) by rw [← hcbp2],
    pieces_mem _ _ _ _ _ _ _ _ la0 lsm lxi lu lht] at hm4
  obtain ⟨y2, hy2⟩ : ∃ y, y = gctr g.key (blockOfBytes a0) x2 := ⟨_, rfl⟩
  have hbulk : BulkOk 0 (g.io, false, false, g.key, g.ks, x2, o2, xi, hashKey g.key, a0) := by
    refine ⟨hks8, Or.inl rfl, ?_, ?_, by omega, lxi, la0⟩
    · omega
    · have := h.lim; omega
  have eT1 : g.T - BitVec.ofNat 64 144 = g.s0.sp - 1952#64 + BitVec.ofNat 64 1744 := eT144
  have hr144 : UserSpace.Range (g.T - BitVec.ofNat 64 144) 144 := by
    rw [eT1]; exact Range_add_ofNat h.rs (by omega)
  have hhtl : (htable (hashKey g.key)).length = 192 := by
    simp [htable, leBytes_length]; decide
  have hrxi : UserSpace.Range (g.c + 312#64) 16 := by
    have e : g.c + 248#64 + BitVec.ofNat 64 64 = g.c + 312#64 := by bv_omega
    rw [← e]; exact Range_add_ofNat h.rc (by omega)
  have hrht : UserSpace.Range (g.c + 344#64) 192 := by
    have e : g.c + 248#64 + BitVec.ofNat 64 96 = g.c + 344#64 := by bv_omega
    rw [← e]; exact Range_add_ofNat h.rc (by omega)
  refine call_internal (cpu := cpu) ((g.io, false, false, g.key, g.ks, x2, o2, xi, hashKey g.key, a0), g.cap) hA
    h.env hsymA (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (memRegion (g.s0.sp - 1952#64) 1744 ∗ ((g.c + 248#64 + 16#64) ↦ₛ sm) ∗
      ((g.c + 248#64 + 56#64) ↦₆₄ BitVec.ofNat 64 C1.length) ∗ ((g.c + 248#64 + 80#64) ↦ₛ u) ∗
      ((g.c + 248#64 + 288#64) ↦ₛ wt) ∗ ioPost g.io g.inp g.out x1 (g.Y x1) ∗
      ioPre g.io (g.inp + BitVec.ofNat 64 (res + n)) (g.out + BitVec.ofNat 64 (res + n)) x3 o3 ∗
      g.Sav (g.s0.regs.regs 23#5) (g.s0.regs.regs 24#5) ∗ g.Keep) hrun1 hTal hCL1
    (fun sf hh => steps_cl' hh hCL1) ?_ ?_
  · have hrx2 : 0 < x2.length → UserSpace.Range (g.inp + BitVec.ofNat 64 res) x2.length := fun hn =>
      Range_add_ofNat (h.rx (by have := h.len; omega)) (o := res) (k := x2.length) (by have := h.len; omega)
    have hro2 : 0 < o2.length → UserSpace.Range (g.out + BitVec.ofNat 64 res) o2.length := fun hn =>
      Range_add_ofNat (h.ro (by have := h.olen; omega)) (o := res) (k := o2.length) (by have := h.olen; omega)
    have hnw2 : NoSignedWrap (g.inp + BitVec.ofNat 64 res) x2.length :=
      noSignedWrap_sub h.nw (by omega)
    have hlen2 : x2.length = 16 * ((g.s0.regs.regs 2#5 - BitVec.ofNat 64 res).toNat / 16) := by
      rw [e2]; omega
    refine within_pre ?_ ?_
    · simp (config := { decide := true }) only [armv8GcmSpec, bulkMem,
        State.readReg64, sepConj_assoc, mkS, RegFile.read, Reg.x0, Reg.x1, Reg.x3, Reg.x4,
        Reg.x5, upd_apply, if_true, if_false, q21, q22, q23, stackFrame, bytesIn,
        Bool.false_eq_true, Run.D, BitVec.add_assoc, BitVec.reduceAdd, ← vH']
      refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_ioPre _ _ _ _ _ hrx2 hro2) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
        (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
        (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) (Bnd_sep ?_ (Bnd_sep (Bnd_memRegion' _ _ fun _ => ?_) h.rd)))))))
      · rw [lxi]; exact hrxi
      · rw [lht]; exact hrht
      · rw [la0]; exact Range_mono h.rc (by omega)
      · rw [keyOk_ks_len h.ks]; exact h.rk
      · unfold capRes; exact Bnd_bytesRO _ _ (by rw [leBytes_length]; exact h.rcap)
      · exact hr144
    · simp (config := { decide := true }) only [armv8GcmSpec, bulkMem,
        State.readReg64, sepConj_assoc]
      rw [sat_pure_sep]
      refine ⟨⟨hnw2, hbulk, hlen2, h.cap, hbase, haes, hpmull⟩, ?_⟩
      refine Satisfies.of_eq hm4 ?_
      simp (config := { decide := true }) only [mkS, RegFile.read, Reg.x0, Reg.x1, Reg.x3, Reg.x4,
        Reg.x5, upd_apply, if_true, if_false, q21, q22, q23, stackFrame, bytesIn, Bool.false_eq_true,
        Run.D, BitVec.add_assoc, BitVec.reduceAdd, ← vH']
      ac_rfl
  intro sa hret2 hpost2
  have hxil : (ghashFrom (hashKey g.key) xi (cOf (encBit g.pm) y2 x2)).length = 16 :=
    bytesOfBlock_length _
  obtain ⟨a0', ha0'⟩ : ∃ a, a = bytesOfBlock (incN (x2.length / 16) (blockOfBytes a0)) := ⟨_, rfl⟩
  obtain ⟨xi', hxi'⟩ : ∃ a, a = ghashFrom (hashKey g.key) xi (cOf (encBit g.pm) y2 x2) := ⟨_, rfl⟩
  have la0' : a0'.length = 16 := by rw [ha0']; exact bytesOfBlock_length _
  have lxi' : xi'.length = 16 := by rw [hxi']; exact bytesOfBlock_length _
  have hpost3 : (sa.readReg64 .x0).toNat = x2.length ∧ (sa.mem ⊨
      ioPost g.io (g.inp + BitVec.ofNat 64 res) (g.out + BitVec.ofNat 64 res) x2 y2 ∗
      ((g.c + 312#64) ↦ₛ xi') ∗ ((g.c + 344#64) ↦ₛ ht) ∗ ((g.c + 248#64) ↦ₛ a0') ∗
      ((g.c + 704#64) ↦ₛ g.ks) ∗ capRes g.pl g.cap ∗ memRegion (g.T - 144#64) 144 ∗ g.D ∗
      (memRegion (g.s0.sp - 1952#64) 1744 ∗ ((g.c + 264#64) ↦ₛ sm) ∗
      ((g.c + 304#64) ↦₆₄ BitVec.ofNat 64 C1.length) ∗ ((g.c + 328#64) ↦ₛ u) ∗
      ((g.c + 536#64) ↦ₛ wt) ∗ ioPost g.io g.inp g.out x1 (g.Y x1) ∗
      ioPre g.io (g.inp + BitVec.ofNat 64 (res + n)) (g.out + BitVec.ofNat 64 (res + n)) x3 o3 ∗
      g.Sav (g.s0.regs.regs 23#5) (g.s0.regs.regs 24#5) ∗ g.Keep)) := by
    simp (config := { decide := true }) only [armv8GcmSpec, bulkMemPost,
      State.readReg64, sepConj_assoc] at hpost2
    rw [sat_pure_sep] at hpost2
    refine ⟨hpost2.1, ?_⟩
    refine Satisfies.of_eq hpost2.2 ?_
    simp (config := { decide := true }) only [mkS, RegFile.read, Reg.x0, Reg.x1, Reg.x3, Reg.x4,
      Reg.x5, upd_apply, if_true, if_false, q21, q22, q23, stackFrame, bytesIn, Bool.false_eq_true,
      Run.D, BitVec.add_assoc, BitVec.reduceAdd, ← vH', ← hy2, ← ha0', cOf, ← hxi']
    simp only [cOf] at hxi'
    rw [← hxi']
  obtain ⟨hx0, hm5⟩ := hpost3
  have hy2' : y2 = ctrBytes g.key g.iv C1.length x2 := by
    rw [hy2, vY', blockOfBytes_bytesOfBlock, gctr_incN g.key hk g.iv _ hC16]
  have hpc2 : sa.pc = g.pl.base + BitVec.ofNat 64 (E0 + 60) := by
    rw [hret2.pc]; simp only [upd_same]
  refine Reach.congr (mkS_self sa).symm ?_
  rw [hpc2, hret2.sp]
  have kk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 25 → _ := fun j a b =>
    hret2.kept j a (by omega)
  have p19 : sa.regs.regs 19#5 = g.c := by
    rw [kk 19#5 (by decide) (by decide)]; simpa (config := { decide := true }) only [upd_apply, if_false] using q19
  have p20 : sa.regs.regs 20#5 = g.s0.regs.regs 2#5 := by
    rw [kk 20#5 (by decide) (by decide)]; simpa (config := { decide := true }) only [upd_apply, if_false] using q20
  have p21 : sa.regs.regs 21#5 = g.out := by
    rw [kk 21#5 (by decide) (by decide)]; simpa (config := { decide := true }) only [upd_apply, if_false] using q21
  have p22 : sa.regs.regs 22#5 = g.inp := by
    rw [kk 22#5 (by decide) (by decide)]; simpa (config := { decide := true }) only [upd_apply, if_false] using q22
  have p23 : sa.regs.regs 23#5 = g.c + 248#64 := by
    rw [kk 23#5 (by decide) (by decide)]; simpa (config := { decide := true }) only [upd_apply, if_false] using q23
  have p24 : sa.regs.regs 24#5 = BitVec.ofNat 64 res := by
    rw [kk 24#5 (by decide) (by decide)]; simpa (config := { decide := true }) only [upd_apply, if_false] using q24
  have p0 : sa.regs.regs 0#5 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    have : (sa.regs.regs 0#5).toNat = x2.length := hx0
    rw [this, BitVec.toNat_ofNat]; omega
  have hHi2 : g.Hi sa.regs.regs := by
    intro k k1 k2
    rw [hret2.kept k (by omega) (by omega)]
    have ne : ∀ j : BitVec 5, j.toNat < 25 ∨ 29 ≤ j.toNat → k ≠ j := by
      intro j hj e; subst e; omega
    simp only [upd_apply, if_neg (ne 30#5 (by decide)), if_neg (ne 5#5 (by decide)),
      if_neg (ne 4#5 (by decide)), if_neg (ne 0#5 (by decide)), if_neg (ne 2#5 (by decide)),
      if_neg (ne 1#5 (by decide)), if_neg (ne 3#5 (by decide))]
    exact hHi1 k k1 k2
  have hv2 : g.VK sa.vregs.regs := hv1.ret hret2.vkept
  have hCL2 := hret2.code
  have hrun2 := hret2.running
  generalize sa.regs.regs = r2 at p19 p20 p21 p22 p23 p24 p0 hHi2 ⊢
  generalize sa.vregs.regs = v2 at hv2 ⊢
  generalize sa.pstate = ps2
  generalize hm'' : sa.mem = m2 at hm5 hCL2 ⊢
  clear hm3 hm4 hret2 hpost2 hpc2 hm'' kk
  -- add x24, x24, x0
  refine Reach.mk hrun2 (f3 m2 hCL2 15 (E0 + 60) _
    (.addSubShift .W64 .ADD (.gpr 24#5) (.gpr 24#5) (.gpr 0#5) .LSL 0) rfl (by omega) (by omega) rfl)
    ?_
  rw [ex_add_shift0 _ _ _ (by decide) (by decide) (by decide), pc4]
  have ek : BitVec.ofNat 64 res + BitVec.ofNat 64 n = BitVec.ofNat 64 (res + n) := by
    rw [BitVec.ofNat_add]
  have e130 : g.c + 0x130#64 = g.c + 304#64 := rfl
  have c130 := sat64_read (a := g.c + 304#64) (v := BitVec.ofNat 64 C1.length) (m := m2)
    (F := ((g.c + 248#64) ↦ₛ a0') ∗ ioPost g.io (g.inp + BitVec.ofNat 64 res)
      (g.out + BitVec.ofNat 64 res) x2 y2 ∗ ((g.c + 312#64) ↦ₛ xi') ∗ ((g.c + 344#64) ↦ₛ ht) ∗
      ((g.c + 704#64) ↦ₛ g.ks) ∗ capRes g.pl g.cap ∗ memRegion (g.T - 144#64) 144 ∗ g.D ∗
      memRegion (g.s0.sp - 1952#64) 1744 ∗ ((g.c + 264#64) ↦ₛ sm) ∗ ((g.c + 328#64) ↦ₛ u) ∗
      ((g.c + 536#64) ↦ₛ wt) ∗ ioPost g.io g.inp g.out x1 (g.Y x1) ∗
      ioPre g.io (g.inp + BitVec.ofNat 64 (res + n)) (g.out + BitVec.ofNat 64 (res + n)) x3 o3 ∗
      g.Sav (g.s0.regs.regs 23#5) (g.s0.regs.regs 24#5) ∗ g.Keep)
    (Satisfies.of_eq hm5 (by ac_rfl))
  refine Reach.mk hrun2 (f3 m2 hCL2 16 (E0 + 60 + 4) _
    (.ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 19#5) 0x130#64)) rfl (by omega) (by omega) rfl)
    ?_
  simp (config := { decide := true }) only [upd_apply, if_true, if_false, p24, p0, ek]
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, p19, e130]; exact c130.2.1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, p19, e130, c130.1]
  refine Reach.mk hrun2 (f3 m2 hCL2 17 (E0 + 60 + 4 + 4) _
    (.addSubShift .W64 .ADD (.gpr 22#5) (.gpr 22#5) (.gpr 24#5) .LSL 0) rfl (by omega) (by omega)
    rfl) ?_
  rw [ex_add_shift0 _ _ _ (by decide) (by decide) (by decide), pc4]
  have e2b8 : g.c + 0x2b8#64 = g.c + 696#64 := rfl
  have c2b8 := sat64_read (a := g.c + 696#64) (v := g.q) (m := m2)
    (F := ((g.c + 304#64) ↦₆₄ BitVec.ofNat 64 C1.length) ∗ ((g.c + 248#64) ↦ₛ a0') ∗
      ioPost g.io (g.inp + BitVec.ofNat 64 res)
      (g.out + BitVec.ofNat 64 res) x2 y2 ∗ ((g.c + 312#64) ↦ₛ xi') ∗ ((g.c + 344#64) ↦ₛ ht) ∗
      ((g.c + 704#64) ↦ₛ g.ks) ∗ capRes g.pl g.cap ∗ memRegion (g.T - 144#64) 144 ∗ g.D ∗
      memRegion (g.s0.sp - 1952#64) 1744 ∗ ((g.c + 264#64) ↦ₛ sm) ∗ ((g.c + 328#64) ↦ₛ u) ∗
      ((g.c + 536#64) ↦ₛ wt) ∗ ioPost g.io g.inp g.out x1 (g.Y x1) ∗
      ioPre g.io (g.inp + BitVec.ofNat 64 (res + n)) (g.out + BitVec.ofNat 64 (res + n)) x3 o3 ∗
      g.Sav (g.s0.regs.regs 23#5) (g.s0.regs.regs 24#5) ∗ (g.c ↦ₛ g.pm) ∗
      ((g.c + 948#64) ↦ₛ g.rest) ∗ g.R)
    (Satisfies.of_eq hm5 (by unfold Run.Keep; ac_rfl))
  refine Reach.mk hrun2 (f3 m2 hCL2 18 (E0 + 60 + 4 + 4 + 4) _
    (.ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 19#5) 0x2b8#64)) rfl (by omega) (by omega) rfl)
    ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, p19, e2b8]; exact c2b8.2.1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, p19, e2b8, c2b8.1]
  refine Reach.mk hrun2 (f3 m2 hCL2 19 (E0 + 60 + 4 + 4 + 4 + 4) _
    (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 0#5) .LSL 0) rfl (by omega) (by omega) rfl)
    ?_
  rw [ex_add_shift0 _ _ _ (by decide) (by decide) (by decide), pc4]
  refine Reach.mk hrun2 (f3 m2 hCL2 20 (E0 + 60 + 4 + 4 + 4 + 4 + 4) _
    (.addSubShift .W64 .ADD (.gpr 21#5) (.gpr 21#5) (.gpr 24#5) .LSL 0) rfl (by omega) (by omega)
    rfl) ?_
  rw [ex_add_shift0 _ _ _ (by decide) (by decide) (by decide), pc4]
  refine Reach.mk hrun2 (f3 m2 hCL2 21 (E0 + 60 + 4 + 4 + 4 + 4 + 4 + 4) _
    (.addSubShift .W64 .SUB (.gpr 20#5) (.gpr 20#5) (.gpr 24#5) .LSL 0) rfl (by omega) (by omega)
    rfl) ?_
  rw [ex_sub_shift0 _ _ _ (by decide) (by decide) (by decide), pc4]
  have eL : BitVec.ofNat 64 C1.length + BitVec.ofNat 64 n = BitVec.ofNat 64 (C1.length + n) := by
    rw [BitVec.ofNat_add]
  simp (config := { decide := true }) only [upd_apply, if_true, if_false, p0, p20, p21, p22, p24,
    ek, eL]
  have w130 := sat64_write (a := g.c + 304#64) (v := BitVec.ofNat 64 C1.length) (m := m2)
    (Satisfies.of_eq hm5 (Q := ((g.c + 304#64) ↦₆₄ BitVec.ofNat 64 C1.length) ∗
      (((g.c + 248#64) ↦ₛ a0') ∗ ioPost g.io (g.inp + BitVec.ofNat 64 res)
      (g.out + BitVec.ofNat 64 res) x2 y2 ∗ ((g.c + 312#64) ↦ₛ xi') ∗ ((g.c + 344#64) ↦ₛ ht) ∗
      ((g.c + 704#64) ↦ₛ g.ks) ∗ capRes g.pl g.cap ∗ memRegion (g.T - 144#64) 144 ∗ g.D ∗
      memRegion (g.s0.sp - 1952#64) 1744 ∗ ((g.c + 264#64) ↦ₛ sm) ∗ ((g.c + 328#64) ↦ₛ u) ∗
      ((g.c + 536#64) ↦ₛ wt) ∗ ioPost g.io g.inp g.out x1 (g.Y x1) ∗
      ioPre g.io (g.inp + BitVec.ofNat 64 (res + n)) (g.out + BitVec.ofNat 64 (res + n)) x3 o3 ∗
      g.Sav (g.s0.regs.regs 23#5) (g.s0.regs.regs 24#5) ∗ g.Keep)) (by ac_rfl))
    (BitVec.ofNat 64 (C1.length + n))
  refine Reach.mkC hrun2 hCL2 (f3 m2 hCL2 22 (E0 + 60 + 4 + 4 + 4 + 4 + 4 + 4 + 4) _
    (.str .X64 (.gpr 1#5) (.Offset (.gpr 19#5) 0x130#64)) rfl (by omega) (by omega) rfl) ?_
  intro hCL3
  rw [ex_str64_gpr _ _ (by decide) (by decide) _ (by
    simp only [upd_apply, reduceIte, BitVec.reduceEq, p19, e130]; exact c130.2.2), pc4] at hCL3 ⊢
  simp only [upd_apply, reduceIte, BitVec.reduceEq, p19, e130, mkS_mem] at hCL3 ⊢
  refine Reach.mk hrun2 (f3 _ hCL3 23 (E0 + 60 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) _ (.b bOff) rfl
    (by omega) (by omega) hb) ?_
  have eb : g.pl.base + BitVec.ofNat 64 (E0 + 60 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) + bOff =
      g.pl.base + BitVec.ofNat 64 T0 := by
    rw [show E0 + 60 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 = E0 + 92 by omega, BitVec.add_assoc, hT]
  rw [ex_b, eb]
  -- the context after the bulk call
  obtain ⟨c2, hc2⟩ : ∃ c, c = cOf (encBit g.pm) y2 x2 := ⟨_, rfl⟩
  have hy2l : y2.length = x2.length := by rw [hy2', ctrBytes_length _ hk]
  have hc2l : c2.length = n := by rw [hc2]; unfold cOf; split <;> omega
  obtain ⟨cb3, hcb3⟩ : ∃ c, c = pieces a0' sm (BitVec.ofNat 64 (C1.length + n)) xi'
      (u ++ (ht ++ wt)) := ⟨_, rfl⟩
  have lwt : wt.length = 160 := by rw [hwt, List.length_drop]; omega
  have hcb3l : cb3.length = 448 := by
    rw [hcb3]; unfold pieces
    simp only [List.length_append, la0', lsm, unpack64_length, lxi', lu, lht, lwt]
  have agree : ∀ i, 16 ≤ i → (i < 56 ∨ 80 ≤ i) → cb3.getD i 0 = cb1.getD i 0 := by
    intro i hi hr
    rw [hcb3, hcbp]
    unfold pieces
    simp only [List.getD_eq_getElem?_getD]
    congr 1
    rcases hr with hr | hr
    · have k1 : ∀ p q : List (BitVec 8), p.length = 16 → (p ++ (sm ++ q))[i]? = sm[i - 16]? := by
        intro p q hp
        rw [List.getElem?_append_right (by omega), hp, List.getElem?_append_left (by omega)]
      rw [k1 _ _ la0', k1 _ _ la0]
    · have k2 : ∀ (p : List (BitVec 8)) (L : BitVec 64) (y t : List (BitVec 8)), p.length = 16 →
          y.length = 16 → (p ++ (sm ++ (unpack64 L ++ (y ++ t))))[i]? = t[i - 80]? := by
        intro p L y t hp hy
        have e : p ++ (sm ++ (unpack64 L ++ (y ++ t))) = (p ++ sm ++ unpack64 L ++ y) ++ t := by
          simp only [List.append_assoc]
        have l : (p ++ sm ++ unpack64 L ++ y).length = 80 := by
          simp only [List.length_append, hp, lsm, unpack64_length, hy]
        rw [e, List.getElem?_append_right (by omega), l]
      rw [k2 _ _ _ _ la0' lxi', k2 _ _ _ _ la0 lxi]
  have cong : ∀ k off, 16 ≤ off → (off + k ≤ 56 ∨ 80 ≤ off) → uAt k cb3 off = uAt k cb1 off :=
    fun k off h1 h2 => uAt_congr k cb3 cb1 off fun i hi => agree (off + i) (by omega) (by omega)
  have t16 : cb3.take 16 = a0' := by rw [hcb3]; exact List.take_left' la0'
  have t56 : uAt 8 cb3 56 = C1.length + n := by
    have e : cb3 = (a0' ++ sm) ++ (unpack64 (BitVec.ofNat 64 (C1.length + n)) ++
        (xi' ++ (u ++ (ht ++ wt)))) := by
      rw [hcb3]; unfold pieces; simp only [List.append_assoc]
    rw [← uAt_take_drop 8 cb3 56 8 (Nat.le_refl _), e,
      List.drop_left' (by rw [List.length_append, la0', lsm]),
      List.take_left' (unpack64_length _), uAt8_unpack, BitVec.toNat_ofNat]
    have := h.lim; omega
  have t64 : (cb3.drop 64).take 16 = xi' := by
    have e : cb3 = (a0' ++ sm ++ unpack64 (BitVec.ofNat 64 (C1.length + n))) ++
        (xi' ++ (u ++ (ht ++ wt))) := by
      rw [hcb3]; unfold pieces; simp only [List.append_assoc]
    rw [e, List.drop_left' (by simp only [List.length_append, la0', lsm, unpack64_length]),
      List.take_left' lxi']
  have t96 : (cb3.drop 96).take 192 = ht := by
    have e : cb3 = (a0' ++ sm ++ unpack64 (BitVec.ofNat 64 (C1.length + n)) ++ xi' ++ u) ++
        (ht ++ wt) := by
      rw [hcb3]; unfold pieces; simp only [List.append_assoc]
    rw [e, List.drop_left' (by simp only [List.length_append, la0', lsm, unpack64_length, lxi', lu]),
      List.take_left' lht]
  have hlen2 : (C1 ++ c2).length = C1.length + n := by rw [List.length_append, hc2l]
  have hview3 : GcmView g.pl (g.c + 704#64) cb3 g.key g.iv g.A (C1 ++ c2) := by
    refine ⟨by rw [hlen2]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [t16, ha0', vY', blockOfBytes_bytesOfBlock, incN_add, hlen2]
      congr 2; omega
    · rw [cong 8 48 (by omega) (by omega)]; exact vA
    · rw [t56, hlen2]
    · rw [t64, hxi', ← hc2, vX', ghashFrom_ghashBytes, List.append_assoc]
      have := zeroPad16_length g.A
      rw [List.length_append]; omega
    · rw [t96]; exact vH'
    · rw [cong 8 360 (by omega) (by omega)]; exact vG
    · rw [cong 4 376 (by omega) (by omega)]; exact vm
    · rw [cong 4 380 (by omega) (by omega)]; exact va
    · rw [cong 8 392 (by omega) (by omega)]; exact vK
  have hR3 : g.Rep g.cfg g.pl (g.c + 248#64) (g.c + 704#64) cb3 ⟨g.key, some g.iv, g.A, some (C1 ++ c2)⟩ :=
    by
      rw [hcfg]
      exact hVS g.pl (g.c + 248#64) (g.c + 704#64) cb1 cb3 g.key g.iv g.A C1 c2 hcb1 hcb3l
        (by rw [← hcfg]; exact hR1) (hV1 hcfg hC16) hview3 agree
  have hxdl : (x1 ++ x2).length = res + n := by rw [List.length_append, hx1l, hx2l]
  refine hk' sa _ _ _ _ ⟨hrun2, ?_, hv2, hCL3, ?_, ?_, hqok, x1 ++ x2, x3, o1 ++ o2, o3, cb3,
    some (C1 ++ c2), ?_, ?_, ?_, hcb3l, ?_, hR3, ?_, ?_, ?_, ?_⟩
  · intro k k1 k2
    have ne : ∀ j : BitVec 5, j.toNat < 25 ∨ 29 ≤ j.toNat → k ≠ j := by
      intro j hj e; subst e; omega
    simp only [upd_apply, if_neg (ne 24#5 (by decide)), if_neg (ne 1#5 (by decide)),
      if_neg (ne 22#5 (by decide)), if_neg (ne 4#5 (by decide)), if_neg (ne 21#5 (by decide)),
      if_neg (ne 20#5 (by decide))]
    exact hHi2 k k1 k2
  · simp only [upd_apply, reduceIte, BitVec.reduceEq]
  · simp only [upd_apply, reduceIte, BitVec.reduceEq, p23]
  · rw [hx1, hx2, List.append_assoc]
  · rw [ho1, ho2, List.append_assoc]
  · rw [List.length_append, List.length_append, ho1l, ho2l, hx1l, hx2l]
  · show C1 ++ c2 = g.C ++ cOf (encBit g.pm) (g.Y (x1 ++ x2)) (x1 ++ x2)
    have e : g.Y (x1 ++ x2) = g.Y x1 ++ y2 := by
      show ctrBytes g.key g.iv g.C.length (x1 ++ x2) = _
      rw [ctrBytes_append _ hk, hy2', hC1l, hx1l]
    rw [e, hc2, hC1]
    unfold cOf
    cases encBit g.pm <;> simp only [Bool.false_eq_true, if_false, if_true, List.append_assoc]
  · simp only [upd_apply, reduceIte, BitVec.reduceEq]
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, h.len]
    omega
  · simp only [upd_apply, reduceIte, BitVec.reduceEq, hxdl]
  · simp only [upd_apply, reduceIte, BitVec.reduceEq, hxdl]
  · unfold Run.Mem
    have e : ioPost g.io g.inp g.out (x1 ++ x2) (g.Y (x1 ++ x2)) =
        ioPost g.io g.inp g.out x1 (g.Y x1) ∗ ioPost g.io (g.inp + BitVec.ofNat 64 res)
          (g.out + BitVec.ofNat 64 res) x2 y2 := by
      have e' : g.Y (x1 ++ x2) = g.Y x1 ++ y2 := by
        show ctrBytes g.key g.iv g.C.length (x1 ++ x2) = _
        rw [ctrBytes_append _ hk, hy2', hC1l, hx1l]
      rw [e']
      exact ioPost_append _ _ _ _ _ _ _ (ctrBytes_length _ hk _ _ _) _ hx1l.symm
    rw [e, hxdl, hcb3, pieces_mem _ _ _ _ _ _ _ _ la0' lsm lxi' lu lht]
    have hm6 := sat_sep_mono (Satisfies.of_eq w130
      (Q := (memRegion (g.s0.sp - 1952#64) 1744 ∗ memRegion (g.T - 144#64) 144) ∗
        (((g.c + 304#64) ↦₆₄ BitVec.ofNat 64 (C1.length + n)) ∗ ((g.c + 248#64) ↦ₛ a0') ∗
        ioPost g.io (g.inp + BitVec.ofNat 64 res) (g.out + BitVec.ofNat 64 res) x2 y2 ∗
        ((g.c + 312#64) ↦ₛ xi') ∗ ((g.c + 344#64) ↦ₛ ht) ∗ ((g.c + 704#64) ↦ₛ g.ks) ∗
        capRes g.pl g.cap ∗ g.D ∗ ((g.c + 264#64) ↦ₛ sm) ∗ ((g.c + 328#64) ↦ₛ u) ∗
        ((g.c + 536#64) ↦ₛ wt) ∗ ioPost g.io g.inp g.out x1 (g.Y x1) ∗
        ioPre g.io (g.inp + BitVec.ofNat 64 (res + n)) (g.out + BitVec.ofNat 64 (res + n)) x3 o3 ∗
        g.Sav (g.s0.regs.regs 23#5) (g.s0.regs.regs 24#5) ∗ g.Keep)) (by ac_rfl)) hmergeA
    refine Satisfies.of_eq hm6 ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl

/-! ## The dispatch of one direction -/
end AesGcmAllProvUpd

end
end

section
section
/-! # The dispatch of `generic_aes_gcm_cipher_update` and its short paths -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmAllProvUpd

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep provUpdateSpec provRepOf provEng ProvRep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmAll128.B AesGcmDebian.Sp80038D

theorem nr12 : noRel 65888 12 = true := by unfold noRel; decide +kernel
theorem nr13 : noRel 65904 12 = true := by unfold noRel; decide +kernel
theorem nr14 : noRel 65916 12 = true := by unfold noRel; decide +kernel
theorem nr15 : noRel 65932 12 = true := by unfold noRel; decide +kernel

theorem ls_cmp (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  have h := hi_cmp x y
  simp only [ConditionHolds] at h ⊢
  rw [h, ← decide_not]
  exact decide_eq_decide.mpr (by omega)

theorem sym_enc : lookup "CRYPTO_gcm128_encrypt" opensslDebianAesGcmAllText.symbols = some 59840 := by
  decide +kernel
theorem sym_dec : lookup "CRYPTO_gcm128_decrypt" opensslDebianAesGcmAllText.symbols = some 60804 := by
  decide +kernel
theorem sym_encC :
    lookup "CRYPTO_gcm128_encrypt_ctr32" opensslDebianAesGcmAllText.symbols = some 61796 := by
  decide +kernel
theorem sym_decC :
    lookup "CRYPTO_gcm128_decrypt_ctr32" opensslDebianAesGcmAllText.symbols = some 62540 := by
  decide +kernel
theorem sym_aenc : lookup "armv8_aes_gcm_encrypt" opensslDebianAesGcmAllText.symbols = some 64292 := by
  decide +kernel
theorem sym_adec : lookup "armv8_aes_gcm_decrypt" opensslDebianAesGcmAllText.symbols = some 64812 := by
  decide +kernel
theorem sym_c1 : lookup "aes_v8_ctr32_encrypt_blocks" opensslDebianAesGcmAllText.symbols = some 7872 := by
  decide +kernel
theorem sym_c2 : lookup "aes_v8_ctr32_encrypt_blocks_unroll12_eor3"
    opensslDebianAesGcmAllText.symbols = some 5248 := by decide +kernel
theorem sym_gh : lookup "gcm_ghash_v8" opensslDebianAesGcmAllText.symbols = some 14368 := by
  decide +kernel
theorem mem_of_lookup' {name : String} {o : Nat}
    (h : lookup name opensslDebianAesGcmAllText.symbols = some o) :
    name ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst := by
  unfold lookup at h
  obtain ⟨a, ha, _⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.mem_of_find?_eq_some ha
  have h2 := List.find?_some ha
  simp only [beq_iff_eq] at h2
  exact List.mem_map.mpr ⟨a, h1, h2⟩

/-- Nothing done yet: the state before the arguments of the last call, for the whole input. -/
theorem atTail_start (g : Run) (h : Hyp g) (sb : State) (r : BitVec 5 → BitVec 64) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running) (hHi : g.Hi r) (hv : g.VK v)
    (hCL : (P g.pl g.ex).CodeLoaded m) (cb : List (BitVec 8)) (hcb : cb.length = 448)
    (hR : g.Rep g.cfg g.pl (g.c + 248#64) (g.c + 704#64) cb ⟨g.key, some g.iv, g.A, g.ct⟩)
    (hqok : CtrFnOk g.cpu g.pl g.cfg.impl g.q)
    (r4 : r 4#5 = g.q) (r20 : r 20#5 = g.s0.regs.regs 2#5) (r21 : r 21#5 = g.out)
    (r22 : r 22#5 = g.inp) (r23 : r 23#5 = g.c + 248#64)
    (hm : g.Mem m cb (ioPre g.io g.inp g.out g.x g.o) (g.s0.regs.regs 23#5)
      (g.s0.regs.regs 24#5)) : AtTail g sb r m v := by
  have hk := keyOk_exp h.ks
  have hY : g.Y [] = [] := List.eq_nil_of_length_eq_zero (ctrBytes_length _ hk _ _ _)
  refine ⟨hrun, hHi, hv, hCL, r4, r23, hqok, [], g.x, [], g.o, cb, g.ct, rfl, rfl, rfl, hcb, ?_, hR,
    ?_, ?_, ?_, ?_⟩
  · rw [hY]; unfold cOf; simp
  · rw [r20]; exact h.len
  · simp [r21]
  · simp [r22]
  · rw [hY, ioPost_nil, emp_sepConj]
    simpa only [List.length_nil, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hm

/-- `add x23, x19, #0xf8` and then the last call, for the whole input. -/
theorem to_tail (g : Run) (h : Hyp g) (Ts T0 iTs : Nat) {F4 n4 : Nat} (s4 : noRel F4 n4 = true)
    (h4 : F4 ≤ Ts ∧ Ts + 4 ≤ F4 + n4) (hTsW : W[iTs]? = some 0x9103e277#32)
    (hTsi : Ts = 65344 + 4 * iTs) (hTsb : Ts + 4 ≤ 79792) (hTsT : Ts + 4 = T0)
    (hqok : CtrFnOk g.cpu g.pl g.cfg.impl g.q)
    (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running) (hHi : g.Hi r) (hv : g.VK v)
    (hCL : (P g.pl g.ex).CodeLoaded m) (cb : List (BitVec 8)) (hcb : cb.length = 448)
    (hR : g.Rep g.cfg g.pl (g.c + 248#64) (g.c + 704#64) cb ⟨g.key, some g.iv, g.A, g.ct⟩)
    (r4 : r 4#5 = g.q) (r19 : r 19#5 = g.c) (r20 : r 20#5 = g.s0.regs.regs 2#5)
    (r21 : r 21#5 = g.out) (r22 : r 22#5 = g.inp)
    (hm : g.Mem m cb (ioPre g.io g.inp g.out g.x g.o) (g.s0.regs.regs 23#5)
      (g.s0.regs.regs 24#5))
    (hk' : ∀ (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128), AtTail g sb r m v →
      Reach g.cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 T0) r g.T ps m v) g.Fin) :
    Reach g.cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 Ts) r g.T ps m v) g.Fin := by
  set cpu : V2.Cpu := g.cpu with hcpu
  have hP := placeable h.env
  refine Reach.mk hrun (fi hP hCL s4 Ts iTs _
    (.addSubImm .W64 .ADD (.gpr 23#5) (.gpr 19#5) 0x0f8#12 false) hTsW (by omega) rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), r19, pc4, hTsT]
  refine hk' _ _ _ _ _ (atTail_start g h sb _ m v hrun (hHi.upd 23#5 _ (by decide)) hv hCL cb
    hcb hR hqok ?_ ?_ ?_ ?_ ?_ hm)
  · simp only [upd_apply, reduceIte, BitVec.reduceEq, r4]
  · simp only [upd_apply, reduceIte, BitVec.reduceEq, r20]
  · simp only [upd_apply, reduceIte, BitVec.reduceEq, r21]
  · simp only [upd_apply, reduceIte, BitVec.reduceEq, r22]
  · simp only [upd_apply, reduceIte]; rfl

/-- The path of an engine with no CTR function (`q = 0`): `CRYPTO_gcm128_{en,de}crypt` on the whole
input, then the epilogue. -/
theorem plain (g : Run) (h : Hyp g) (P0 i0 : Nat) (hP0 : P0 = 65344 + 4 * i0)
    {F1 n1 F2 n2 : Nat} (s1 : noRel F1 n1 = true) (s2 : noRel F2 n2 = true)
    (h1 : F1 ≤ P0 ∧ P0 + 12 ≤ F1 + n1) (h2 : F2 ≤ P0 + 16 ∧ P0 + 28 ≤ F2 + n2)
    (hbound : P0 + 28 ≤ 79792) {bW : BitVec 32} {bOff : BitVec 64}
    (hW : (W.drop i0).take 7 = [0xaa0203e3, 0x9103e260, 0xaa1503e2, 0x94000000, 0x7100001f,
      0x1a9f17e0, bW])
    (hb : decode bW = some (.b bOff))
    (hT : BitVec.ofNat 64 (P0 + 24) + bOff = BitVec.ofNat 64 65756)
    {name : String} {o : Nat}
    (hG : internalOk name (gcmCryptSpec (encBit g.pm) false (if encBit g.pm then 256 else 224)
      g.Rep))
    (hsym : lookup name opensslDebianAesGcmAllText.symbols = some o)
    (hbl : blChk (P0 + 12) name = true)
    (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running) (hHi : g.Hi r) (hv : g.VK v)
    (hCL : (P g.pl g.ex).CodeLoaded m) (cb : List (BitVec 8)) (hcb : cb.length = 448)
    (hR : g.Rep g.cfg g.pl (g.c + 248#64) (g.c + 704#64) cb ⟨g.key, some g.iv, g.A, g.ct⟩)
    (r1 : r 1#5 = g.inp) (r2 : r 2#5 = g.s0.regs.regs 2#5) (r19 : r 19#5 = g.c)
    (r21 : r 21#5 = g.out) (r23 : r 23#5 = g.s0.regs.regs 23#5)
    (r24 : r 24#5 = g.s0.regs.regs 24#5) {a b : BitVec 64}
    (hm : g.Mem m cb (ioPre g.io g.inp g.out g.x g.o) a b) :
    Reach g.cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 P0) r g.T ps m v) g.Fin := by
  set cpu : V2.Cpu := g.cpu with hcpu
  have hP := placeable h.env
  have hk := keyOk_exp h.ks
  have hTal : g.T &&& 0b1111#64 = 0#64 := al16_sub _ 64 (by decide) (by decide) h.al
  have wk : ∀ k < 7, W[i0 + k]? = [0xaa0203e3, 0x9103e260, 0xaa1503e2, 0x94000000, 0x7100001f,
      0x1a9f17e0, bW][k]? := by
    intro k hk
    rw [← hW, List.getElem?_take, if_pos hk, List.getElem?_drop]
  have hxlt : g.x.length < 2 ^ 64 := by have := h.lim; omega
  -- mov x3, x2; add x0, x19, #0xf8; mov x2, x21
  refine Reach.mk hrun (fi hP hCL s1 P0 i0 _
    (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 2#5) .LSL 0)
    (by have := wk 0 (by omega); rw [Nat.add_zero] at this; rw [this]; rfl)
    (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fi hP hCL s1 (P0 + 4) (i0 + 1) _
    (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 19#5) 0x0f8#12 false)
    (by rw [wk 1 (by omega)]; rfl) (by omega) rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fi hP hCL s1 (P0 + 4 + 4) (i0 + 2) _
    (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 21#5) .LSL 0)
    (by rw [wk 2 (by omega)]; rfl) (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_true, if_false, r1, r2, r19, r21, r23, r24]
  have ef8 : g.c + (0x0f8#12).zeroExtend 64 = g.c + 248#64 := rfl
  rw [ef8]
  refine bl_fn hP (off := P0 + 4 + 4 + 4) (i := i0 + 3)
    (by rw [show P0 + 4 + 4 + 4 = P0 + 12 by omega]; exact hbl) hsym
    (by rw [wk 3 (by omega)]; rfl) (by omega) hrun hCL ?_
  obtain ⟨frG, hfrG, hfr1, hfr2⟩ : ∃ n, n = (if encBit g.pm then 256 else 224) ∧ n ≤ 1888 ∧
      n % 16 = 0 := ⟨_, rfl, by split <;> omega, by split <;> omega⟩
  rw [← hfrG] at hG
  have eF : g.s0.sp - 1952#64 + BitVec.ofNat 64 (1888 - frG) = g.T - BitVec.ofNat 64 frG := by
    unfold Run.T
    apply BitVec.eq_of_toNat_eq
    have := g.s0.sp.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hrsG : UserSpace.Range (g.T - BitVec.ofNat 64 frG) frG := by
    rw [← eF]; exact Range_add_ofNat h.rs (o := 1888 - frG) (k := frG) (by omega)
  have hsplit : memRegion (g.s0.sp - 1952#64) 1888 ⊢
      memRegion (g.s0.sp - 1952#64) (1888 - frG) ∗ memRegion (g.T - BitVec.ofNat 64 frG) frG := by
    have e := eF
    have := memRegion_split (g.s0.sp - 1952#64) (1888 - frG) frG (by omega)
    rw [show 1888 - frG + frG = 1888 by omega, e] at this
    exact this
  have hmerge : memRegion (g.s0.sp - 1952#64) (1888 - frG) ∗
      memRegion (g.T - BitVec.ofNat 64 frG) frG ⊢ memRegion (g.s0.sp - 1952#64) 1888 := by
    have e : g.T - BitVec.ofNat 64 frG = g.s0.sp - 1952#64 + BitVec.ofNat 64 (1888 - frG) := by
      unfold Run.T
      apply BitVec.eq_of_toNat_eq
      have := g.s0.sp.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have := memRegion_merge (g.s0.sp - 1952#64) _ (1888 - frG) frG e (by omega) (by omega)
    rwa [show 1888 - frG + frG = 1888 by omega] at this
  unfold Run.Mem at hm
  have hm1 := sat_sep_mono (Satisfies.of_eq hm
    (Q := memRegion (g.s0.sp - 1952#64) 1888 ∗ (((g.c + 248#64) ↦ₛ cb) ∗ ((g.c + 704#64) ↦ₛ g.ks) ∗
      ioPre g.io g.inp g.out g.x g.o ∗ capRes g.pl g.cap ∗ g.D ∗ g.Sav a b ∗ g.Keep))
    (by ac_rfl)) hsplit
  refine call_internal (cpu := cpu) (g.cfg, false, g.c + 704#64, g.ks, g.key, g.iv, g.A, g.ct, g.io,
    g.x, g.o) hG h.env hsym (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (memRegion (g.s0.sp - 1952#64) (1888 - frG) ∗ capRes g.pl g.cap ∗ g.Sav a b ∗ g.Keep)
    hrun hTal hCL (fun sf hh => steps_cl' hh hCL) ?_ ?_
  · refine crypt_pre_w (D := roData g.pl) h.cfgc h.ks ?_ h.olen ?_ (fun c => by cases c) hcb ?_ ?_ ?_
      ?_ ?_ hrsG h.rd ?_
    · simp (config := { decide := true }) only [upd_apply, if_true, if_false, r2]
      exact h.len
    · exact h.lim
    · simpa (config := { decide := true }) only [upd_apply, if_true, if_false] using hR
    · simp (config := { decide := true }) only [upd_apply, if_true, if_false]; exact h.rc
    · exact h.rk
    · intro hn
      simp (config := { decide := true }) only [upd_apply, if_true, if_false, r1]
      exact h.rx hn
    · intro hn
      simp (config := { decide := true }) only [upd_apply, if_true, if_false, r21]
      exact h.ro hn
    · refine Satisfies.of_eq hm1 ?_
      simp (config := { decide := true }) only [upd_apply, if_true, if_false, r1, r21, Run.D]
      ac_rfl
  intro sf hret hpost
  obtain ⟨h0, cb1, hcb1, hR1, _, hm2⟩ := crypt_post hpost
  simp (config := { decide := true }) only [upd_apply, if_true, if_false, r1, r21] at hm2 hR1
  have hY1 : ctrBytes g.key g.iv (g.ct.getD []).length g.x = g.Y g.x := rfl
  rw [hY1, show g.ct.getD [] = g.C from rfl] at hR1
  rw [hY1] at hm2
  have hpc : sf.pc = g.pl.base + BitVec.ofNat 64 (P0 + 16) := by
    rw [hret.pc]; simp only [upd_same]
  refine Reach.congr (mkS_self sf).symm ?_
  rw [hpc, hret.sp]
  have hHi' : g.Hi sf.regs.regs :=
    ((((hHi.upd 3#5 _ (by decide)).upd 0#5 _ (by decide)).upd 2#5 _ (by decide)).upd 30#5 _
      (by decide)).ret hret.kept
  have q23 : sf.regs.regs 23#5 = g.s0.regs.regs 23#5 := by
    rw [hret.kept 23#5 (by decide) (by decide)]
    simpa (config := { decide := true }) only [upd_apply, if_false] using r23
  have q24 : sf.regs.regs 24#5 = g.s0.regs.regs 24#5 := by
    rw [hret.kept 24#5 (by decide) (by decide)]
    simpa (config := { decide := true }) only [upd_apply, if_false] using r24
  -- cmp w0, #0; cset w0, eq; b
  refine Reach.mk hret.running (fi hP hret.code s2 (P0 + 16) (i0 + 4) _
    (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0x000#12 false)
    (by rw [wk 4 (by omega)]; rfl) (by omega) rfl) ?_
  rw [ex_cmpw0 _ _ _ _ _ _ _ _ _ (by decide), h0, pc4]
  refine Reach.mk hret.running (fi hP hret.code s2 (P0 + 16 + 4) (i0 + 5) _
    (.condSelect .W32 .CSINC (.gpr 0#5) .xzr .xzr .NE)
    (by rw [wk 5 (by omega)]; rfl) (by omega) rfl) ?_
  rw [ex_cset_eq _ _ _ _ _ _ _ _ _ (by decide) cmpw0_z, pc4]
  refine Reach.mk hret.running (fi hP hret.code s2 (P0 + 16 + 4 + 4) (i0 + 6) _ (.b bOff)
    (by rw [wk 6 (by omega)]; rfl) (by omega) hb) ?_
  have eb : g.pl.base + BitVec.ofNat 64 (P0 + 16 + 4 + 4) + bOff =
      g.pl.base + BitVec.ofNat 64 65756 := by
    rw [show P0 + 16 + 4 + 4 = P0 + 24 by omega, BitVec.add_assoc, hT]
  rw [ex_b, eb]
  refine finishT (a := a) (b := b) g h 65756 103 rfl nr10 (by omega) (by omega) (by omega)
    (by decide +kernel) sf _ _ _ _ hret.running ?_ ?_ ?_ ?_ (hv.ret hret.vkept) hret.code cb1 hcb1
    ?_ ?_
  · simp [upd_apply]
  · simp [upd_apply, q23]
  · simp [upd_apply, q24]
  · exact hHi'.upd 0#5 _ (by decide)
  · exact hR1
  · unfold Run.Mem
    have hm3 := sat_sep_mono (Satisfies.of_eq hm2
      (Q := (memRegion (g.s0.sp - 1952#64) (1888 - frG) ∗
        memRegion (g.T - BitVec.ofNat 64 frG) frG) ∗ (((g.c + 248#64) ↦ₛ cb1) ∗
        ((g.c + 704#64) ↦ₛ g.ks) ∗ ioPost g.io g.inp g.out g.x (g.Y g.x) ∗ roData g.pl ∗
        capRes g.pl g.cap ∗ g.Sav a b ∗ g.Keep)) (by ac_rfl)) hmerge
    refine Satisfies.of_eq hm3 ?_
    simp only [Run.D]
    ac_rfl

/-- The PMULL configuration, from the context bytes at the dispatch (`ghashWord_pmull_of_gcmOk_v2`): the
`Mem` of the run lends a hypothetical `CRYPTO_gcm128_decrypt_ctr32` call the context, the key schedule, 16 bytes
(the first two saved cells) and the 1888 bytes below `T`. -/
theorem pmull_of_mem (g : Run) (h : Hyp g) {m : Memory} {cb : List (BitVec 8)} {IO : SepProp}
    {a b : BitVec 64} (hCL : (P g.pl g.ex).CodeLoaded m) (hm : g.Mem m cb IO a b) (hcb : cb.length = 448)
    (hR : g.Rep g.cfg g.pl (g.c + 248#64) (g.c + 704#64) cb ⟨g.key, some g.iv, g.A, g.ct⟩)
    (hu : uAt 8 cb 360 = (opensslDebianAesGcmAllLib.fnAddr g.pl "gcm_ghash_v8").toNat)
    (hl : g.C.length + 16 ≤ 2 ^ 36 - 32) :
    g.cfg.pmull = true := by
  unfold Run.Mem Run.Sav at hm
  have hTal : g.T &&& 0b1111#64 = 0#64 := al16_sub _ 64 (by decide) (by decide) h.al
  have eT : g.T - 1888#64 = g.s0.sp - 1952#64 := by unfold Run.T; bv_omega
  have hks := keyOk_ks_len h.ks
  have hrT : UserSpace.Range g.T 16 := by
    have e : g.T = (g.s0.sp - 1952#64) + BitVec.ofNat 64 1888 := by unfold Run.T; bv_omega
    rw [e]; exact Range_add_ofNat h.rs (by omega)
  have hrs : UserSpace.Range (g.T - 1888#64) 1888 := by rw [eT]; exact Range_mono h.rs (by omega)
  have hmerge : (g.T ↦₆₄ g.s0.regs.regs 29#5) ∗ ((g.T + 8#64) ↦₆₄ g.s0.regs.regs 30#5) ⊢ memRegion g.T 16 :=
    Entails.trans (sepConj_mono (cell_region _ _) (cell_region _ _))
      (memRegion_merge _ _ 8 8 rfl (by decide) (by decide))
  have h1 : m ⊨ ((g.T ↦₆₄ g.s0.regs.regs 29#5) ∗ ((g.T + 8#64) ↦₆₄ g.s0.regs.regs 30#5)) ∗
      ((g.c + 248#64) ↦ₛ cb) ∗ bytesIn false (g.c + 704#64) g.ks ∗ memRegion (g.T - 1888#64) 1888 ∗
      roData g.pl ∗
      (IO ∗ capRes g.pl g.cap ∗
        ((g.T + 16#64) ↦₆₄ g.s0.regs.regs 19#5) ∗ ((g.T + 24#64) ↦₆₄ g.s0.regs.regs 20#5) ∗
        ((g.T + 32#64) ↦₆₄ g.s0.regs.regs 21#5) ∗ ((g.T + 40#64) ↦₆₄ g.s0.regs.regs 22#5) ∗
        ((g.T + 48#64) ↦₆₄ a) ∗ ((g.T + 56#64) ↦₆₄ b) ∗ g.Keep) := by
    rw [eT]
    simp only [bytesIn, Bool.false_eq_true, if_false]
    refine Satisfies.of_eq hm ?_
    simp only [Run.D]
    ac_rfl
  have h2 := sat_sep_mono h1 hmerge
  have h3 : m ⊨ (((g.c + 248#64) ↦ₛ cb) ∗ bytesIn false (g.c + 704#64) g.ks ∗ memRegion g.T 16 ∗
      memRegion (g.T - 1888#64) 1888 ∗ roData g.pl) ∗
      (IO ∗ capRes g.pl g.cap ∗
        ((g.T + 16#64) ↦₆₄ g.s0.regs.regs 19#5) ∗ ((g.T + 24#64) ↦₆₄ g.s0.regs.regs 20#5) ∗
        ((g.T + 32#64) ↦₆₄ g.s0.regs.regs 21#5) ∗ ((g.T + 40#64) ↦₆₄ g.s0.regs.regs 22#5) ∗
        ((g.T + 48#64) ↦₆₄ a) ∗ ((g.T + 56#64) ↦₆₄ b) ∗ g.Keep) :=
    Satisfies.of_eq h2 (by ac_rfl)
  refine ghashWord_pmull_of_gcmOk_v2 g.Rep h.gcm g.cfg g.pl g.ex m (g.c + 248#64) (g.c + 704#64) g.T g.T
    false cb g.ks g.key g.iv g.A g.ct _ h.env hCL (within_pre ?_ h3) hTal hR hcb h.ks
    hl hu
  simp only [bytesIn, Bool.false_eq_true, if_false]
  refine Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
    (Bnd_sep (Bnd_memRegion' _ _ fun _ => hrT) (Bnd_sep (Bnd_memRegion' _ _ fun _ => hrs) h.rd)))
  · rw [hcb]; exact h.rc
  · rw [hks]; exact h.rk

theorem dir (g : Run) (h : Hyp g) (D0 i0 : Nat) (hD : D0 = 65344 + 4 * i0)
    {cbzW lsW ne1W ne2W : BitVec 32} {cbzOff lsOff ne1Off ne2Off : BitVec 64} (Tp Ts T0 : Nat)
    (hW : (W.drop i0).take 17 = [cbzW, 0xa90363f7, 0xf107fc5f, lsW, 0x90000002, 0xf9400042,
      0x90000000, 0xf9400000, 0xeb02009f, 0xfa401084, ne1W, 0xf9413262, 0x9103e277, 0x90000000,
      0xf9400000, 0xeb00005f, ne2W])
    (hcbz : decode cbzW = some (.cbz .W64 false (.gpr 4#5) cbzOff))
    (hls : decode lsW = some (.bCond .LS lsOff))
    (hne1 : decode ne1W = some (.bCond .NE ne1Off))
    (hne2 : decode ne2W = some (.bCond .NE ne2Off))
    (hTp : BitVec.ofNat 64 D0 + cbzOff = BitVec.ofNat 64 Tp)
    (hTs : BitVec.ofNat 64 (D0 + 12) + lsOff = BitVec.ofNat 64 Ts)
    (hTs1 : BitVec.ofNat 64 (D0 + 40) + ne1Off = BitVec.ofNat 64 Ts)
    (hT0 : BitVec.ofNat 64 (D0 + 64) + ne2Off = BitVec.ofNat 64 T0)
    {F1 n1 F2 n2 F3 n3 F4 n4 : Nat} (s1 : noRel F1 n1 = true) (s2 : noRel F2 n2 = true)
    (s3 : noRel F3 n3 = true) (s4 : noRel F4 n4 = true)
    (h1 : F1 ≤ D0 ∧ D0 + 16 ≤ F1 + n1) (h2 : F2 ≤ D0 + 32 ∧ D0 + 52 ≤ F2 + n2)
    (h3 : F3 ≤ D0 + 60 ∧ D0 + 68 ≤ F3 + n3) (h4 : F4 ≤ Ts ∧ Ts + 4 ≤ F4 + n4)
    (hbound : D0 + 68 ≤ 79792)
    {iTs : Nat} (hTsW : W[iTs]? = some 0x9103e277#32) (hTsi : Ts = 65344 + 4 * iTs)
    (hTsb : Ts + 4 ≤ 79792) (hTsT : Ts + 4 = T0)
    {symA symB : String} {oA oB : Nat}
    (hcA : gotChk (D0 + 16) symA = true) (hgA : gotRel (D0 + 16) = true)
    (hsA : lookup symA opensslDebianAesGcmAllText.symbols = some oA)
    (hmA : symA ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (hcB : gotChk (D0 + 24) symB = true) (hgB : gotRel (D0 + 24) = true)
    (hsB : lookup symB opensslDebianAesGcmAllText.symbols = some oB)
    (hmB : symB ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (hcG : gotChk (D0 + 52) "gcm_ghash_v8" = true) (hgG : gotRel (D0 + 52) = true)
    (hAB7 : (g.q = g.pl.base + BitVec.ofNat 64 oA ∨ g.q = g.pl.base + BitVec.ofNat 64 oB) →
      (g.q = g.pl.base + BitVec.ofNat 64 7872 ∨ g.q = g.pl.base + BitVec.ofNat 64 5248))
    (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running) (hHi : g.Hi r) (hv : g.VK v)
    (hCL : (P g.pl g.ex).CodeLoaded m)
    (cb : List (BitVec 8)) (hcb : cb.length = 448)
    (hR : g.Rep g.cfg g.pl (g.c + 248#64) (g.c + 704#64) cb ⟨g.key, some g.iv, g.A, g.ct⟩)
    (r1 : r 1#5 = g.inp) (r2 : r 2#5 = g.s0.regs.regs 2#5) (r3 : r 3#5 = g.out)
    (r4 : r 4#5 = g.q) (r19 : r 19#5 = g.c) (r20 : r 20#5 = g.s0.regs.regs 2#5)
    (r21 : r 21#5 = g.out) (r22 : r 22#5 = g.inp)
    (r23 : r 23#5 = g.s0.regs.regs 23#5) (r24 : r 24#5 = g.s0.regs.regs 24#5)
    {a b : BitVec 64} (hm : g.Mem m cb (ioPre g.io g.inp g.out g.x g.o) a b)
    (hpl : g.q = 0#64 → Reach g.cpu (P g.pl g.ex)
      (mkS sb (g.pl.base + BitVec.ofNat 64 Tp) r g.T ps m v) g.Fin)
    (hk' : ∀ (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128), AtTail g sb r m v →
      Reach g.cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 T0) r g.T ps m v) g.Fin)
    (hbulk : g.cfg = bulkCfg → ∀ (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128), sb.status = .Running → g.Hi r → g.VK v →
      (P g.pl g.ex).CodeLoaded m → 512 ≤ g.x.length →
      r 1#5 = g.inp → r 3#5 = g.out → r 19#5 = g.c → r 20#5 = g.s0.regs.regs 2#5 →
      r 21#5 = g.out → r 22#5 = g.inp → r 23#5 = g.c + 248#64 →
      g.Mem m cb (ioPre g.io g.inp g.out g.x g.o) (g.s0.regs.regs 23#5) (g.s0.regs.regs 24#5) →
      Reach g.cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 (D0 + 68)) r g.T ps m v) g.Fin) :
    Reach g.cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 D0) r g.T ps m v) g.Fin := by
  set cpu : V2.Cpu := g.cpu with hcpu
  have hP := placeable h.env
  have hTal : g.T &&& 0b1111#64 = 0#64 := al16_sub _ 64 (by decide) (by decide) h.al
  have wk : ∀ k < 17, W[i0 + k]? = [cbzW, 0xa90363f7, 0xf107fc5f, lsW, 0x90000002, 0xf9400042,
      0x90000000, 0xf9400000, 0xeb02009f, 0xfa401084, ne1W, 0xf9413262, 0x9103e277, 0x90000000,
      0xf9400000, 0xeb00005f, ne2W][k]? := by
    intro k hk
    rw [← hW, List.getElem?_take, if_pos hk, List.getElem?_drop]
  have f1 : ∀ (m : Memory), (P g.pl g.ex).CodeLoaded m → ∀ (k off : Nat) (w : BitVec 32)
      (ins : Instr), [cbzW, 0xa90363f7, 0xf107fc5f, lsW, 0x90000002, 0xf9400042,
      0x90000000, 0xf9400000, 0xeb02009f, 0xfa401084, ne1W, 0xf9413262, 0x9103e277, 0x90000000,
      0xf9400000, 0xeb00005f, ne2W][k]? = some w → off = D0 + 4 * k → k < 4 → decode w = some ins →
      (P g.pl g.ex).fetchMem m (g.pl.base + BitVec.ofNat 64 off) = some ins := by
    intro m hCL k off w ins hkk ho hk6 hd
    exact fi hP hCL s1 off (i0 + k) w ins (by rw [wk k (by omega), hkk]) (by omega) hd
  have f2 : ∀ (m : Memory), (P g.pl g.ex).CodeLoaded m → ∀ (k off : Nat) (w : BitVec 32)
      (ins : Instr), [cbzW, 0xa90363f7, 0xf107fc5f, lsW, 0x90000002, 0xf9400042,
      0x90000000, 0xf9400000, 0xeb02009f, 0xfa401084, ne1W, 0xf9413262, 0x9103e277, 0x90000000,
      0xf9400000, 0xeb00005f, ne2W][k]? = some w → off = D0 + 4 * k → 8 ≤ k ∧ k < 13 →
      decode w = some ins →
      (P g.pl g.ex).fetchMem m (g.pl.base + BitVec.ofNat 64 off) = some ins := by
    intro m hCL k off w ins hkk ho hk6 hd
    exact fi hP hCL s2 off (i0 + k) w ins (by rw [wk k (by omega), hkk]) (by omega) hd
  have f3 : ∀ (m : Memory), (P g.pl g.ex).CodeLoaded m → ∀ (k off : Nat) (w : BitVec 32)
      (ins : Instr), [cbzW, 0xa90363f7, 0xf107fc5f, lsW, 0x90000002, 0xf9400042,
      0x90000000, 0xf9400000, 0xeb02009f, 0xfa401084, ne1W, 0xf9413262, 0x9103e277, 0x90000000,
      0xf9400000, 0xeb00005f, ne2W][k]? = some w → off = D0 + 4 * k → 15 ≤ k ∧ k < 17 →
      decode w = some ins →
      (P g.pl g.ex).fetchMem m (g.pl.base + BitVec.ofNat 64 off) = some ins := by
    intro m hCL k off w ins hkk ho hk6 hd
    exact fi hP hCL s3 off (i0 + k) w ins (by rw [wk k (by omega), hkk]) (by omega) hd
  -- cbz x4 (not taken)
  refine Reach.mk hrun (f1 m hCL 0 D0 _ (.cbz .W64 false (.gpr 4#5) cbzOff) rfl (by omega)
    (by omega) hcbz) ?_
  rw [ex_cbz _ (by decide), r4]
  by_cases hq0 : g.q = 0#64
  · rw [if_pos hq0]
    have eb : g.pl.base + BitVec.ofNat 64 D0 + cbzOff = g.pl.base + BitVec.ofNat 64 Tp := by
      rw [BitVec.add_assoc, hTp]
    rw [eb]
    exact hpl hq0
  have hqok : CtrFnOk g.cpu g.pl g.cfg.impl g.q := h.q.resolve_right (fun hh => hq0 hh.2)
  rw [if_neg hq0, pc4]
  -- stp x23, x24
  unfold Run.Mem at hm
  have c := sat_stp (a := g.T + 48#64) (b := g.T + 56#64) (u := a) (w := b) (m := m)
    (F := (g.T ↦₆₄ g.s0.regs.regs 29#5) ∗ ((g.T + 8#64) ↦₆₄ g.s0.regs.regs 30#5) ∗
      ((g.T + 16#64) ↦₆₄ g.s0.regs.regs 19#5) ∗ ((g.T + 24#64) ↦₆₄ g.s0.regs.regs 20#5) ∗
      ((g.T + 32#64) ↦₆₄ g.s0.regs.regs 21#5) ∗ ((g.T + 40#64) ↦₆₄ g.s0.regs.regs 22#5) ∗
      ((g.c + 248#64) ↦ₛ cb) ∗ ((g.c + 704#64) ↦ₛ g.ks) ∗ ioPre g.io g.inp g.out g.x g.o ∗
      capRes g.pl g.cap ∗ memRegion (g.s0.sp - 1952#64) 1888 ∗ g.D ∗ g.Keep)
    (Satisfies.of_eq hm (by unfold Run.Sav; ac_rfl)) (g.s0.regs.regs 23#5) (g.s0.regs.regs 24#5)
  have e48 : g.T + 48#64 + 8#64 = g.T + 56#64 := by rw [BitVec.add_assoc]; rfl
  refine Reach.mkC hrun hCL (f1 m hCL 1 (D0 + 4) _
    (.stp .W64 (.gpr 23#5) (.gpr 24#5) (.Offset .sp 0x30#64)) rfl (by omega) (by omega) rfl) ?_
  intro hCL1
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal c.1 (by rw [e48]; exact c.2.1), e48, r23, r24,
    pc4] at hCL1 ⊢
  simp only [mkS_mem] at hCL1
  have hm1 : g.Mem ((m.write64 (g.T + 48#64) (g.s0.regs.regs 23#5)).write64 (g.T + 56#64)
      (g.s0.regs.regs 24#5)) cb (ioPre g.io g.inp g.out g.x g.o) (g.s0.regs.regs 23#5)
      (g.s0.regs.regs 24#5) := by
    unfold Run.Mem
    exact Satisfies.of_eq c.2.2 (by unfold Run.Sav; ac_rfl)
  generalize (m.write64 (g.T + 48#64) (g.s0.regs.regs 23#5)).write64 (g.T + 56#64)
    (g.s0.regs.regs 24#5) = m1 at hCL1 hm1 ⊢
  clear c hm hCL
  -- cmp x2, #0x1ff; b.ls
  refine Reach.mk hrun (f1 m1 hCL1 2 (D0 + 4 + 4) _
    (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x1ff#12 false) rfl (by omega) (by omega) rfl) ?_
  rw [ex_cmp_imm _ (by decide), r2, pc4]
  refine Reach.mk hrun (f1 m1 hCL1 3 (D0 + 4 + 4 + 4) _ (.bCond .LS lsOff) rfl (by omega)
    (by omega) hls) ?_
  rw [ex_bcond, ls_cmp, show (BitVec.zeroExtend 64 0x1ff#12).toNat = 511 from rfl, h.len]
  by_cases hsmall : g.x.length ≤ 511
  · rw [if_pos (by simpa using hsmall)]
    have eb : g.pl.base + BitVec.ofNat 64 (D0 + 4 + 4 + 4) + lsOff =
        g.pl.base + BitVec.ofNat 64 Ts := by
      rw [show D0 + 4 + 4 + 4 = D0 + 12 by omega, BitVec.add_assoc, hTs]
    rw [eb]
    exact to_tail g h Ts T0 iTs s4 h4 hTsW hTsi hTsb hTsT hqok sb r _ m1 v hrun hHi hv hCL1 cb hcb
      hR r4 r19 r20 r21 r22 hm1 hk'
  rw [if_neg (by simpa using hsmall), pc4]
  -- the two GOT loads and `cmp; ccmp; b.ne`
  have h16 : D0 + 4 + 4 + 4 + 4 = D0 + 16 := by omega
  rw [h16]
  refine got_fn h.env (i := i0 + 4) (n := 2#5) (w1 := 0x90000002#32) (w2 := 0xf9400042#32) hcA
    (gotPair_of (i := i0 + 4) (w1 := 0x90000002#32) (w2 := 0xf9400042#32) hgA (by rw [wk 4 (by omega)]; rfl)
      (by rw [Nat.add_assoc, wk 5 (by omega)]; rfl) (by omega) (by decide))
    hsA hmA (by rw [wk 4 (by omega)]; rfl) (by rw [Nat.add_assoc, wk 5 (by omega)]; rfl) (by omega)
    rfl hrun hCL1 ?_
  rw [show D0 + 16 + 8 = D0 + 24 by omega]
  refine got_fn h.env (i := i0 + 6) (n := 0#5) (w1 := 0x90000000#32) (w2 := 0xf9400000#32) hcB
    (gotPair_of (i := i0 + 6) (w1 := 0x90000000#32) (w2 := 0xf9400000#32) hgB (by rw [wk 6 (by omega)]; rfl)
      (by rw [Nat.add_assoc, wk 7 (by omega)]; rfl) (by omega) (by decide))
    hsB hmB (by rw [wk 6 (by omega)]; rfl) (by rw [Nat.add_assoc, wk 7 (by omega)]; rfl) (by omega)
    rfl hrun hCL1 ?_
  rw [show D0 + 24 + 8 = D0 + 32 by omega]
  refine Reach.mk hrun (f2 m1 hCL1 8 (D0 + 32) _
    (.addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 2#5) .LSL 0) rfl (by omega) (by omega) rfl) ?_
  rw [ex_cmp_reg _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (f2 m1 hCL1 9 (D0 + 32 + 4) _
    (.condCompareReg .W64 true (.gpr 4#5) (.gpr 0#5) 0x4#4 .NE) rfl (by omega) (by omega) rfl) ?_
  rw [ex_ccmp _ _ _ _ _ _ _ _ _ _ (by decide) (by decide), pc4]
  simp only [upd_apply, reduceIte, BitVec.reduceEq, r4]
  refine Reach.mk hrun (f2 m1 hCL1 10 (D0 + 32 + 4 + 4) _ (.bCond .NE ne1Off) rfl (by omega)
    (by omega) hne1) ?_
  have hz : ∀ A B : BitVec 64, g.q = A ∨ g.q = B →
      ConditionHolds .NE (if ConditionHolds .NE (AddWithCarry64 g.q (~~~A) true).2 = true
        then (AddWithCarry64 g.q (~~~B) true).2 else PState.ofBits4 0x4#4) = false := by
    intro A B hAB
    by_cases hA : g.q = A
    · rw [if_neg (by rw [ne_cmp]; simp [hA])]
      decide
    · rw [if_pos (by rw [ne_cmp]; simpa using hA), ne_cmp]
      simpa using hAB.resolve_left hA
  have hz2 : ∀ A B : BitVec 64, ¬(g.q = A ∨ g.q = B) →
      ConditionHolds .NE (if ConditionHolds .NE (AddWithCarry64 g.q (~~~A) true).2 = true
        then (AddWithCarry64 g.q (~~~B) true).2 else PState.ofBits4 0x4#4) = true := by
    intro A B hn
    push Not at hn
    rw [if_pos (by rw [ne_cmp]; simpa using hn.1), ne_cmp]
    simpa using hn.2
  rw [ex_bcond]
  by_cases hAB : g.q = g.pl.base + BitVec.ofNat 64 oA ∨ g.q = g.pl.base + BitVec.ofNat 64 oB
  swap
  · rw [if_pos (by rw [hz2 _ _ hAB])]
    have eb1 : g.pl.base + BitVec.ofNat 64 (D0 + 32 + 4 + 4) + ne1Off =
        g.pl.base + BitVec.ofNat 64 Ts := by
      rw [show D0 + 32 + 4 + 4 = D0 + 40 by omega, BitVec.add_assoc, hTs1]
    rw [eb1]
    exact to_tail g h Ts T0 iTs s4 h4 hTsW hTsi hTsb hTsT hqok sb _ _ m1 v hrun
      ((hHi.upd 2#5 _ (by decide)).upd 0#5 _ (by decide)) hv hCL1 cb hcb hR
      (by simp only [upd_apply, reduceIte, BitVec.reduceEq, r4])
      (by simp only [upd_apply, reduceIte, BitVec.reduceEq, r19])
      (by simp only [upd_apply, reduceIte, BitVec.reduceEq, r20])
      (by simp only [upd_apply, reduceIte, BitVec.reduceEq, r21])
      (by simp only [upd_apply, reduceIte, BitVec.reduceEq, r22]) hm1 hk'
  rw [if_neg (by rw [hz _ _ hAB]; decide), pc4]
  -- ldr x2, [x19, #0x260]
  unfold Run.Mem at hm1
  have hrd : Readable m1 (g.c + 248#64) cb := readable_of_rw hm1
  have e260 : g.c + 0x260#64 = g.c + 248#64 + BitVec.ofNat 64 360 := by
    rw [BitVec.add_assoc]; rfl
  have c260 : m1.canRead (g.c + 0x260#64) 8 = true := by
    rw [e260]; exact canRead_slice hrd 360 8 (by omega)
  refine Reach.mk hrun (f2 m1 hCL1 11 (D0 + 32 + 4 + 4 + 4) _
    (.ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 19#5) 0x260#64)) rfl (by omega) (by omega) rfl)
    ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by
    simp only [upd_apply, reduceIte, BitVec.reduceEq, r19]; exact c260), pc4]
  simp only [upd_apply, reduceIte, BitVec.reduceEq, r19]
  generalize hgh : m1.read64 (g.c + 0x260#64) = gh
  refine Reach.mk hrun (f2 m1 hCL1 12 (D0 + 32 + 4 + 4 + 4 + 4) _
    (.addSubImm .W64 .ADD (.gpr 23#5) (.gpr 19#5) 0x0f8#12 false) rfl (by omega) (by omega) rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  simp only [upd_apply, reduceIte, BitVec.reduceEq, r19]
  rw [show D0 + 32 + 4 + 4 + 4 + 4 + 4 = D0 + 52 by omega]
  refine got_fn h.env (i := i0 + 13) (n := 0#5) (w1 := 0x90000000#32) (w2 := 0xf9400000#32) hcG
    (gotPair_of (i := i0 + 13) (w1 := 0x90000000#32) (w2 := 0xf9400000#32) hgG (by rw [wk 13 (by omega)]; rfl)
      (by rw [Nat.add_assoc, wk 14 (by omega)]; rfl) (by omega) (by decide))
    (o := 14368) (by decide +kernel) (by decide +kernel) (by rw [wk 13 (by omega)]; rfl)
    (by rw [Nat.add_assoc, wk 14 (by omega)]; rfl) (by omega) rfl hrun hCL1 ?_
  rw [show D0 + 52 + 8 = D0 + 60 by omega]
  refine Reach.mk hrun (f3 m1 hCL1 15 (D0 + 60) _
    (.addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 0#5) .LSL 0) rfl (by omega) (by omega) rfl) ?_
  rw [ex_cmp_reg _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (f3 m1 hCL1 16 (D0 + 60 + 4) _ (.bCond .NE ne2Off) rfl (by omega)
    (by omega) hne2) ?_
  rw [ex_bcond, ne_cmp]
  have hm2 : g.Mem m1 cb (ioPre g.io g.inp g.out g.x g.o) (g.s0.regs.regs 23#5)
      (g.s0.regs.regs 24#5) := hm1
  have hHi' : ∀ y z w : BitVec 64, g.Hi (upd (upd (upd (upd (upd r 2#5 y) 0#5 z) 2#5 w) 23#5
      (g.c + (0x0f8#12).zeroExtend 64)) 0#5 (g.pl.base + BitVec.ofNat 64 14368)) := fun y z w =>
    ((((hHi.upd 2#5 _ (by decide)).upd 0#5 _ (by decide)).upd 2#5 _ (by decide)).upd 23#5 _
      (by decide)).upd 0#5 _ (by decide)
  simp only [upd_apply, reduceIte, BitVec.reduceEq]
  have ef8 : (0x0f8#12).zeroExtend 64 = 248#64 := rfl
  split
  · have eb : g.pl.base + BitVec.ofNat 64 (D0 + 60 + 4) + ne2Off =
        g.pl.base + BitVec.ofNat 64 T0 := by
      rw [show D0 + 60 + 4 = D0 + 64 by omega, BitVec.add_assoc, hT0]
    rw [eb]
    refine hk' _ _ _ _ _ (atTail_start g h sb _ m1 v hrun (hHi' _ _ _) hv hCL1 cb
      hcb hR hqok ?_ ?_ ?_ ?_ ?_ hm2)
    all_goals simp only [upd_apply, reduceIte, BitVec.reduceEq, r4, r20, r21, r22, ef8]
  · rename_i hnot
    have hgh_eq : gh = g.pl.base + BitVec.ofNat 64 14368 := by simpa using hnot
    have hu : uAt 8 cb 360 = (opensslDebianAesGcmAllLib.fnAddr g.pl "gcm_ghash_v8").toNat := by
      have := read64_uAt hrd 360 (by omega)
      rw [← e260, hgh, hgh_eq] at this
      rw [← this, fnAddr_of sym_gh]
    have himpl : g.cfg.impl = .v8 := ctr_impl_v8 hP h.q (hAB7 hAB)
    have hpm : g.cfg.pmull = true := pmull_of_mem g h hCL1 hm2 hcb hR hu
        (by show g.C.length + 16 ≤ 2 ^ 36 - 32; have := h.lim; omega)
    have hcfg : g.cfg = bulkCfg := by
      rcases hc : g.cfg with ⟨i, p⟩
      rw [hc] at himpl hpm
      have hi : i = .v8 := himpl
      have hp : p = true := hpm
      subst hi; subst hp; rfl
    rw [pc4, show D0 + 60 + 4 + 4 = D0 + 68 by omega]
    refine hbulk hcfg _ _ _ _ _ hrun (hHi' _ _ _) hv hCL1 (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm2
    all_goals simp only [upd_apply, reduceIte, BitVec.reduceEq, r1, r3, r19, r20, r21, r22, ef8]


end AesGcmAllProvUpd

end
end

section
section
/-! # `generic_aes_gcm_cipher_update` meets the provider contract -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmAllProvUpd

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep provUpdateSpec provRepOf provEng ProvRep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmAll128.B AesGcmDebian.Sp80038D

/-! ## The moves before the last call -/

theorem tail_dec (g : Run) (h : Hyp g) (henc : encBit g.pm = false)
    (hC : publicOk "CRYPTO_gcm128_decrypt_ctr32" (gcmCryptSpec false true 1888 g.Rep))
    (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (ht : AtTail g sb r m v) :
    Reach g.cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 65808) r g.T ps m v) g.Fin := by
  set cpu : V2.Cpu := g.cpu with hcpu
  have hP := placeable h.env
  have hrun' := ht.run
  obtain ⟨xd, xr, od, orr, cb', ct1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := ht.data
  have hm' := a10
  refine Reach.mk hrun' (fi hP ht.code nr10 65808 116 _
    (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 20#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun' (fi hP ht.code nr10 (65808 + 4) 117 _
    (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 21#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun' (fi hP ht.code nr10 (65808 + 4 + 4) 118 _
    (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 22#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun' (fi hP ht.code nr10 (65808 + 4 + 4 + 4) 119 _
    (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 23#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine tail_call g h (65808 + 4 + 4 + 4 + 4) 62540 120 121
    (name := "CRYPTO_gcm128_decrypt_ctr32") (by rw [henc]; exact hC.2) ht.qok sym_decC
    (by decide +kernel) rfl (by omega) (by omega) nr11 (by omega) (by omega) (by omega)
    (by decide +kernel) sb _ ps m v hrun' ?_ ht.vk ht.code xd xr od orr cb' ct1 a1 a2 a3 a4 a5
    a6 ?_ ?_ ?_ ?_ ?_ hm'
  · exact (((ht.hi.upd 3#5 _ (by decide)).upd 2#5 _ (by decide)).upd 1#5 _ (by decide)).upd
      0#5 _ (by decide)
  all_goals simp only [upd_apply, reduceIte, BitVec.reduceEq, ht.r23, ht.r4, a7, a8, a9]


theorem tail_enc (g : Run) (h : Hyp g) (henc : encBit g.pm = true)
    (hC : publicOk "CRYPTO_gcm128_encrypt_ctr32" (gcmCryptSpec true true 1888 g.Rep))
    (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (ht : AtTail g sb r m v) :
    Reach g.cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 65724) r g.T ps m v) g.Fin := by
  set cpu : V2.Cpu := g.cpu with hcpu
  have hP := placeable h.env
  have hrun' := ht.run
  obtain ⟨xd, xr, od, orr, cb', ct1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := ht.data
  have hm' := a10
  refine Reach.mk hrun' (fi hP ht.code nr9 (65724) 95 _
    (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 23#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun' (fi hP ht.code nr9 (65724 + 4) 96 _
    (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 20#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun' (fi hP ht.code nr9 (65724 + 4 + 4) 97 _
    (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 21#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun' (fi hP ht.code nr9 (65724 + 4 + 4 + 4) 98 _
    (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 22#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine tail_call g h (65724 + 4 + 4 + 4 + 4) 61796 99 100
    (name := "CRYPTO_gcm128_encrypt_ctr32") (by rw [henc]; exact hC.2) ht.qok sym_encC
    (by decide +kernel) rfl (by omega) (by omega) nr10 (by omega) (by omega) (by omega)
    (by decide +kernel) sb _ ps m v hrun' ?_ ht.vk ht.code xd xr od orr cb' ct1 a1 a2 a3 a4 a5
    a6 ?_ ?_ ?_ ?_ ?_ hm'
  · exact (((ht.hi.upd 0#5 _ (by decide)).upd 3#5 _ (by decide)).upd 2#5 _ (by decide)).upd
      1#5 _ (by decide)
  all_goals simp only [upd_apply, reduceIte, BitVec.reduceEq, ht.r23, ht.r4, a7, a8, a9]


set_option maxHeartbeats 2000000 in
theorem run_from_entry (g : Run) (h : Hyp g) (m : Memory)
    (hCL : (P g.pl g.ex).CodeLoaded m)
    (cb : List (BitVec 8)) (hcb : cb.length = 448)
    (hR : g.Rep g.cfg g.pl (g.c + 248#64) (g.c + 704#64) cb ⟨g.key, some g.iv, g.A, g.ct⟩)
    (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64)
    (hm : m ⊨ (g.T ↦₆₄ w0) ∗ ((g.T + 8#64) ↦₆₄ w1) ∗ ((g.T + 16#64) ↦₆₄ w2) ∗
      ((g.T + 24#64) ↦₆₄ w3) ∗ ((g.T + 32#64) ↦₆₄ w4) ∗ ((g.T + 40#64) ↦₆₄ w5) ∗
      ((g.T + 48#64) ↦₆₄ w6) ∗ ((g.T + 56#64) ↦₆₄ w7) ∗
      ((g.c + 248#64) ↦ₛ cb) ∗ ((g.c + 704#64) ↦ₛ g.ks) ∗ ioPre g.io g.inp g.out g.x g.o ∗
      capRes g.pl g.cap ∗ memRegion (g.s0.sp - 1952#64) 1888 ∗ g.D ∗ g.Keep) :
    Reach g.cpu (P g.pl g.ex) (mkS g.s0 (g.pl.base + BitVec.ofNat 64 65344) g.s0.regs.regs g.s0.sp
      g.s0.pstate m g.s0.vregs.regs) g.Fin := by
  set cpu : V2.Cpu := g.cpu with hcpu
  have hP := placeable h.env
  have hrun := h.run
  have hTal : g.T &&& 0b1111#64 = 0#64 := al16_sub _ 64 (by decide) (by decide) h.al
  have eT : g.s0.sp + 0xffffffffffffffc0#64 = g.T := by unfold Run.T; bv_omega
  -- paciasp
  refine Reach.mk hrun (fi hP hCL nr1 65344 0 _ (.hint 0x19#7) rfl (by omega) rfl) ?_
  rw [ex_hint, pc4]
  -- stp x29, x30, [sp, #-64]!
  have c1 := sat_stp (a := g.T) (b := g.T + 8#64) (u := w0) (w := w1) (m := m)
    (F := ((g.T + 16#64) ↦₆₄ w2) ∗ ((g.T + 24#64) ↦₆₄ w3) ∗ ((g.T + 32#64) ↦₆₄ w4) ∗
      ((g.T + 40#64) ↦₆₄ w5) ∗ ((g.T + 48#64) ↦₆₄ w6) ∗ ((g.T + 56#64) ↦₆₄ w7) ∗
      ((g.c + 248#64) ↦ₛ cb) ∗ ((g.c + 704#64) ↦ₛ g.ks) ∗ ioPre g.io g.inp g.out g.x g.o ∗
      capRes g.pl g.cap ∗ memRegion (g.s0.sp - 1952#64) 1888 ∗ g.D ∗ g.Keep)
    hm (g.s0.regs.regs 29#5) (g.s0.regs.regs 30#5)
  refine Reach.mkC hrun hCL (fi hP hCL nr1 (65344 + 4) 1 _
    (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffc0#64)) rfl (by omega) rfl) ?_
  intro hCL1
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ h.al (by rw [eT]; exact c1.1)
    (by rw [eT]; exact c1.2.1), eT, pc4] at hCL1 ⊢
  simp only [mkS_mem] at hCL1
  have hm1 := c1.2.2
  generalize (m.write64 g.T (g.s0.regs.regs 29#5)).write64 (g.T + 8#64) (g.s0.regs.regs 30#5) = m1
    at hCL1 hm1 ⊢
  -- add x29, sp, #0
  refine Reach.mk hrun (fi hP hCL1 nr1 (65344 + 4 + 4) 2 _
    (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false) rfl (by omega) rfl) ?_
  rw [ex_add_gpr_sp _ (by decide), pc4]
  -- stp x19, x20
  have c2 := sat_stp (a := g.T + 16#64) (b := g.T + 24#64) (u := w2) (w := w3) (m := m1)
    (F := (g.T ↦₆₄ g.s0.regs.regs 29#5) ∗ ((g.T + 8#64) ↦₆₄ g.s0.regs.regs 30#5) ∗
      ((g.T + 32#64) ↦₆₄ w4) ∗
      ((g.T + 40#64) ↦₆₄ w5) ∗ ((g.T + 48#64) ↦₆₄ w6) ∗ ((g.T + 56#64) ↦₆₄ w7) ∗
      ((g.c + 248#64) ↦ₛ cb) ∗ ((g.c + 704#64) ↦ₛ g.ks) ∗ ioPre g.io g.inp g.out g.x g.o ∗
      capRes g.pl g.cap ∗ memRegion (g.s0.sp - 1952#64) 1888 ∗ g.D ∗ g.Keep)
    (Satisfies.of_eq hm1 (by ac_rfl)) (g.s0.regs.regs 19#5) (g.s0.regs.regs 20#5)
  have e24 : g.T + 16#64 + 8#64 = g.T + 24#64 := by rw [BitVec.add_assoc]; rfl
  refine Reach.mkC hrun hCL1 (fi hP hCL1 nr1 (65344 + 4 + 4 + 4) 3 _
    (.stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) rfl (by omega) rfl) ?_
  intro hCL2
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal c2.1 (by rw [e24]; exact c2.2.1), e24,
    pc4] at hCL2 ⊢
  simp only [mkS_mem, upd_apply, reduceIte, BitVec.reduceEq] at hCL2 ⊢
  have hm2 := c2.2.2
  generalize (m1.write64 (g.T + 16#64) (g.s0.regs.regs 19#5)).write64 (g.T + 24#64)
    (g.s0.regs.regs 20#5) = m2 at hCL2 hm2 ⊢
  -- mov x19, x0; mov x20, x2
  refine Reach.mk hrun (fi hP hCL2 nr1 (65344 + 4 + 4 + 4 + 4) 4 _
    (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fi hP hCL2 nr1 (65344 + 4 + 4 + 4 + 4 + 4) 5 _
    (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 2#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp only [upd_apply, reduceIte, BitVec.reduceEq]
  -- stp x21, x22
  have c3 := sat_stp (a := g.T + 32#64) (b := g.T + 40#64) (u := w4) (w := w5) (m := m2)
    (F := (g.T ↦₆₄ g.s0.regs.regs 29#5) ∗ ((g.T + 8#64) ↦₆₄ g.s0.regs.regs 30#5) ∗
      ((g.T + 16#64) ↦₆₄ g.s0.regs.regs 19#5) ∗ ((g.T + 24#64) ↦₆₄ g.s0.regs.regs 20#5) ∗
      ((g.T + 48#64) ↦₆₄ w6) ∗ ((g.T + 56#64) ↦₆₄ w7) ∗
      ((g.c + 248#64) ↦ₛ cb) ∗ ((g.c + 704#64) ↦ₛ g.ks) ∗ ioPre g.io g.inp g.out g.x g.o ∗
      capRes g.pl g.cap ∗ memRegion (g.s0.sp - 1952#64) 1888 ∗ g.D ∗ g.Keep)
    (Satisfies.of_eq hm2 (by ac_rfl)) (g.s0.regs.regs 21#5) (g.s0.regs.regs 22#5)
  have e40 : g.T + 32#64 + 8#64 = g.T + 40#64 := by rw [BitVec.add_assoc]; rfl
  refine Reach.mkC hrun hCL2 (fi hP hCL2 nr1 (65344 + 4 + 4 + 4 + 4 + 4 + 4) 6 _
    (.stp .W64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)) rfl (by omega) rfl) ?_
  intro hCL3
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal c3.1 (by rw [e40]; exact c3.2.1), e40,
    pc4] at hCL3 ⊢
  simp only [mkS_mem, upd_apply, reduceIte, BitVec.reduceEq] at hCL3 ⊢
  have hm3 : g.Mem ((m2.write64 (g.T + 32#64) (g.s0.regs.regs 21#5)).write64 (g.T + 40#64)
      (g.s0.regs.regs 22#5)) cb (ioPre g.io g.inp g.out g.x g.o) w6 w7 := by
    unfold Run.Mem
    exact Satisfies.of_eq c3.2.2 (by unfold Run.Sav; ac_rfl)
  generalize (m2.write64 (g.T + 32#64) (g.s0.regs.regs 21#5)).write64 (g.T + 40#64)
    (g.s0.regs.regs 22#5) = m3 at hCL3 hm3 ⊢
  -- mov x21, x3; mov x22, x1
  refine Reach.mk hrun (fi hP hCL3 nr1 (65344 + 4 + 4 + 4 + 4 + 4 + 4 + 4) 7 _
    (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 3#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fi hP hCL3 nr1 (65344 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) 8 _
    (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 1#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp only [upd_apply, reduceIte, BitVec.reduceEq]
  -- ldrb w0, [x0, #0x54]; ldr x4, [x19, #0x2b8]
  have hm3' := hm3
  unfold Run.Mem at hm3'
  have hpm : Readable m3 g.c g.pm := by
    refine readable_of_rw (F := ((g.c + 696#64) ↦₆₄ g.q) ∗ ((g.c + 948#64) ↦ₛ g.rest) ∗ g.R ∗
      ((g.c + 248#64) ↦ₛ cb) ∗ ((g.c + 704#64) ↦ₛ g.ks) ∗ ioPre g.io g.inp g.out g.x g.o ∗
      capRes g.pl g.cap ∗ memRegion (g.s0.sp - 1952#64) 1888 ∗ g.D ∗ g.Sav w6 w7)
      (Satisfies.of_eq hm3' (by unfold Run.Keep; ac_rfl))
  have c54 : m3.canRead (g.c + 0x54#64) 1 = true :=
    canRead_slice hpm 84 1 (by rw [h.pm]; omega)
  have v54 : m3.read8 (g.c + 0x54#64) = g.pm.getD 84 0 := by
    have := read8_of hpm 84 (by rw [h.pm]; omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [h.pm]; omega),
      Option.getD_some]
    exact this
  have c2b8 := sat64_read (a := g.c + 696#64) (v := g.q) (m := m3)
    (F := (g.c ↦ₛ g.pm) ∗ ((g.c + 948#64) ↦ₛ g.rest) ∗ g.R ∗
      ((g.c + 248#64) ↦ₛ cb) ∗ ((g.c + 704#64) ↦ₛ g.ks) ∗ ioPre g.io g.inp g.out g.x g.o ∗
      capRes g.pl g.cap ∗ memRegion (g.s0.sp - 1952#64) 1888 ∗ g.D ∗ g.Sav w6 w7)
    (Satisfies.of_eq hm3' (by unfold Run.Keep; ac_rfl))
  have e2b8 : g.c + 0x2b8#64 = g.c + 696#64 := rfl
  refine Reach.mk hrun (fi hP hCL3 nr1 (65344 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) 9 _
    (.ldr .W32 .B8 false (.gpr 0#5) (.Offset (.gpr 0#5) 0x54#64)) rfl (by omega) rfl) ?_
  rw [ex_ldrb_imm _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) _ (by
    simp only [upd_apply, reduceIte, BitVec.reduceEq]; exact c54), pc4]
  simp only [upd_apply, reduceIte, BitVec.reduceEq]
  rw [show g.s0.regs.regs 0#5 + 0x54#64 = g.c + 0x54#64 from rfl, v54]
  refine Reach.mk hrun (fi hP hCL3 nr1 (65344 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) 10 _
    (.ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 19#5) 0x2b8#64)) rfl (by omega) rfl) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by
    simp only [upd_apply, reduceIte, BitVec.reduceEq]
    show m3.canRead (g.c + 0x2b8#64) 8 = true
    rw [e2b8]; exact c2b8.2.1), pc4]
  simp only [upd_apply, reduceIte, BitVec.reduceEq]
  rw [show g.s0.regs.regs 0#5 + 0x2b8#64 = g.c + 696#64 from rfl, c2b8.1]
  -- tbz w0, #0
  refine Reach.mk hrun (fi hP hCL3 nr1 (65344 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) 11 _
    (.tbz .W32 false (.gpr 0#5) 0 0xa8#64) rfl (by omega) rfl) ?_
  rw [ex_tbz _ _ _ _ _ _ _ _ _ (by decide)]
  simp only [upd_apply, reduceIte, BitVec.reduceEq]
  have hbit : ((g.pm.getD 84 0).zeroExtend 64).getLsbD 0 = encBit g.pm := by
    unfold encBit; simp
  rw [hbit]
  obtain ⟨hMres, hVS, _, _, _, hEnc, hDec, hEncC, hDecC, _⟩ := h.gcm
  have hHi : ∀ y z : BitVec 64, g.Hi (upd (upd (upd (upd (upd (upd (upd g.s0.regs.regs 29#5
      (g.T + (0x000#12).zeroExtend 64)) 19#5 (g.s0.regs.regs 0#5)) 20#5 (g.s0.regs.regs 2#5)) 21#5
      (g.s0.regs.regs 3#5)) 22#5 (g.s0.regs.regs 1#5)) 0#5 y) 4#5 z) := fun y z => by
    intro k k1 k2
    have ne : ∀ j : BitVec 5, j.toNat < 25 ∨ 29 ≤ j.toNat → k ≠ j := by
      intro j hj e; subst e; omega
    simp only [upd_apply, if_neg (ne 4#5 (by decide)), if_neg (ne 0#5 (by decide)),
      if_neg (ne 22#5 (by decide)), if_neg (ne 21#5 (by decide)), if_neg (ne 20#5 (by decide)),
      if_neg (ne 19#5 (by decide)), if_neg (ne 29#5 (by decide))]
  have hvk : g.VK g.s0.vregs.regs := fun _ _ _ => rfl
  cases henc : encBit g.pm
  · -- decryption
    rw [if_pos rfl, show (0xa8#64 : BitVec 64) = BitVec.ofNat 64 168 from rfl, pc_add]
    refine dir g h 65556 53 rfl (cbzW := 0xb4000a64) (lsW := 0x54000769) (ne1W := 0x54000681)
      (ne2W := 0x540005e1) (cbzOff := 0x14c#64) (lsOff := 0xec#64) (ne1Off := 0xd0#64)
      (ne2Off := 0xbc#64) 65888 65804 65808 (by decide +kernel) rfl rfl rfl rfl rfl rfl rfl rfl
      nr5 nr6 nr7 nr10 (by omega) (by omega) (by omega) (by omega) (by omega)
      (iTs := 115) rfl rfl (by omega) rfl
      (symA := "aes_v8_ctr32_encrypt_blocks") (symB := "aes_v8_ctr32_encrypt_blocks_unroll12_eor3")
      (oA := 7872) (oB := 5248)
      (by decide +kernel) (by decide +kernel) sym_c1 (mem_of_lookup' sym_c1)
      (by decide +kernel) (by decide +kernel) sym_c2 (mem_of_lookup' sym_c2)
      (by decide +kernel) (by decide +kernel) (fun hh => hh) g.s0 _ _ m3 _ hrun (hHi _ _) hvk hCL3 cb hcb hR
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm3 ?_ ?_ ?_
    iterate 10 exact rfl
    · intro _
      exact plain g h 65888 136 rfl nr12 nr13 (by omega) (by omega) (by omega)
        (bW := 0x17ffffd9#32) (bOff := 0xffffffffffffff64#64) (by decide +kernel) rfl
        (by decide +kernel) (name := "CRYPTO_gcm128_decrypt") (by rw [henc]; exact hDec.2) sym_dec
        (by decide +kernel) g.s0 _ _ m3 _ hrun (hHi _ _) hvk hCL3 cb hcb hR rfl rfl rfl rfl rfl rfl hm3
    · exact fun sb r ps m v ht => tail_dec g h henc hDecC sb r ps m v ht
    · intro hcfg sb r ps m v hr hh hv hc h512 q1 q3 q19 q20 q21 q22 q23 hmm
      refine bulk g h (65556 + 68) 70 rfl (cbzW := 0x35000920) (bW := 0x14000017)
        (cbzOff := 0x124#64) (bOff := 0x5c#64) 65808 (by decide +kernel) rfl rfl rfl
        nr7 nr8 nr9 (by omega) (by omega) (by omega) (by omega)
        (nameG := "CRYPTO_gcm128_decrypt") (nameA := "armv8_aes_gcm_decrypt") (oG := 60804)
        (oA := 64812) (by rw [henc]; exact hDec.2) sym_dec (by decide +kernel)
        (by rw [henc]; exact (AesGcmDebianAll.publicOk_armv8_aes_gcm_encrypt_decrypt).2.2) sym_adec
        (by decide +kernel) sb r ps m v hr hh hv hc h512 hcfg cb hcb hR q1 q3 q19 q20 q21 q22 q23 hmm ?_
      exact fun sb r ps m v ht => tail_dec g h henc hDecC sb r ps m v ht
  · -- encryption
    rw [if_neg (by decide), show ∀ b : BitVec 64, b + BitVec.ofNat 64
      (65344 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) + 4#64 = b + BitVec.ofNat 64 65392
      from fun b => by rw [pc4]]
    refine dir g h 65392 12 rfl (cbzW := 0xb4001064) (lsW := 0x540009e9) (ne1W := 0x54000901)
      (ne2W := 0x54000861) (cbzOff := 0x20c#64) (lsOff := 0x13c#64) (ne1Off := 0x120#64)
      (ne2Off := 0x10c#64) 65916 65720 65724 (by decide +kernel) rfl rfl rfl rfl rfl rfl rfl rfl
      nr1 nr2 nr3 nr9 (by omega) (by omega) (by omega) (by omega) (by omega)
      (iTs := 94) rfl rfl (by omega) rfl
      (symA := "aes_v8_ctr32_encrypt_blocks_unroll12_eor3") (symB := "aes_v8_ctr32_encrypt_blocks")
      (oA := 5248) (oB := 7872)
      (by decide +kernel) (by decide +kernel) sym_c2 (mem_of_lookup' sym_c2)
      (by decide +kernel) (by decide +kernel) sym_c1 (mem_of_lookup' sym_c1)
      (by decide +kernel) (by decide +kernel) (fun hh => hh.symm) g.s0 _ _ m3 _ hrun (hHi _ _) hvk hCL3 cb hcb hR
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm3 ?_ ?_ ?_
    iterate 10 exact rfl
    · intro _
      exact plain g h 65916 143 rfl nr14 nr15 (by omega) (by omega) (by omega)
        (bW := 0x17ffffd2#32) (bOff := 0xffffffffffffff48#64) (by decide +kernel) rfl
        (by decide +kernel) (name := "CRYPTO_gcm128_encrypt") (by rw [henc]; exact hEnc.2) sym_enc
        (by decide +kernel) g.s0 _ _ m3 _ hrun (hHi _ _) hvk hCL3 cb hcb hR rfl rfl rfl rfl rfl rfl hm3
    · exact fun sb r ps m v ht => tail_enc g h henc hEncC sb r ps m v ht
    · intro hcfg sb r ps m v hr hh hv hc h512 q1 q3 q19 q20 q21 q22 q23 hmm
      refine bulk g h (65392 + 68) 29 rfl (cbzW := 0x35000e40) (bW := 0x1400002b)
        (cbzOff := 0x1c8#64) (bOff := 0xac#64) 65724 (by decide +kernel) rfl rfl rfl
        nr3 nr4 nr5 (by omega) (by omega) (by omega) (by omega)
        (nameG := "CRYPTO_gcm128_encrypt") (nameA := "armv8_aes_gcm_encrypt") (oG := 59840)
        (oA := 64292) (by rw [henc]; exact hEnc.2) sym_enc (by decide +kernel)
        (by rw [henc]; exact (AesGcmDebianAll.publicOk_armv8_aes_gcm_encrypt_decrypt).1.2) sym_aenc
        (by decide +kernel) sb r ps m v hr hh hv hc h512 hcfg cb hcb hR q1 q3 q19 q20 q21 q22 q23 hmm ?_
      exact fun sb r ps m v ht => tail_enc g h henc hEncC sb r ps m v ht

theorem within_rest {A B R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (A ∗ B) ∗ R) :
    m ⊨ UserSpace.within B ∗ (UserSpace.within A ∗ R) :=
  Satisfies.of_eq (within_split' h) (by ac_rfl)

/-- The `Range`s of what the function owns, from the `within` of its precondition. -/
theorem upd_rng {P : Prop} {m : Memory} {c inp out : BitVec 64} {pm : List (BitVec 8)}
    {PRep : ProvRep} {cpu : V2.Cpu} {pl : Placement} {st : GcmAbs} {io : Option Bool}
    {x o : List (BitVec 8)} {cap : BitVec 32} {s : State} {R : SepProp}
    (hP : P → o.length = x.length)
    (h : m ⊨ UserSpace.within (⌜P⌝ ∗ (c ↦ₛ pm) ∗ provEng PRep cpu pl c st ∗
      ioPre io inp out x o ∗ capRes pl cap ∗ stackFrame s 1952 ∗ roData pl) ∗ R) :
    P ∧ UserSpace.Range (c + 248#64) 712 ∧ (0 < x.length → UserSpace.Range inp x.length) ∧
      (0 < o.length → UserSpace.Range out o.length) ∧
      UserSpace.Range (s.sp - BitVec.ofNat 64 1952) 1952 ∧
      UserSpace.Range (pl.ρ "OPENSSL_armcap_P") 4 ∧ Bnd (roData pl) := by
  obtain ⟨hp, h0⟩ := within_pure (within_split' h)
  have h1 := within_rest h
  have h2 := within_rest h1
  have h3 := within_rest h2
  have h4 := within_rest h3
  have h5 := within_rest h4
  have h6 := within_rest h5
  refine ⟨hp, ?_, (rng_ioPre (hP hp) (within_split' h3)).1, (rng_ioPre (hP hp) (within_split' h3)).2,
    rng_stack (within_split' h5) (by omega), ?_, bnd_roData h6⟩
  · have h2' := within_split' h2
    unfold provEng at h2'
    obtain ⟨eb, h7⟩ := within_exists h2'
    obtain ⟨⟨hl, _⟩, h8⟩ := within_pure (within_split' h7)
    have := rng_bytes h8 (by omega)
    rwa [hl] at this
  · have := rng_bytesIn (ro := true) (a := pl.ρ "OPENSSL_armcap_P") (bs := leBytes 4 cap)
      (within_split' h4) (by rw [leBytes_length]; omega)
    rwa [leBytes_length] at this

theorem internalOk_update (Rep : GcmRep) (hG : GcmOk Rep) :
    internalOk "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]"
      (provUpdateSpec 1952 (provRepOf Rep)) := by
  have hsym : lookup "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]"
      opensslDebianAesGcmAllText.symbols = some 65344 := by decide +kernel
  refine internalOk_ofW 65344 hsym (mem_of_lookup' hsym) ?_
  intro cpu pl ex hE x R s0 hpc hrun hpreW hal hCL
  obtain ⟨pm, key, iv, A, ct, io, x, o, cap⟩ := x
  have e0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  have e1 : s0.readReg64 .x1 = s0.regs.regs 1#5 := rfl
  have e2 : s0.readReg64 .x2 = s0.regs.regs 2#5 := rfl
  have e3 : s0.readReg64 .x3 = s0.regs.regs 3#5 := rfl
  simp only [provUpdateSpec, e0, e1, e2, e3, sepConj_assoc] at hpreW
  obtain ⟨_, rE, rx, ro, rs, rcap, hro⟩ := upd_rng
    (P := BaseCpu cpu ∧ pm.length = 88 ∧ (s0.regs.regs 2#5).toNat = x.length ∧
      o.length = x.length ∧ NoSignedWrap (s0.regs.regs 1#5) x.length ∧
      (ct.getD []).length + x.length ≤ 2 ^ 36 - 32 ∧ CapSound cpu cap)
    (fun hh => hh.2.2.2.1) hpreW
  have hpre := unwithin hpreW
  clear hpreW
  simp only [sepConj_assoc] at hpre
  rw [sat_pure_sep] at hpre
  obtain ⟨⟨hbase, hpm, hlen, holen, hnw, hlim, hcap⟩, hpre⟩ := hpre
  unfold provEng at hpre
  rw [show ∀ (X : SepProp) (Z : List (BitVec 8) → SepProp) (U : SepProp),
      (X ∗ ((∃∗ b, Z b) ∗ U)) = ((∃∗ b, Z b) ∗ (X ∗ U)) from fun _ _ _ => sepConj_left_comm _ _ _,
    sepExists_sepConj, sat_sepExists] at hpre
  obtain ⟨eb, hpre⟩ := hpre
  simp only [sepConj_assoc] at hpre
  rw [sat_pure_sep] at hpre
  obtain ⟨⟨hebl, cfg, hcfgc, hRep, hks, hq⟩, hpre⟩ := hpre
  -- the pieces of the engine
  obtain ⟨q, lq⟩ := eight_bytes ((eb.drop 448).take 8) (by rw [List.length_take, List.length_drop]; omega)
  have hq2 : uAt 8 eb 448 = q.toNat := by
    rw [← uAt_take_drop 8 eb 448 8 (Nat.le_refl _), ← lq, uAt8_unpack]
  have hqq : CtrFnOk cpu pl cfg.impl q ∨ (cfg.impl = .c ∧ q = 0#64) := by
    rw [hq2, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hq
    rcases hq with hq | ⟨hi, hq0⟩
    · exact Or.inl hq
    · exact Or.inr ⟨hi, BitVec.eq_of_toNat_eq (by simpa using hq0)⟩
  have heb : eb = eb.take 448 ++ (unpack64 q ++ ((eb.drop 456).take 244 ++ eb.drop 700)) := by
    have step : ∀ (n k : Nat), (eb.drop n).take k ++ eb.drop (n + k) = eb.drop n := by
      intro n k
      rw [← List.drop_drop, List.take_append_drop]
    rw [lq, step 456 244, step 448 8, List.take_append_drop]
  have lks : ((eb.drop 456).take 244).length = 244 := by simp [hebl]
  let g : Run := ⟨pl, ex, cpu, Rep, cfg, s0, R, pm, key, iv, A, ct, io, x, o, cap, q,
    (eb.drop 456).take 244, eb.drop 700⟩
  have hrc : UserSpace.Range (g.c + 248#64) 448 := Range_mono (by simpa [g, Run.c] using rE) (by omega)
  have hrk : UserSpace.Range (g.c + 704#64) 244 := by
    have := Range_add_ofNat (by simpa [g, Run.c] using rE) (o := 456) (k := 244) (by omega)
    have e : g.c + 248#64 + BitVec.ofNat 64 456 = g.c + 704#64 := by bv_omega
    rwa [e] at this
  have h : Hyp g := ⟨hE, hG, hpm, hlen, holen, hlim, hbase, hcfgc, hcap, hks, hqq, hrc, hrk,
    rx, ro, by simpa [g] using rs, rcap, hro, by
    show (eb.drop 700).length = 12
    rw [List.length_drop]; omega, hal, hrun, hnw⟩
  have lcb : (eb.take 448).length = 448 := by rw [List.length_take]; omega
  have ebytes : ((s0.regs.regs 0#5 + 248#64) ↦ₛ eb) =
      ((g.c + 248#64) ↦ₛ eb.take 448) ∗ ((g.c + 696#64) ↦₆₄ g.q) ∗
      ((g.c + 704#64) ↦ₛ g.ks) ∗ ((g.c + 948#64) ↦ₛ g.rest) := by
    conv => lhs; rw [heb]
    rw [pointsToBytes_append, pointsToBytes_append, pointsToBytes_append, pointsTo64_eq_bytes]
    simp only [lcb, unpack64_length, lks, add_add_ofNat, Nat.reduceAdd, BitVec.add_assoc,
      BitVec.reduceAdd]
    rfl
  rw [ebytes] at hpre
  -- the stack frame
  have hm0 : s0.mem ⊨ memRegion (s0.sp - 1952#64) 1952 ∗ ((g.c ↦ₛ pm) ∗
      ((g.c + 248#64) ↦ₛ eb.take 448) ∗ ((g.c + 696#64) ↦₆₄ g.q) ∗
      ((g.c + 704#64) ↦ₛ g.ks) ∗ ((g.c + 948#64) ↦ₛ g.rest) ∗ ioPre g.io g.inp g.out g.x g.o ∗
      capRes g.pl g.cap ∗ g.D ∗ g.R) :=
    Satisfies.of_eq hpre (by simp only [stackFrame, Run.D, sepConj_assoc]; ac_rfl)
  have eT : s0.sp - 1952#64 + BitVec.ofNat 64 1888 = g.T := by
    show _ = s0.sp - 64#64
    bv_omega
  have hm1 := sat_sep_mono hm0 (memRegion_split (s0.sp - 1952#64) 1888 64 (by omega))
  rw [eT] at hm1
  have a8 : ∀ k : Nat, g.T + BitVec.ofNat 64 k + 8#64 = g.T + BitVec.ofNat 64 (k + 8) := fun k => by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  obtain ⟨w0, c0⟩ := sat_cell (b := g.T + 8#64) (k := 56) (Satisfies.of_eq hm1
    (Q := memRegion g.T 64 ∗ _) (by rw [sepConj_assoc]; exact sepConj_left_comm _ _ _)) rfl
    (by omega) rfl
  obtain ⟨w1, c1⟩ := sat_cell (b := g.T + 16#64) (k := 48) c0 rfl (by omega) (a8 8).symm
  obtain ⟨w2, c2⟩ := sat_cell (b := g.T + 24#64) (k := 40) c1 rfl (by omega) (a8 16).symm
  obtain ⟨w3, c3⟩ := sat_cell (b := g.T + 32#64) (k := 32) c2 rfl (by omega) (a8 24).symm
  obtain ⟨w4, c4⟩ := sat_cell (b := g.T + 40#64) (k := 24) c3 rfl (by omega) (a8 32).symm
  obtain ⟨w5, c5⟩ := sat_cell (b := g.T + 48#64) (k := 16) c4 rfl (by omega) (a8 40).symm
  obtain ⟨w6, c6⟩ := sat_cell (b := g.T + 56#64) (k := 8) c5 rfl (by omega) (a8 48).symm
  obtain ⟨w7, c7⟩ := sat_cell (b := g.T + 64#64) (k := 0) c6 rfl (by omega) (a8 56).symm
  have c8 : s0.mem ⊨ (g.T ↦₆₄ w0) ∗ ((g.T + 8#64) ↦₆₄ w1) ∗ ((g.T + 16#64) ↦₆₄ w2) ∗
      ((g.T + 24#64) ↦₆₄ w3) ∗ ((g.T + 32#64) ↦₆₄ w4) ∗ ((g.T + 40#64) ↦₆₄ w5) ∗
      ((g.T + 48#64) ↦₆₄ w6) ∗ ((g.T + 56#64) ↦₆₄ w7) ∗
      ((g.c + 248#64) ↦ₛ eb.take 448) ∗ ((g.c + 704#64) ↦ₛ g.ks) ∗
      ioPre g.io g.inp g.out g.x g.o ∗
      capRes g.pl g.cap ∗ memRegion (g.s0.sp - 1952#64) 1888 ∗ g.D ∗ g.Keep := by
    have e0r : memRegion (g.T + 64#64) 0 ⊢ emp := by
      refine Entails.trans (memRegion_entails_bytes _ 0 (by omega)) fun k hk => ?_
      obtain ⟨bs, hbs⟩ := hk
      obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hbs
      rw [List.eq_nil_of_length_eq_zero hl] at hb
      exact hb
    have c9 := sat_sep_mono c7 e0r
    rw [emp_sepConj] at c9
    exact Satisfies.of_eq c9 (by unfold Run.Keep; ac_rfl)
  have hfin := run_from_entry g h s0.mem hCL (eb.take 448) lcb (by simpa [g] using hRep)
    w0 w1 w2 w3 w4 w5 w6 w7 c8
  have es : mkS s0 (pl.base + BitVec.ofNat 64 65344) s0.regs.regs s0.sp s0.pstate s0.mem
      s0.vregs.regs = s0 := by
    rw [← hpc]
    exact (mkS_self s0).symm
  rw [es] at hfin
  exact hfin

end AesGcmAllProvUpd

alias AesGcmDebianAll.internalOk_generic_aes_gcm_cipher_update_of_gcmOk_dev :=
  AesGcmAllProvUpd.internalOk_update

end
end

section
open AesGcmDebianAll

theorem solution (Rep : GcmRep) (h : GcmOk Rep) :
    internalOk "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]"
      (provUpdateSpec 1952 (provRepOf Rep)) := by
  apply AesGcmDebianAll.internalOk_generic_aes_gcm_cipher_update_of_gcmOk_dev <;> assumption

end
