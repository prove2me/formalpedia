-- Prove2me | Definitions.hex_b3.hex_11.Def_DSubmissionMultiscaleBanksGreedy2
-- name    : DSubmissionMultiscaleBanksGreedy2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:12:13.07804+00:00
-- url     : https://prove2.me/theorems/b311cd83-e409-50ef-93c0-41dc613cfa4b
-- title:
--   D module Submission.Multiscale.BanksGreedy
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_b8.hex_e0.Def_DSubmissionMultiscaleSignature3
import Definitions.hex_86.hex_8e.Def_DSubmissionMultiscaleCover

set_option autoImplicit false

/-! # Greedy form and flip banks that cover every free pair

For block `i` and local difference size `s` the form bank is the greedy cover
(`Cover.greedy`) of all block difference words of weight `s` by tuples of
nonzero forms on the block, and the flip bank is the greedy cover of all
pairs (colour signature `κ`, difference set `D`, `|D| = s`) of the block by
flip strings on the block. Candidates and items are explicit lists built by
recursion over the positions (`Enum.allPi`), so the construction is
structurally recursive and computable.

Every item is covered by a `2^-s` fraction of the form candidates and by a
`2^-s/(n+1)` fraction of the flip candidates (`n` the block size), so the
greedy covers with the fuel of `Cover.greedy_covers` cover all items. Since
the flip items range over every colour signature, the flip bank contains an
admissible flip under every form tuple, in particular under the first
separating one. Hence every pair at odd distance is `Covered`.

The multiscale balanced-cover construction is from the research notes in
Joseph Bebel's Fourier repository. -/

namespace Multiscale
open OAI.PowerSaving.Binary Finset

namespace Enum

/-- All dependent functions on `Fin n` whose values are drawn from the given lists. -/
def allPi : {n : ℕ} → {α : Fin n → Type} → (∀ i, List (α i)) → List (∀ i, α i)
  | 0, _, _ => [fun i => i.elim0]
  | _ + 1, _, l => (l 0).flatMap fun x => (allPi fun i => l i.succ).map fun f => Fin.cons x f

theorem mem_allPi : ∀ {n : ℕ} {α : Fin n → Type} (l : ∀ i, List (α i)) (f : ∀ i, α i),
    f ∈ allPi l ↔ ∀ i, f i ∈ l i
  | 0, _, l, f => by
    simp only [allPi, List.mem_singleton]
    exact ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | n + 1, α, l, f => by
    simp only [allPi, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, g, hg, rfl⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hx
      · simpa using (mem_allPi (fun i => l i.succ) g).1 hg j
    · intro h
      exact ⟨f 0, h 0, Fin.tail f, (mem_allPi (fun i => l i.succ) _).2 fun j => h j.succ,
        Fin.cons_self_tail f⟩

theorem nodup_allPi : ∀ {n : ℕ} {α : Fin n → Type} (l : ∀ i, List (α i)),
    (∀ i, (l i).Nodup) → (allPi l).Nodup
  | 0, _, _, _ => List.nodup_singleton _
  | n + 1, α, l, h => by
    simp only [allPi]
    refine List.nodup_flatMap.2 ⟨fun x _ => ?_, (h 0).imp fun {a b} hab => ?_⟩
    · refine (nodup_allPi (fun i => l i.succ) fun i => h i.succ).map ?_
      intro f g hfg
      funext j
      simpa using congrFun hfg j.succ
    · intro f hfa hfb
      simp only [List.mem_map] at hfa hfb
      obtain ⟨g, -, rfl⟩ := hfa
      obtain ⟨g', -, hg'⟩ := hfb
      have := congrFun hg' 0
      simp at this
      exact hab this.symm

theorem length_allPi : ∀ {n : ℕ} {α : Fin n → Type} (l : ∀ i, List (α i)),
    (allPi l).length = ∏ i, (l i).length
  | 0, _, _ => by simp [allPi]
  | n + 1, α, l => by
    simp only [allPi, List.length_flatMap, List.length_map, length_allPi (fun i => l i.succ),
      List.map_const', List.sum_replicate, smul_eq_mul, Fin.prod_univ_succ]

/-- Filtering by a coordinatewise predicate filters every coordinate list. -/
theorem length_filter_allPi {n : ℕ} {α : Fin n → Type} (l : ∀ i, List (α i))
    (hnd : ∀ i, (l i).Nodup) (Q : ∀ i, α i → Bool) (P : (∀ i, α i) → Bool)
    (hP : ∀ f, P f = true ↔ ∀ i, Q i (f i) = true) :
    ((allPi l).filter P).length = ∏ i, ((l i).filter (Q i)).length := by
  rw [← length_allPi]
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup ((nodup_allPi l hnd).filter _)
    (nodup_allPi _ fun i => (hnd i).filter _)]
  intro f
  simp only [List.mem_filter, mem_allPi, hP]
  exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

/-- On a duplicate-free complete list, filtered length is the filtered cardinality. -/
theorem length_filter_of_complete {β : Type} [Fintype β] [DecidableEq β] (l : List β)
    (hnd : l.Nodup) (hall : ∀ x, x ∈ l) (q : β → Bool) :
    (l.filter q).length = (univ.filter fun x => q x = true).card := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext x
  simp [hall]

end Enum

namespace Shape
variable (S : Shape)

/-! ## Letters, candidates and items -/

/-- All letters of `F₂^r`, listed by recursion on the coordinates. -/
def allLetters (r : ℕ) : List (Space (Fin r)) := Enum.allPi fun _ => [0, 1]

/-- The nonzero letters. -/
def nzLetters (r : ℕ) : List (Space (Fin r)) := (allLetters r).filter fun a => decide (a ≠ 0)

theorem mem01 (x : F) : x ∈ ([0, 1] : List F) := by revert x; decide

theorem mem_allLetters {r : ℕ} (a : Space (Fin r)) : a ∈ allLetters r :=
  (Enum.mem_allPi _ _).2 fun _ => mem01 _

theorem nodup_allLetters (r : ℕ) : (allLetters r).Nodup :=
  Enum.nodup_allPi _ fun _ => by decide

theorem length_allLetters (r : ℕ) : (allLetters r).length = 2 ^ r := by
  simp [allLetters, Enum.length_allPi]

theorem mem_nzLetters {r : ℕ} (a : Space (Fin r)) : a ∈ nzLetters r ↔ a ≠ 0 := by
  simp [nzLetters, mem_allLetters]

/-- Form options at a position: nonzero letters in block `i`, zero elsewhere. -/
def formOpts (i : ℕ) (p : Fin S.L) : List (S.Letter p) :=
  if S.blk p = i then nzLetters (S.r p) else [0]

/-- Letter options at a position: every letter in block `i`, zero elsewhere. -/
def letterOpts (i : ℕ) (p : Fin S.L) : List (S.Letter p) :=
  if S.blk p = i then allLetters (S.r p) else [0]

/-- Bit options at a position: both bits in block `i`, zero elsewhere. -/
def bitOpts (i : ℕ) (p : Fin S.L) : List F := if S.blk p = i then [0, 1] else [0]

/-- Form candidates of block `i`: nonzero forms on the block, zero elsewhere. -/
def formCands (i : ℕ) : List (∀ p : Fin S.L, S.Letter p) := Enum.allPi (S.formOpts i)

/-- Form items of block `i` and size `s`: difference words supported in the block,
with support of size `s`. -/
def formItems (i s : ℕ) : List (∀ p : Fin S.L, S.Letter p) :=
  (Enum.allPi (S.letterOpts i)).filter fun z => decide ((univ.filter fun p => z p ≠ 0).card = s)

variable {S} in
/-- A form tuple separates a difference word on its support. -/
def formCovers (ℓ z : ∀ p : Fin S.L, S.Letter p) : Bool :=
  decide (∀ p, z p ≠ 0 → dot (ℓ p) (z p) = 1)

/-- Flip candidates of block `i`: flip strings on the block, zero elsewhere. -/
def flipCands (i : ℕ) : List (Fin S.L → F) := Enum.allPi (S.bitOpts i)

/-- Flip items of block `i` and size `s`: a colour signature `κ` and the indicator `δ`
of a difference set with `s` positions in the block. -/
def flipItems (i s : ℕ) : List ((Fin S.L → F) × (Fin S.L → F)) :=
  (S.flipCands i ×ˢ S.flipCands i).filter fun x =>
    decide (((S.block i).filter fun p => x.2 p = 1).card = s)

/-- A flip is admissible for the item `(κ, δ)`: the difference set red and the
balanced number of red common positions in the block. -/
def flipCovers (i : ℕ) (φ : Fin S.L → F) (x : (Fin S.L → F) × (Fin S.L → F)) : Bool :=
  decide ((∀ p ∈ S.block i, x.2 p = 1 → x.1 p + φ p = 0) ∧
    ((S.block i).filter fun p => x.2 p ≠ 1 ∧ x.1 p + φ p = 0).card =
      target (S.size i) ((S.block i).filter fun p => x.2 p = 1).card)

/-- Fuel of the form bank: `Cover.greedy_covers` with density `2^-s`. -/
def formFuel (i s : ℕ) : ℕ := 2 ^ s * (Nat.log 2 (S.formItems i s).length + 1) + 1

/-- Fuel of the flip bank: `Cover.greedy_covers` with density `2^-s/(n+1)`. -/
def flipFuel (i s : ℕ) : ℕ :=
  (S.size i + 1) * 2 ^ s * (Nat.log 2 (S.flipItems i s).length + 1) + 1

/-- The greedy banks. -/
def greedyBanks : S.Banks where
  forms i s := Cover.greedy formCovers (S.formCands i) (S.formFuel i s) (S.formItems i s)
  flips i s := Cover.greedy (S.flipCovers i) (S.flipCands i) (S.flipFuel i s) (S.flipItems i s)

/-! ## Densities -/

theorem letter_add_eq_zero__mae4c9b {α : Type} (x y : Space α) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc x = x + y + y := by rw [add_assoc, binary_cancel, add_zero]
      _ = y := by rw [h, zero_add]
  · rintro rfl; exact binary_cancel x

/-- At least half of the letters evaluate to one under a nonzero letter. -/
theorem card_univ_le_dot_one {r : ℕ} (y : Space (Fin r)) (hy : y ≠ 0) :
    (univ : Finset (Space (Fin r))).card ≤ 2 * (univ.filter fun a => dot a y = 1).card := by
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (funext h)
  have hj1 : y j = 1 := by revert hj; generalize y j = t; revert t; decide
  have hinj : (univ.filter fun a => ¬ dot a y = 1).card ≤
      (univ.filter fun a => dot a y = 1).card := by
    apply card_le_card_of_injOn (fun a => a + eu j)
    · intro a ha
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
      rw [dot_add_left, dot_eu_left, hj1]
      revert ha; generalize dot a y = t; revert t; decide
    · intro a _ b _ hab
      simpa using hab
  have := card_filter_add_card_filter_not (s := (univ : Finset (Space (Fin r))))
    (fun a => dot a y = 1)
  omega

theorem nz_le {r : ℕ} (y : Space (Fin r)) (hy : y ≠ 0) :
    (nzLetters r).length ≤
      2 * ((nzLetters r).filter fun a => decide (y ≠ 0 → dot a y = 1)).length := by
  unfold nzLetters
  rw [List.filter_filter, Enum.length_filter_of_complete _ (nodup_allLetters r) mem_allLetters,
    Enum.length_filter_of_complete _ (nodup_allLetters r) mem_allLetters]
  calc (univ.filter fun a : Space (Fin r) => decide (a ≠ 0) = true).card
      ≤ (univ : Finset (Space (Fin r))).card := card_filter_le _ _
    _ ≤ 2 * (univ.filter fun a => dot a y = 1).card := card_univ_le_dot_one y hy
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      have ha0 : a ≠ 0 := by rintro rfl; simp at ha
      simp [ha, ha0, hy]

theorem formOpts_nodup (i : ℕ) (p : Fin S.L) : (S.formOpts i p).Nodup := by
  unfold formOpts; split
  · exact (nodup_allLetters _).filter _
  · exact List.nodup_singleton _

theorem forms_dense (i s : ℕ) :
    Cover.Dense formCovers (S.formCands i) (S.formItems i s) 1 (2 ^ s) := by
  intro z hz
  simp only [formItems, List.mem_filter, decide_eq_true_eq, Enum.mem_allPi] at hz
  obtain ⟨hz1, hz2⟩ := hz
  rw [one_mul, formCands, Enum.length_allPi,
    Enum.length_filter_allPi _ (S.formOpts_nodup i)
      (fun p a => decide (z p ≠ 0 → dot a (z p) = 1)) _
      (fun ℓ => by simp only [formCovers, decide_eq_true_eq])]
  have h2 : 2 ^ s = ∏ p, if z p ≠ 0 then 2 else 1 := by
    rw [prod_ite, prod_const, prod_const_one, mul_one, hz2]
  rw [h2, ← prod_mul_distrib]
  refine Finset.prod_le_prod (fun p _ => Nat.zero_le _) fun p _ => ?_
  by_cases hzp : z p = 0
  · simp [hzp]
  · have hb : S.blk p = i := by
      by_contra hb
      have := hz1 p
      simp [letterOpts, hb] at this
      exact hzp this
    rw [if_pos hzp]
    simp only [formOpts, hb, ite_true]
    exact nz_le (z p) hzp

theorem length_flipCands (i : ℕ) : (S.flipCands i).length = 2 ^ S.size i := by
  rw [flipCands, Enum.length_allPi]
  have : ∀ p, (S.bitOpts i p).length = if S.blk p = i then 2 else 1 := by
    intro p; unfold bitOpts; split <;> rfl
  simp only [this]
  rw [prod_ite, prod_const, prod_const_one, mul_one]
  rfl

theorem nodup_flipCands (i : ℕ) : (S.flipCands i).Nodup :=
  Enum.nodup_allPi _ fun p => by unfold bitOpts; split <;> decide

theorem mem_flipCands (i : ℕ) (φ : Fin S.L → F) :
    φ ∈ S.flipCands i ↔ ∀ p, S.blk p ≠ i → φ p = 0 := by
  rw [flipCands, Enum.mem_allPi]
  refine forall_congr' fun p => ?_
  unfold bitOpts
  by_cases hb : S.blk p = i
  · simp only [hb, ne_eq, not_true_eq_false, IsEmpty.forall_iff, iff_true]; exact mem01 _
  · simp [hb]

theorem two_pow_le_choose (N : ℕ) : 2 ^ N ≤ (N + 1) * N.choose (N / 2) := by
  rw [← Nat.sum_range_choose]
  calc ∑ i ∈ range (N + 1), N.choose i ≤ (range (N + 1)).card • N.choose (N / 2) :=
        sum_le_card_nsmul _ _ _ fun i _ => Nat.choose_le_middle i N
    _ = (N + 1) * N.choose (N / 2) := by simp

theorem flips_dense (i s : ℕ) :
    Cover.Dense (S.flipCovers i) (S.flipCands i) (S.flipItems i s) 1
      ((S.size i + 1) * 2 ^ s) := by
  rintro ⟨κ, δ⟩ hx
  simp only [flipItems, List.mem_filter, decide_eq_true_eq] at hx
  obtain ⟨-, hs⟩ := hx
  set B := S.block i with hB
  set D := B.filter fun p => δ p = 1 with hD
  have hDB : D ⊆ B := filter_subset _ _
  have hsn : s ≤ S.size i := by rw [← hs]; exact card_le_card hDB
  set N := S.size i - s with hN
  have hcard : (B \ D).card = N := by rw [card_sdiff_of_subset hDB, hs]; rfl
  have hlow : N.choose (N / 2) ≤ ((S.flipCands i).filter fun φ => S.flipCovers i φ (κ, δ)).length := by
    rw [← List.toFinset_card_of_nodup ((S.nodup_flipCands i).filter _)]
    have : (powersetCard (N / 2) (B \ D)).card = N.choose (N / 2) := by
      rw [card_powersetCard, hcard]
    rw [← this]
    apply card_le_card_of_injOn
      (fun T p => if S.blk p = i then κ p + (if δ p = 1 ∨ p ∈ T then 0 else 1) else 0)
    · intro T hT
      simp only [mem_coe, mem_powersetCard] at hT
      obtain ⟨hTsub, hTc⟩ := hT
      rw [mem_coe, List.mem_toFinset, List.mem_filter, mem_flipCands]
      refine ⟨fun p hp => if_neg hp, ?_⟩
      simp only [flipCovers, decide_eq_true_eq]
      have hkk : ∀ a x : F, a + (a + x) = x := by decide
      have hmemB : ∀ p, p ∈ B ↔ S.blk p = i := fun p => by simp [hB, block]
      refine ⟨fun p hp hδ => ?_, ?_⟩
      · rw [if_pos ((hmemB p).1 hp), hkk]; simp [hδ]
      · rw [← hD, hs]
        have : (B.filter fun p => δ p ≠ 1 ∧
            κ p + (if S.blk p = i then κ p + (if δ p = 1 ∨ p ∈ T then 0 else 1) else 0) = 0)
            = T := by
          ext p
          simp only [mem_filter]
          constructor
          · rintro ⟨hp, hδ, h⟩
            rw [if_pos ((hmemB p).1 hp), hkk] at h
            by_contra hpT
            simp [hδ, hpT] at h
          · intro hpT
            have := hTsub hpT
            simp only [mem_sdiff, hD, mem_filter, not_and] at this
            obtain ⟨hp, hδ⟩ := this
            have hδ' := hδ hp
            refine ⟨hp, hδ', ?_⟩
            rw [if_pos ((hmemB p).1 hp), hkk]
            simp [hpT]
        rw [this, hTc, target, hN]
    · intro T1 h1 T2 h2 heq
      simp only [mem_coe, mem_powersetCard] at h1 h2
      ext p
      have hp := congrFun heq p
      by_cases hpD : p ∈ B \ D
      · simp only [mem_sdiff, hD, mem_filter, not_and] at hpD
        obtain ⟨hpB, hδ⟩ := hpD
        have hb : S.blk p = i := by simpa [hB, block] using hpB
        have hδ' := hδ hpB
        simp only [hb, add_right_inj, hδ', false_or, ite_true] at hp
        by_cases a1 : p ∈ T1 <;> by_cases a2 : p ∈ T2 <;> simp_all
      · constructor
        · intro h; exact absurd (h1.1 h) hpD
        · intro h; exact absurd (h2.1 h) hpD
  rw [one_mul, length_flipCands]
  calc 2 ^ S.size i = 2 ^ s * 2 ^ N := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ s * ((N + 1) * N.choose (N / 2)) := Nat.mul_le_mul_left _ (two_pow_le_choose N)
    _ ≤ 2 ^ s * ((S.size i + 1) * ((S.flipCands i).filter
          fun φ => S.flipCovers i φ (κ, δ)).length) := by
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul (by omega) hlow
    _ = _ := by ring

/-! ## Coverage -/

theorem formCands_ne_nil (hr : ∀ p, 0 < S.r p) (i : ℕ) : S.formCands i ≠ [] := by
  apply List.ne_nil_of_mem
    (a := (fun p => if S.blk p = i then (fun _ => (1 : F)) else 0 : ∀ p : Fin S.L, S.Letter p))
  rw [formCands, Enum.mem_allPi]
  intro p
  unfold formOpts
  by_cases hb : S.blk p = i
  · simp only [hb, ite_true, mem_nzLetters]
    intro h
    have := congrFun h ⟨0, hr p⟩
    simp at this
  · simp [hb]

theorem flipCands_ne_nil (i : ℕ) : S.flipCands i ≠ [] :=
  List.ne_nil_of_mem (a := 0) ((S.mem_flipCands i 0).2 fun _ _ => rfl)

theorem mem_localDiff (v w : S.Label) (i : ℕ) (p : Fin S.L) :
    p ∈ S.localDiff v w i ↔ v p ≠ w p ∧ S.blk p = i := by
  simp [localDiff, diff, block]

/-- Every pair is covered by the greedy banks (no parity needed). -/
theorem greedyBanks_covered_all (hr : ∀ p, 0 < S.r p) (v w : S.Label) :
    S.greedyBanks.Covered v w := by
  intro i
  set D := S.localDiff v w i with hD
  -- the form bank
  let z : ∀ p : Fin S.L, S.Letter p := fun p => if S.blk p = i then v p + w p else 0
  have hzD : ∀ p, z p ≠ 0 ↔ p ∈ D := by
    intro p
    rw [hD, mem_localDiff]
    by_cases hb : S.blk p = i
    · simp [z, hb, letter_add_eq_zero__mae4c9b]
    · simp [z, hb]
  have hz : z ∈ S.formItems i D.card := by
    simp only [formItems, List.mem_filter, Enum.mem_allPi, decide_eq_true_eq]
    refine ⟨fun p => ?_, ?_⟩
    · unfold letterOpts
      by_cases hb : S.blk p = i
      · simp only [hb, ite_true]; exact mem_allLetters _
      · simp [z, hb]
    · congr 1
      ext p
      simp [hzD p]
  obtain ⟨ℓ, hℓ, hcov⟩ := Cover.greedy_covers formCovers (S.formCands i) (S.formItems i D.card)
    1 (2 ^ D.card) one_pos (S.formCands_ne_nil hr i) (S.forms_dense i D.card) z hz
  rw [Nat.div_one] at hℓ
  have hsome : (S.greedyBanks.firstForm v w i).isSome := by
    unfold Banks.firstForm
    rw [List.findIdx?_isSome, List.any_eq_true]
    refine ⟨ℓ, hℓ, ?_⟩
    simp only [formCovers, decide_eq_true_eq] at hcov
    rw [decide_eq_true_eq]
    intro p hp
    have h1 := hcov p ((hzD p).2 hp)
    have hb := ((S.mem_localDiff v w i p).1 hp).2
    simpa [z, hb] using h1
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨k, hk, ?_⟩
  -- the flip bank, under whatever form tuple was selected
  set ℓ₀ := S.greedyBanks.formAt i D.card k
  let κ : Fin S.L → F := fun p => if S.blk p = i then dot (ℓ₀ p) (v p) else 0
  let δ : Fin S.L → F := fun p => if p ∈ D then 1 else 0
  have hDB : ∀ p ∈ D, S.blk p = i := fun p hp => ((S.mem_localDiff v w i p).1 hp).2
  have hmemB : ∀ p, p ∈ S.block i ↔ S.blk p = i := fun p => by simp [block]
  have hδD : (S.block i).filter (fun p => δ p = 1) = D := by
    ext p
    by_cases hp : p ∈ D
    · simp [δ, hp, (hmemB p).2 (hDB p hp)]
    · simp [δ, hp]
  have hx : (κ, δ) ∈ S.flipItems i D.card := by
    simp only [flipItems, List.mem_filter, List.mem_product, mem_flipCands,
      decide_eq_true_eq]
    refine ⟨⟨fun p hp => by simp [κ, hp], fun p hp => ?_⟩, by rw [hδD]⟩
    have : p ∉ D := fun h => hp (hDB p h)
    simp [δ, this]
  obtain ⟨φ, hφ, hcφ⟩ := Cover.greedy_covers (S.flipCovers i) (S.flipCands i)
    (S.flipItems i D.card) 1 _ one_pos (S.flipCands_ne_nil i) (S.flips_dense i D.card) (κ, δ) hx
  rw [Nat.div_one] at hφ
  unfold Banks.firstFlip
  rw [List.findIdx?_isSome, List.any_eq_true]
  refine ⟨φ, hφ, ?_⟩
  simp only [flipCovers, decide_eq_true_eq] at hcφ
  obtain ⟨h1, h2⟩ := hcφ
  rw [hδD] at h2
  rw [decide_eq_true_eq]
  refine ⟨fun p hp => ?_, ?_⟩
  · have := h1 p ((hmemB p).2 (hDB p hp)) (by simp [δ, hp])
    simpa [Colouring.colour, κ, hDB p hp] using this
  · rw [← h2]
    have hset : ((S.block i \ D).filter fun p => Colouring.colour ⟨ℓ₀, φ⟩ p (v p) = 0) =
        (S.block i).filter (fun p => δ p ≠ 1 ∧ κ p + φ p = 0) := by
      ext p
      rw [mem_filter, mem_sdiff, mem_filter]
      simp only [Colouring.colour]
      constructor
      · rintro ⟨⟨hpB, hpD⟩, h⟩
        refine ⟨hpB, by simp [δ, hpD], ?_⟩
        simpa [κ, (hmemB p).1 hpB] using h
      · rintro ⟨hpB, hδ, h⟩
        have hpD : p ∉ D := fun h' => hδ (by simp [δ, h'])
        refine ⟨⟨hpB, hpD⟩, ?_⟩
        simpa [κ, (hmemB p).1 hpB] using h
    rw [hset]

/-- Every pair at odd distance is covered by the greedy banks. -/
theorem greedyBanks_covered (hr : ∀ p, 0 < S.r p) :
    ∀ v w : S.Label, Odd (S.diff v w).card → S.greedyBanks.Covered v w :=
  fun v w _ => S.greedyBanks_covered_all hr v w

/-! ## Bank sizes and shapes -/

theorem log_le_of_le {n R : ℕ} (h : n ≤ 2 ^ R) : Nat.log 2 n ≤ R :=
  (Nat.log_mono_right h).trans (Nat.log_pow (by norm_num) R).le

theorem length_formItems_le (i s : ℕ) :
    (S.formItems i s).length ≤ 2 ^ ∑ p ∈ S.block i, S.r p := by
  refine (List.length_filter_le _ _).trans (le_of_eq ?_)
  rw [Enum.length_allPi]
  have : ∀ p, (S.letterOpts i p).length = if S.blk p = i then 2 ^ S.r p else 1 := by
    intro p; unfold letterOpts; split
    · exact length_allLetters _
    · rfl
  simp only [this]
  rw [prod_ite, prod_const_one, mul_one, prod_pow_eq_pow_sum]
  rfl

theorem length_flipItems_le (i s : ℕ) : (S.flipItems i s).length ≤ 2 ^ (2 * S.size i) := by
  refine (List.length_filter_le _ _).trans (le_of_eq ?_)
  rw [List.length_product, length_flipCands, two_mul, pow_add]

/-- Form banks: at most `2^s (Σ_{p ∈ block i} r_p + 1) + 1` tuples. -/
theorem greedyBanks_forms_length (i s : ℕ) :
    (S.greedyBanks.forms i s).length ≤ 2 ^ s * (∑ p ∈ S.block i, S.r p + 1) + 1 := by
  refine (Cover.greedy_length _ _ _ _).trans ?_
  unfold formFuel
  have := log_le_of_le (S.length_formItems_le i s)
  gcongr

/-- Flip banks: at most `(n + 1) 2^s (2n + 1) + 1` strings for a block of size `n`. -/
theorem greedyBanks_flips_length (i s : ℕ) :
    (S.greedyBanks.flips i s).length ≤ (S.size i + 1) * 2 ^ s * (2 * S.size i + 1) + 1 := by
  refine (Cover.greedy_length _ _ _ _).trans ?_
  unfold flipFuel
  have := log_le_of_le (S.length_flipItems_le i s)
  gcongr

/-- Bank form tuples are nonzero on their block and zero elsewhere. -/
theorem greedyBanks_forms_mem (i s : ℕ) :
    ∀ ℓ ∈ S.greedyBanks.forms i s, ∀ p, (S.blk p = i → ℓ p ≠ 0) ∧ (S.blk p ≠ i → ℓ p = 0) := by
  intro ℓ hℓ p
  have h := (Enum.mem_allPi _ _).1 (Cover.greedy_mem _ _ _ _ ℓ hℓ) p
  unfold formOpts at h
  by_cases hb : S.blk p = i
  · simp only [hb, ite_true, mem_nzLetters] at h
    exact ⟨fun _ => h, fun h' => absurd hb h'⟩
  · simp only [hb, ite_false, List.mem_singleton] at h
    exact ⟨fun h' => absurd h' hb, fun _ => h⟩

/-- Bank flips vanish outside their block. -/
theorem greedyBanks_flips_mem (i s : ℕ) :
    ∀ φ ∈ S.greedyBanks.flips i s, ∀ p, S.blk p ≠ i → φ p = 0 := fun φ hφ =>
  (S.mem_flipCands i φ).1 (Cover.greedy_mem _ _ _ _ φ hφ)

end Shape
end Multiscale


