-- Prove2me | solution 1 for DRE.quadraticLower
-- status  : ACCEPTED   (prove)
-- author  : @Marshall
-- created : 2026-12-11T16:30:17.386703+00:00
-- url     : https://prove2.me/submissions/9731daa6-f400-4e19-bf8b-13b4368e2287

import Definitions.hex_a3.hex_52.Def_DRE_Model

/-!
# A quadratic lower bound with unequal sender widths

Mission proposed by Marshall Ball, Vladimir Podolskii, and Morgan Prior.
This proof uses the local labels of Holmgren and Wu, *Improved lower bounds
for decomposable randomized encoding*, §3. To charge the sum of heterogeneous
widths, we separate low-width matrix entries from rows or columns with an
expensive sender.

An address chooses a matrix. A single marked row and a single marked column
query an entry. When all query bits are zero, every address gives output zero.
Privacy aligns these centers to one transcript. Each cheap sender's alternative
message can be padded to the common label width. An expensive sender receives
an injective tag, so its row or column can be written literally in the counted
description. Extra parties, when present, are ignored by the function.
-/

namespace DRE.QuadraticBaseline
open TightPrivate.SharingAndMessages

/-- Complement the input bits held by a selected set of senders. -/
def flipAt {n : ℕ} (x : Inputs n 1) (S : Set (Fin n)) [DecidablePred (· ∈ S)] :
    Inputs n 1 := fun i j => if i ∈ S then !(x i j) else x i j

/-- On each nonempty output fiber a perfect protocol admits a common anchor
transcript. From each input in that fiber, one alternative symbol per sender
suffices to recover every translated truth-table entry by the same decoder. -/
theorem fiber_local_labels {n : ℕ} {f : Task n 1} {P : PSM n 1}
    (h : P.Perfect f) (x₀ : Inputs n 1) :
    ∃ anchor : Transcript P.width, ∀ x, f x = f x₀ →
      ∃ label : Transcript P.width, ∀ (S : Set (Fin n)) [DecidablePred (· ∈ S)],
        P.decode (fun i => if i ∈ S then label i else anchor i) = f (flipAt x S) := by
  classical
  obtain ⟨r₀, hr₀⟩ := P.coins.law.support_nonempty
  refine ⟨P.transcript x₀ r₀, ?_⟩
  intro x hx
  have hm : P.transcript x₀ r₀ ∈ (P.coins.law.map (P.transcript x₀)).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨r₀, hr₀, rfl⟩
  rw [← h.2 x x₀ hx] at hm
  obtain ⟨r, hr, heq⟩ := (PMF.mem_support_map_iff _ _ _).1 hm
  refine ⟨fun i => P.send i (fun j => !(x i j)) r, ?_⟩
  intro S inst
  have htrans : P.transcript (flipAt x S) r =
      fun i => if i ∈ S then P.send i (fun j => !(x i j)) r else P.transcript x₀ r₀ i := by
    funext i
    by_cases hi : i ∈ S
    · have hword : flipAt x S i = fun j => !(x i j) := by
        funext j
        simp [flipAt, hi]
      simp [PSM.transcript, hword, hi]
    · have hword : flipAt x S i = x i := by
        funext j
        simp [flipAt, hi]
      simpa [PSM.transcript, hword, hi] using congrFun heq i
  rw [← htrans]
  exact h.1 _ _ hr

/-- A family of square Boolean matrices, indexed by a center. -/
abbrev Panels (centers side : ℕ) := Fin centers → Fin side → Fin side → Bool

/-- Exceptional rows and columns are stored verbatim. The other entries are recovered
from bounded row and column labels and one decoder shared by all centers. -/
def CoverPanels {centers side : ℕ} (e w : ℕ) (G : Panels centers side) : Prop :=
  ∃ (rTag cTag : Fin side → Option (Fin e))
    (rRaw : Fin centers → Fin e → Fin side → Bool)
    (cRaw : Fin centers → Fin side → Fin e → Bool)
    (row col : Fin centers → Fin side → Word w)
    (D : Fin side → Fin side → Word w → Word w → Bool), ∀ a i j,
      (match rTag i, cTag j with
       | some t, _ => rRaw a t j
       | none, some t => cRaw a i t
       | none, none => D i j (row a i) (col a j)) = G a i j

private abbrev Tag (s k : ℕ) := Fin s → Option (Fin k)
private abbrev Rows (t k s : ℕ) := Fin t → Fin k → Fin s → Bool
private abbrev DecTab (s k : ℕ) := Fin s → Fin s → Word k → Word k → Bool
private abbrev Data (t s k : ℕ) :=
  Tag s k × Tag s k × Rows t k s × Rows t s k × Rows t s k × Rows t s k × DecTab s k

set_option synthInstance.maxSize 4096 in
private theorem cover_count (t s k : ℕ)
    (h : 2 * s * k + 4 * t * s * k + s^2 * (2^k)^2 < t*s^2) :
    ∃ G : Panels t s, ¬ CoverPanels k k G := by
  classical
  let read : Data t s k → Panels t s := fun ⟨rt, ct, rr, cr, row, col, D⟩ a i j =>
    match rt i, ct j with
    | some v, _ => rr a v j
    | none, some v => cr a i v
    | none, none => D i j (row a i) (col a j)
  by_contra! hall
  have onto : Function.Surjective read := by
    intro G
    obtain ⟨rt, ct, rr, cr, row, col, D, hd⟩ := hall G
    exact ⟨(rt, ct, rr, cr, row, col, D), funext fun a => funext fun i => funext fun j => hd a i j⟩
  have hcard := Fintype.card_le_of_surjective read onto
  have hTag : Fintype.card (Tag s k) ≤ 2^(s*k) := by
    simp only [Tag, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    rw [Nat.mul_comm s k, Nat.pow_mul]
    exact Nat.pow_le_pow_left (show k + 1 ≤ 2^k from Nat.lt_two_pow_self) _
  have hR (a b c : ℕ) : Fintype.card (Rows a b c) = 2^(a*b*c) := by
    simp only [Rows, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← Nat.pow_mul]
    congr 1
    ring
  have hD : Fintype.card (DecTab s k) = 2^(s^2*(2^k)^2) := by
    simp only [DecTab, Word, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← Nat.pow_mul]
    congr 1
    ring
  change Fintype.card (Rows t s s) ≤ Fintype.card (Data t s k) at hcard
  simp only [Data, Fintype.card_prod, hR, hD] at hcard
  have hu := hcard.trans (Nat.mul_le_mul hTag (Nat.mul_le_mul hTag (Nat.le_refl _)))
  simp only [← Nat.pow_add] at hu
  have ex := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hu
  nlinarith

/-- There are too few descriptions, even after allowing k exceptional rows and
k exceptional columns and charging nothing for the Boolean values they reveal
beyond their storage in the description. -/
theorem hard_cover_panels (k : ℕ) (hk : 0 < k) :
    ∃ G : Panels (2^(4*k)) (16*k), ¬ CoverPanels k k G := by
  apply cover_count
  have hfour : 4 ≤ (2:ℕ)^(2*k) := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 2*k by omega)
  have heq : (2:ℕ)^(4*k) = (2^(2*k))^2 := by rw [← Nat.pow_mul]; congr 1; ring
  have heq' : ((2:ℕ)^k)^2 = 2^(2*k) := by rw [← Nat.pow_mul, Nat.mul_comm]
  rw [heq, heq']
  have hscale : 2^(2*k) * k^2 * 4 ≤ ((2:ℕ)^(2*k))^2 * k^2 := by
    nlinarith [Nat.mul_le_mul_left (2^(2*k) * k^2) hfour]
  nlinarith [pow_pos hk 2, Nat.mul_le_mul_left (k*k) hfour]

namespace Quadratic

private abbrev Site (s d : ℕ) := (Fin s ⊕ Fin s) ⊕ Fin d
private abbrev row {s d : ℕ} (i : Fin s) : Site s d := .inl (.inl i)
private abbrev col {s d : ℕ} (j : Fin s) : Site s d := .inl (.inr j)
private abbrev addr {s d : ℕ} (u : Fin d) : Site s d := .inr u

private noncomputable def place {s d n : ℕ} (h : s + s + d ≤ n) : Site s d ↪ Fin n :=
  (Fintype.equivFin (Site s d)).toEmbedding.trans
    (Fin.castLEEmb (by simpa [Site, Fintype.card_sum] using h))

private noncomputable def centerEquiv (d : ℕ) : Word d ≃ Fin (2 ^ d) :=
  Fintype.equivOfCardEq (by simp [Word])

private noncomputable def base {s d n : ℕ} (h : s + s + d ≤ n)
    (a : Fin (2^d)) : Inputs n 1 :=
  fun i _ => Function.extend (place h) (Sum.elim (fun _ => false) ((centerEquiv d).symm a))
    (fun _ => false) i

@[simp] private theorem base_place {s d n : ℕ} (h : s + s + d ≤ n)
    (a : Fin (2^d)) (u : Site s d) (bit : Fin 1) :
    base h a (place h u) bit = Sum.elim (fun _ => false) ((centerEquiv d).symm a) u := by
  exact Function.Injective.extend_apply (place h).injective _ _ _

private noncomputable def marked {s : ℕ} (v : Fin s → Bool) : Option (Fin s) :=
  if hv : ∃ i, v i = true then some (Classical.choose hv) else none

@[simp] private theorem marked_zero {s : ℕ} : marked (fun _ : Fin s => false) = none := by
  simp [marked]

@[simp] private theorem marked_single {s : ℕ} (i : Fin s) :
    marked (fun j => decide (j = i)) = some i := by
  classical
  have hi : ∃ j : Fin s, decide (j = i) = true := ⟨i, by simp⟩
  simp only [marked, dif_pos hi]
  exact congrArg some (of_decide_eq_true hi.choose_spec)

private noncomputable def queryTask {s d n : ℕ} (h : s+s+d ≤ n)
    (G : Panels (2^d) s) : Task n 1 := fun x =>
  match marked (fun i => x (place h (row i)) 0), marked (fun j => x (place h (col j)) 0) with
  | some i, some j => G (centerEquiv d (fun k => x (place h (addr k)) 0)) i j
  | _, _ => false

@[simp] private theorem queryTask_base {s d n : ℕ} (h : s+s+d ≤ n)
    (G : Panels (2^d) s) (a : Fin (2^d)) : queryTask h G (base h a) = false := by
  simp [queryTask]

private theorem row_ne_col {s d n : ℕ} (h : s+s+d ≤ n) (i j : Fin s) :
    place h (row i) ≠ place h (col j) := by
  intro he
  simpa using (place h).injective he

private theorem queryTask_flip {s d n : ℕ} (h : s+s+d ≤ n)
    (G : Panels (2^d) s) (a : Fin (2^d)) (i j : Fin s) :
    queryTask h G (flipAt (base h a) {place h (row i), place h (col j)}) = G a i j := by
  classical
  let S : Set (Fin n) := {place h (row i), place h (col j)}
  have hr : (fun u : Fin s => flipAt (base h a) S (place h (row u)) 0) =
      fun u => decide (u=i) := by
    funext u
    simp [S, flipAt, EmbeddingLike.apply_eq_iff_eq]
  have hc : (fun u : Fin s => flipAt (base h a) S (place h (col u)) 0) =
      fun u => decide (u=j) := by
    funext u
    simp [S, flipAt, EmbeddingLike.apply_eq_iff_eq]
  have ha : (fun u : Fin d => flipAt (base h a) S (place h (addr u)) 0) =
      (centerEquiv d).symm a := by
    funext u
    simp [S, flipAt, EmbeddingLike.apply_eq_iff_eq]
  change queryTask h G (flipAt (base h a) S) = _
  simp only [queryTask, hr, hc, ha, marked_single, Equiv.apply_symm_apply]

private def repack {w : ℕ} (k : ℕ) (v : Word w) : Word k :=
  fun t => if h : t.val < w then v ⟨t.val, h⟩ else false

private theorem repack_cancel {w k : ℕ} (hw : w ≤ k) (v : Word w) :
    repack w (repack k v) = v := by
  funext t
  simp [repack, t.isLt, t.isLt.trans_le hw]

private theorem label_box {s d n : ℕ} (h : s+s+d ≤ n)
    (G : Panels (2^d) s) (P : PSM n 1) (hp : P.Perfect (queryTask h G)) :
    ∃ (anchor : Transcript P.width) (label : Fin (2^d) → Transcript P.width),
      ∀ a i j, P.decode (Function.update (Function.update anchor (place h (row i))
        (label a (place h (row i)))) (place h (col j)) (label a (place h (col j)))) = G a i j := by
  classical
  have ht : 0 < 2^d := by positivity
  obtain ⟨anchor, hanchor⟩ := fiber_local_labels hp (base h ⟨0, ht⟩)
  have hl (a : Fin (2^d)) := hanchor (base h a) (by simp)
  choose label hs using hl
  refine ⟨anchor, label, ?_⟩
  intro a i j
  let r := place h (row i)
  let c := place h (col j)
  have hrc : r ≠ c := row_ne_col h i j
  have he : Function.update (Function.update anchor r (label a r)) c (label a c) =
      fun u => if u ∈ ({r,c} : Set (Fin n)) then label a u else anchor u := by
    funext u
    by_cases hur : u = r
    · subst u
      simp [hrc]
    · by_cases huc : u = c
      · subst u
        simp
      · simp [hur, huc]
  rw [he, hs]
  exact queryTask_flip h G a i j

private theorem cheap_decoder {s d n : ℕ} (h : s+s+d ≤ n)
    (G : Panels (2^d) s) (P : PSM n 1) (hp : P.Perfect (queryTask h G)) (k : ℕ) :
    ∃ (rowL colL : Fin (2^d) → Fin s → Word k)
      (D : Fin s → Fin s → Word k → Word k → Bool),
      ∀ a i j, P.width (place h (row i)) ≤ k → P.width (place h (col j)) ≤ k →
          D i j (rowL a i) (colL a j) = G a i j := by
  classical
  obtain ⟨anchor, labels, hbox⟩ := label_box h G P hp
  refine ⟨fun a i => repack k (labels a (place h (row i))),
          fun a j => repack k (labels a (place h (col j))),
          fun i j x y => P.decode
            (Function.update (Function.update anchor (place h (row i)) (repack _ x))
              (place h (col j)) (repack _ y)), ?_⟩
  intro a i j hi hj
  simpa only [repack_cancel hi, repack_cancel hj] using hbox a i j


private theorem tag_expensive {s n k : ℕ} (pool : Fin s ↪ Fin n) (W : Fin n → ℕ)
    (hb : ∑ i, W i < k*k) :
    ∃ tag : Fin s → Option (Fin k), (∀ i, tag i = none → W (pool i) ≤ k) ∧
      ∀ i j t, tag i = some t → tag j = some t → i = j := by
  classical
  let B := {i : Fin s // k < W (pool i)}
  let emb : B ↪ Fin n := (Function.Embedding.subtype _).trans pool
  have small : Fintype.card B ≤ k := by
    have hc : Fintype.card B * (k+1) ≤ ∑ i, W i := calc
      Fintype.card B * (k+1) = ∑ _ : B, (k+1) := by simp
      _ ≤ ∑ i : B, W (emb i) := Finset.sum_le_sum fun i _ => i.property
      _ = ∑ u ∈ Finset.univ.map emb, W u := (Finset.sum_map _ _ _).symm
      _ ≤ ∑ i, W i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    by_contra! hn
    nlinarith [Nat.mul_le_mul (show k ≤ Fintype.card B by omega) (show k ≤ k+1 by omega)]
  let number : B ↪ Fin k := (Fintype.equivFin B).toEmbedding.trans (Fin.castLEEmb small)
  let tag (i : Fin s) : Option (Fin k) :=
    if hi : k < W (pool i) then some (number ⟨i, hi⟩) else none
  refine ⟨tag, ?_, ?_⟩
  · intro i hi
    by_contra! he
    simp [tag, he] at hi
  · intro i j t hi hj
    by_cases hbi : k < W (pool i)
    · by_cases hbj : k < W (pool j)
      · simp only [tag, dif_pos hbi, Option.some.injEq] at hi
        simp only [tag, dif_pos hbj, Option.some.injEq] at hj
        exact congrArg Subtype.val (number.injective (hi.trans hj.symm))
      · simp [tag, hbj] at hj
    · simp [tag, hbi] at hi

private noncomputable def recoverRaw {s k : ℕ} (tag : Fin s → Option (Fin k))
    (values : Fin s → Bool) (t : Fin k) : Bool :=
  decide (∃ i, tag i = some t ∧ values i = true)

private theorem recoverRaw_eq {s k : ℕ} {tag : Fin s → Option (Fin k)}
    (hinj : ∀ i j t, tag i = some t → tag j = some t → i = j)
    (values : Fin s → Bool) (i : Fin s) (t : Fin k) (hi : tag i = some t) :
    recoverRaw tag values t = values i := by
  classical
  have heq : (∃ j, tag j = some t ∧ values j = true) ↔ values i = true := by
    constructor
    · rintro ⟨j, hj, hv⟩
      simpa only [hinj j i t hj hi] using hv
    · exact fun hv => ⟨i, hi, hv⟩
  simp [recoverRaw, heq]


private theorem cover_of_small {s d n k : ℕ} (h : s+s+d ≤ n)
    (G : Panels (2^d) s) (P : PSM n 1) (hp : P.Perfect (queryTask h G))
    (hb : ∑ i, P.width i < k*k) : CoverPanels k k G := by
  classical
  let rows : Fin s ↪ Fin n := ⟨fun i => place h (row i), by
    intro i j he
    simpa using (place h).injective he⟩
  let cols : Fin s ↪ Fin n := ⟨fun i => place h (col i), by
    intro i j he
    simpa using (place h).injective he⟩
  obtain ⟨rt, hr, r_inj⟩ := tag_expensive rows P.width hb
  obtain ⟨ct, hc, c_inj⟩ := tag_expensive cols P.width hb
  obtain ⟨rl, cl, D, hD⟩ := cheap_decoder h G P hp k
  refine ⟨rt, ct, fun a t j => recoverRaw rt (fun i => G a i j) t,
    fun a i t => recoverRaw ct (G a i) t, rl, cl, D, ?_⟩
  intro a i j
  cases ri : rt i with
  | some t => exact recoverRaw_eq r_inj _ i t ri
  | none =>
    cases cj : ct j with
    | some t => exact recoverRaw_eq c_inj _ j t cj
    | none => exact hD a i j (hr i ri) (hc j cj)

end Quadratic

/-- Some n-bit Boolean function requires at least n² / 5184 total bits for
every n ≥ 36, even when sender widths differ and coin probabilities are arbitrary.
The hard truth table is selected before the protocol. -/
theorem quadratic_lower : DRE.Lower (fun n => n^2) := by
  refine ⟨5184, 36, by decide, ?_⟩
  intro n hn
  let k := n / 36
  have hk : 0 < k := by dsimp [k]; omega
  have hsites : 16*k + 16*k + 4*k ≤ n := by dsimp [k]; omega
  obtain ⟨G, hG⟩ := hard_cover_panels k hk
  refine ⟨Quadratic.queryTask hsites G, ?_⟩
  rintro b ⟨P, _, hp, hb⟩
  have hcost : k*k ≤ b := by
    by_contra! hs
    exact hG (Quadratic.cover_of_small hsites G P hp (hb.trans_lt hs))
  have hn72 : n ≤ 72*k := by dsimp [k]; omega
  calc
    n^2 ≤ (72*k)^2 := Nat.pow_le_pow_left hn72 2
    _ = 5184*(k*k) := by ring
    _ ≤ 5184*b := Nat.mul_le_mul_left _ hcost

end DRE.QuadraticBaseline

theorem solution : DRE.Lower (fun n => n^2) := DRE.QuadraticBaseline.quadratic_lower
