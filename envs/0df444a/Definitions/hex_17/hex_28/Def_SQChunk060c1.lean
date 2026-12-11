-- Prove2me | Definitions.hex_17.hex_28.Def_SQChunk060c1
-- name    : SQChunk060c1
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:58:07.890726+00:00
-- url     : https://prove2.me/theorems/17284737-b788-5e46-b53b-d408dce0ad7e
-- title:
--   SQChunk060c1
-- statement:
--   SQChunk060c1 is a continuation chunk in the square-exponent matrix development, following the published chunk 059b. It continues the same statements and proofs as the staged 060a development, importing the published 059b predecessor.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/060c1/chunk_060c1.lean (gate run202 poster).

import Definitions.hex_07.hex_27.Def_SQChunk059b
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Assembly.Fragments -/

section
/-! Truncate or zero-extend little-endian addresses. -/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Intervals
open Coloring

private def resize : (n m : ℕ) → Val (word n) → Val (word m)
  | 0, m, _ => Lookup.bits m 0
  | _ + 1, 0, _ => ()
  | n + 1, m + 1, x => (x.1, resize n m x.2)

private theorem resize_value (n m : ℕ) (x : Val (word n)) :
    Lookup.value m (resize n m x) = Lookup.value n x % 2 ^ m := by
  induction n generalizing m with
  | zero => simp [resize, Lookup.value_bits, Lookup.value]
  | succ n ih =>
    cases m with
    | zero => simp [Lookup.value, Nat.mod_one]
    | succ m =>
      have hh := Nat.mod_add_div (Lookup.value n x.2) (2 ^ m)
      rw [← ih] at hh
      have e : Lookup.value (n + 1) x = Lookup.value (m + 1) (resize (n + 1) (m + 1) x) +
          2 ^ (m + 1) * (Lookup.value n x.2 / 2 ^ m) := by
        change x.1.toNat + 2 * Lookup.value n x.2 =
          x.1.toNat + 2 * Lookup.value m (resize n m x.2) + _
        rw [pow_succ']
        nlinarith only [hh]
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Control.value_lt _ _)]

variable (F : Type) [Field F]

private theorem resize_net (n m : ℕ) : DNet F (word n) (word m) (resize n m) (n + m) := by
  induction n generalizing m with
  | zero => simpa [resize] using Lookup.const_net F (word m) (Lookup.bits m 0)
  | succ n ih =>
    cases m with
    | zero => have h := DNet.discard F (word (n + 1)); rw [wd_word] at h; exact h
    | succ m => exact ((DNet.id F .bit).par (ih m)).mono (by simp [wd]; omega)

theorem cheap_shrink {n m t : ℕ} (hn : n ≤ t) (hm : m ≤ t) :
    Cheap F 0 t (.addr n) (.addr m) (shrink m) 2 := by
  refine ⟨n + m, ?_, by simp; ring_nf; omega⟩
  apply Circuit.of_dnet (.refl _) (.refl _) (resize_net F n m)
  intro x
  simp only [Equiv.coe_refl, Function.comp_id]
  rw [decode_addr, ← code_addr]
  congr 1
  exact Fin.ext (resize_value n m x)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Intervals
end

/-! Read both endpoints in the port table, then expand each dyadic level in parallel. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring

namespace Peers
variable {p q : ℕ}

abbrev desc (R : Format) := Format.pair .bit (.pair R R)

def indexRow {R : Format} (v : R.obj → B q) (x : (desc R).obj) : (row q).obj :=
  (x.1, v x.2.1, v x.2.2)

def decode {R : Format} (v : R.obj → B q) (x : B p → (desc R).obj) := eval (indexRow v ∘ x)

def height (p q : ℕ) (R : Format) := max p (max q R.width)
def width (p q : ℕ) (R : Format) := height p q R + 3 * q + 1

theorem zipper (F : Type) [Field F] (p : ℕ) {n t : ℕ} (hp : p ≤ n)
    (A D : Format) (h : A.width + D.width ≤ (100 + t) ^ 2) :
    Cheap F n t (.pair (.vec p A) (.vec p D)) (.vec p (.pair A D))
      (fun x i => (x.1 i, x.2 i)) 4 := by
  have hw : (Format.pair (.vec p A) (.vec p D)).width ≤ 2 ^ p * (100 + t) ^ 2 := by
    rw [Format.width_pair, Format.width_vec, Format.width_vec, ← mul_add]
    exact Nat.mul_le_mul_left _ h
  exact lift F (Cheap.id F hw).zip hp

private theorem index_rows (F : Type) [Field F] (p : ℕ) (R : Format) (v : R.obj → B q) :
    ∀ (n t : ℕ), p ≤ n → max p R.width ≤ n → max p R.width + q + 1 ≤ t →
    Cheap F n t (.vec p (desc R)) (.vec p (row q)) (fun x => indexRow v ∘ x) 25 := by
  intro n t hp hv hu
  have hr : R.width ≤ t := by omega
  have hd : (desc R).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp [desc]; ring_nf; omega
  have h := Cheap.id F hd
  have flag₀ := Cheap.map (h := p) (A := desc R) (D := .bit) (fun _ z => z.1) (fun _ => h.fst)
  have src₀ := Cheap.map (h := p) (A := desc R) (D := R) (fun _ z => z.2.1) (fun _ => h.snd.fst)
  have dst₀ := Cheap.map (h := p) (A := desc R) (D := R) (fun _ z => z.2.2) (fun _ => h.snd.snd)
  have tab := (lift F (cheap_table F p R v) hv).widen hu
  have src := (lift F src₀ hp).comp tab
  have dst := (lift F dst₀ hp).comp tab
  have hq : q ≤ t := by omega
  have both := (src.pair dst).comp (zipper F p (t := t) hp (.addr q) (.addr q)
    (by simp; ring_nf; omega))
  have rows := ((lift F flag₀ hp).pair both).comp (zipper F p (t := t) hp .bit
    (.pair (.addr q) (.addr q)) (by simp; ring_nf; omega))
  have result := rows.mono (d := 25) (by decide)
  exact result

theorem cheap_decode (F : Type) [Field F] (p : ℕ) (R : Format) (v : R.obj → B q) :
    Cheap F (height p q R) (width p q R) (.vec p (desc R)) (Perm q) (decode v) 111 := by
  let n := height p q R
  let t := width p q R
  have hq : max p q ≤ n := by unfold n height; omega
  have rows := index_rows F p R v n t (le_max_left _ _) (by unfold n height; omega)
    (by unfold t width height; omega)
  have endp := (lift F (cheap F p q) hq).widen (show max p q + 3 * q ≤ t by
    change _ ≤ n + 3 * q + 1; omega)
  have hr := (rows.comp endp).mono (d := 111) (by decide)
  rw [show eval ∘ (fun x : B p → (desc R).obj => indexRow v ∘ x) = decode v from rfl] at hr
  exact hr

end Peers

namespace Channels
variable {A D : Format} (S : Channels A D) (n : S.Levels → ℕ) (R : S.Levels → Format)

abbrev commands := Fmt.pi (fun i => .vec (n i) (Peers.desc (R i)))
abbrev peers := Fmt.pi (fun i => Perm (S.count i))

def readCommands (v : ∀ i, (R i).obj → B (S.count i)) (x : (S.commands n R).obj) : S.peers.obj :=
  fun i => Peers.decode (v i) (x i)

def commandsCost := ∑ i, 4 * (2 ^ Peers.height (n i) (S.count i) (R i) *
  (100 + Peers.width (n i) (S.count i) (R i)) ^ 111)

theorem peer_commands {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}
    (v : ∀ i, (R i).obj → B (S.count i)) (hu : 3 ≤ u) :
    Map F u L (S.commands n R) S.peers (S.readCommands n R v) (S.commandsCost n R) := by
  apply Map.family
  intro i
  obtain ⟨m, hm, hcost⟩ := Peers.cheap_decode F (n i) (R i) (v i)
  exact (Map.circuit hu hm).mono (Nat.mul_le_mul_left _ (by omega))

theorem commands_bound {t : ℕ} (hn : ∀ i, n i ≤ t) (hr : ∀ i, (R i).width ≤ t)
    (hc : ∀ i, S.count i ≤ t) :
    S.commandsCost n R ≤ Fintype.card S.Levels * (4 * (2 ^ t * (101 + 4 * t) ^ 111)) := by
  unfold commandsCost
  rw [← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh : Peers.height (n i) (S.count i) (R i) ≤ t := max_le (hn i) (max_le (hc i) (hr i))
  have hw : 100 + Peers.width (n i) (S.count i) (R i) ≤ 101 + 4 * t := by
    have := hc i
    unfold Peers.width
    omega
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hh)
    (Nat.pow_le_pow_left hw _))

end Channels
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! Parallel indirect reads with different numbers of rows and queries. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Peers
open Coloring Intervals

variable (F : Type) [Field F] {a b n t : ℕ}

theorem bound_vec (R : Format) (hr : R.width ≤ t) (ha : a ≤ n) :
    (Format.vec a R).width ≤ 2 ^ n * (100 + t) ^ 1 :=
  (vec_bound a (hr.trans (Nat.le_add_left _ _))).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ha))

theorem reindex (R : Format) (hr : R.width ≤ t) (ha : a ≤ n) (hb : b ≤ n) (f : B b → B a) :
    Cheap F n t (.vec a R) (.vec b R) (fun x => x ∘ f) 2 :=
  Cheap.project F (bound_vec R hr ha) (bound_vec R hr hb) (fun y => (f y.1, y.2)) (fun _ _ => rfl)

theorem read (R : Format) (hr : R.width ≤ t) (ha : a ≤ n) (hb : b ≤ n) (hn : n ≤ t) :
    Cheap F n t (.pair (.vec a R) (.vec b (.addr a))) (.vec b R) (fun u => u.1 ∘ u.2) 12 := by
  let A := Format.pair (.vec a R) (.vec b (.addr a))
  have hh : (Format.addr a).width ≤ t := by simpa using ha.trans hn
  have hw : A.width ≤ 2 ^ n * (100 + t) ^ 2 := by
    rw [show A.width = _ from Format.width_pair ..]
    refine (Nat.add_le_add (bound_vec R hr ha) (bound_vec _ hh hb)).trans ?_
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (by ring_nf; omega)
  have x := Cheap.id F hw
  have table := x.fst.comp (reindex F R hr ha le_rfl (shrink a))
  have idx := x.snd.comp (reindex F (.addr a) hh hb le_rfl (shrink b))
  have resize := Cheap.map (h := n) _ (fun _ => cheap_shrink F (ha.trans hn) hn)
  have fetch := (table.pair (idx.comp resize)).comp (Cheap.lookup F n t R hn hr)
  have out := fetch.comp (reindex F R hr le_rfl hb (extend hb))
  convert out.mono (d := 12) (by decide) using 1
  funext y i
  simp only [Function.comp_apply, id_eq, shrink_extend]
  have e (x : B a) : shrink n x = extend ha x :=
    Fin.ext (Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) ha)))
  rw [e, shrink_extend]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Peers
end

/-!
# Placing logical fragments in a packet buffer

A fragment specifies the contact, offset on the contact, length
and starting bank address. Group ranks determine the physical lane.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Fragments

open Coloring
variable {p w n t : ℕ}

abbrev Rank (w p : ℕ) := Format.pair (.addr w) (.addr p)
abbrev Entry (w p : ℕ) := Format.pair (.addr p) (Intervals.span w)
abbrev Item (w p : ℕ) := Format.pair (Rank w p) (Intervals.span w)
abbrev Input (w p n : ℕ) := Format.pair (.vec p (.addr w)) (.vec n (Entry w p))

def items (x : (Input w p n).obj) (i : B n) : (Item w p).obj :=
  (PackRank.lanes x.1 (x.2 i).1, (x.2 i).2)

private def shift (s : ℕ) (x : B t) := (fun y : B t => y + y)^[s] x

private theorem shift_val (s : ℕ) (x : B t) : (shift s x).val = (2 ^ s * x.val) % 2 ^ t := by
  induction s with
  | zero => simp [shift, Nat.mod_eq_of_lt x.isLt]
  | succ s ih =>
    rw [shift, Function.iterate_succ_apply', ← shift, Fin.val_add, ih, ← Nat.add_mod,
      pow_succ', mul_assoc, two_mul]

def adjust (s t : ℕ) (x : (Item w p).obj) : (Intervals.span t).obj :=
  (Intervals.shrink t x.2.1 + shift s (Intervals.shrink t x.1.2),
    if x.1.1.val = s then Intervals.shrink t x.2.2.1 else 0,
    Intervals.shrink t x.2.2.2)

def runs (s t : ℕ) (x : (Input w p n).obj) := adjust s t ∘ items x

theorem adjust_val (s t : ℕ) (x : (Item w p).obj) :
    (adjust s t x).1.val = (x.2.1.val + 2 ^ s * x.1.2.val) % 2 ^ t ∧
    (adjust s t x).2.1.val = (if x.1.1.val = s then x.2.2.1.val % 2 ^ t else 0) ∧
    (adjust s t x).2.2.val = x.2.2.2.val % 2 ^ t := by
  simp only [adjust, Fin.val_add, shift_val, Intervals.shrink]
  constructor
  · simp only [Nat.mul_mod_mod, ← Nat.add_mod]
  · split <;> simp

variable (F : Type) [Field F] {b s : ℕ}

private theorem cheap_shift (hs : s ≤ b) (ht : t ≤ b) :
    Cheap F 0 b (.addr t) (.addr t) (shift s) 6 := by
  have hi := Cheap.id F (show (Format.addr t).width ≤ 2 ^ 0 * (100 + b) ^ 1 by simp; omega)
  have hd := (hi.pair hi).comp (Intervals.cheap_add F ht)
  exact hd.iterate hs

private theorem cheap_adjust (hs : s ≤ b) (hh : 4 * w + p + t ≤ b) :
    Cheap F 0 b (Item w p) (Intervals.span t) (adjust s t) 24 := by
  have hw : w ≤ b := by omega
  have ht : t ≤ b := by omega
  have hp : p ≤ b := by omega
  have h : (Item w p).width ≤ 2 ^ 0 * (100 + b) ^ 1 := by
    simp [Item, Rank, Intervals.span]; omega
  have h' : (Format.addr t).width ≤ 2 ^ 0 * (100 + b) ^ 1 := by simp; omega
  have x := Cheap.id F h
  have same : Cheap F 0 b (Item w p) .bit (fun x => decide (x.1.1.val = s)) 7 := by
    by_cases he : s < 2 ^ w
    · have k := Cheap.const F h (show (Format.addr w).width ≤ 2 ^ 0 * (100 + b) ^ 1 by simp; omega) ⟨s, he⟩
      have a := (x.fst.fst.pair k).comp (cheap_eq F hw)
      convert a.mono (d := 7) (by decide) using 1
      funext i
      simp [Fin.ext_iff]
    · have k := Cheap.const F h (show Format.bit.width ≤ 2 ^ 0 * (100 + b) ^ 1 by simp; omega) false
      convert k.mono (d := 7) (by decide) using 1
      funext i
      simp only [decide_eq_false_iff_not]
      have := i.1.1.isLt
      omega
  have resize := Intervals.cheap_shrink F hw ht
  have lane := (x.fst.snd.comp (Intervals.cheap_shrink F hp ht)).comp (cheap_shift F hs ht)
  have start := ((x.snd.fst.comp resize).pair lane).comp (Intervals.cheap_add F ht)
  have len := (x.snd.snd.fst.comp resize).pair (Cheap.const F h h' 0)
  have size := (len.pair same).comp ((cheap_select F t).widen ht)
  have z := start.pair (size.pair (x.snd.snd.snd.comp resize))
  convert z.mono (d := 24) (by decide) using 1
  funext i
  simp only [adjust, Function.comp_apply, id_eq, decide_eq_true_eq]

theorem cheap (s t : ℕ) (hs : s ≤ b) (hb : n + 4 * w + 2 * p + t + 1 ≤ b) :
    Cheap F (max p n) b (Input w p n) (.vec n (Intervals.span t)) (runs s t) 118 := by
  have hr : (Rank w p).width ≤ b := by simp [Rank]; omega
  have he : (Entry w p).width ≤ b := by simp [Entry, Intervals.span]; omega
  have hv : (Intervals.span w).width ≤ b := by simp [Intervals.span]; omega
  have ha : (Input w p n).width ≤ 2 ^ max p n * (100 + b) ^ 2 := by
    rw [Format.width_pair]
    refine (Nat.add_le_add (Peers.bound_vec (t := b) (.addr w) (by simp; omega) (le_max_left p n))
      (Peers.bound_vec _ he (le_max_right p n))).trans ?_
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  have x := Cheap.id F ha
  have rank := Peers.lift F ((PackRank.cheap_lanes F p w).widen (l := b) (by omega)) (le_max_left p n)
  have u := Cheap.id F (show (Entry w p).width ≤ 2 ^ 0 * (100 + b) ^ 1 by simp only [pow_zero, pow_one, one_mul]; omega)
  have key := Peers.lift F (Cheap.map (h := n) _ (fun _ => u.fst)) (le_max_right p n)
  have cost := Peers.lift F (Cheap.map (h := n) _ (fun _ => u.snd)) (le_max_right p n)
  have v := ((x.fst.comp rank).pair (x.snd.comp key)).comp
    (Peers.read F (Rank w p) hr (le_max_left p n) (le_max_right p n) (by omega))
  have get := (v.pair (x.snd.comp cost)).comp (Peers.zipper F n (le_max_right p n) _ _ (by nlinarith))
  have conv := Cheap.map (h := n) _ (fun _ => cheap_adjust (w := w) (p := p) (t := t) F hs (by omega))
  exact (get.comp (Peers.lift F conv (le_max_right p n))).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Fragments
end

/-! Translating a lane's local ordinal into its global packet address. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Bank.Links

open Coloring
variable {A D : Format} {P : Bank A D} {k d h p w : ℕ} (L : P.Links k d)
    (i : P.Level k d) (host : P.Slot ↪ B h) (hd : d ≤ 2 ^ p)

def descriptor (e : L.At i × Bool) : (Peers.desc (pairCode h p)).obj :=
  (true, P.codePort i host hd (L.location i e), P.codePort i host hd (L.location i (L.opposite i e)))

theorem index_descriptor (e : L.At i × Bool) :
    Peers.indexRow (P.portTable i host hd) (L.descriptor i host hd e) = L.peerRow i e := by
  exact Prod.ext rfl (Prod.ext (P.portTable_at i host hd _) (P.portTable_at i host hd _))

theorem codePort_of_fits (e : L.At i × Bool) (x : B p → B w)
    (he : L.FitsLengths (L.site i e).val hd x) :
    P.codePort i host hd (L.location i e) =
      (host (L.place (e.1.val, e.2)).1, (PackRank.lanes x ((L.place (e.1.val, e.2)).2.castLE hd)).2) :=
  Prod.ext rfl (Fin.ext (L.lanes_correct i e he).2.symm)

theorem decoded {t : ℕ} (x : B t → (Peers.desc (pairCode h p)).obj)
    (ok : ∀ j, (x j).1 = true → ∃ a, x j = L.descriptor i host hd a)
    (cover : ∀ a, ∃ j, x j = L.descriptor i host hd a) :
    Peers.decode (P.portTable i host hd) x = L.plan.control.2.1 i := by
  apply L.peers_correct
  · intro j h
    obtain ⟨a, ha⟩ := ok j h
    exact ⟨a, by rw [Function.comp_apply, ha, index_descriptor]⟩
  · intro a
    obtain ⟨j, hj⟩ := cover a
    exact ⟨j, by rw [Function.comp_apply, hj, index_descriptor]⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Bank.Links
end

/-! # Uniform size allowance for a bank of controlled transfers -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring
open scoped Classical
variable {A D : Format}

theorem Channels.width (S : Channels A D) :
    S.control.width = (∑ i, 2 ^ S.localWidth i * S.localWidth i) +
      (∑ i, 2 ^ S.count i * S.count i) + D.width := by
  simp only [Channels.control, Format.width_pair, Fmt.width_pi, Format.width_vec, Format.width_addr,
    add_assoc]

private theorem Channels.budget (S : Channels A D) {T : ℕ} (hT : 0 < T)
    (v m : S.Levels → ℕ) (hi : ∀ i, (101 + S.localWidth i) ^ 8 ≤ T)
    (hv : ∀ i, S.count i + 1 ≤ v i) (hm : ∀ i, m i ≤ T * (2 ^ (S.count i) * v i)) :
    S.cost v m ≤ 20000 * T * (1 + A.width + D.width + (∑ i, 2 ^ S.localWidth i) + (∑ i, 2 ^ S.count i * v i)) := by
  let X := ∑ i, 2 ^ S.localWidth i
  let Y := ∑ i, 2 ^ S.count i * v i
  have hl : (∑ i, Channels.localCost (S.localWidth i)) ≤ T * X := by
    unfold X
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Channels.localCost, show 100 + (S.localWidth i + 1) = 101 + S.localWidth i by omega, mul_comm]
    exact Nat.mul_le_mul_right _ (hi i)
  have hg : (∑ i, Channels.globalCost (m i) (S.count i) (v i)) ≤ 201 * T * Y := by
    unfold Y
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold Channels.globalCost
    have hb := Nat.mul_le_mul_left (2 ^ S.count i) (hv i)
    have hh := Nat.le_mul_of_pos_left (2 ^ S.count i * v i) hT
    linarith only [hm i, hb, hh]
  have hw : S.control.width ≤ T * X + Y + D.width := by
    rw [S.width, show T * X = ∑ i, T * 2 ^ S.localWidth i from Finset.mul_sum ..]
    refine Nat.add_le_add_right (Nat.add_le_add ?_ ?_) _
    · apply Finset.sum_le_sum
      intro i _
      rw [mul_comm]
      apply Nat.mul_le_mul_right
      exact le_trans (by omega : S.localWidth i ≤ 101 + S.localWidth i)
        ((Nat.le_pow (by decide)).trans (hi i))
    · exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (le_trans (by omega) (hv i))
  unfold cost
  rw [Format.width_pair]
  change 8 * (S.control.width + A.width + D.width + X + 1) + 36 * (16 + _ + _ + 32 * D.width) + 4 * D.width ≤
    20000 * T * (1 + A.width + D.width + X + Y)
  have ht (n : ℕ) : n ≤ T * n := Nat.le_mul_of_pos_left n hT
  linarith only [hw, hl, hg, ht A.width, ht D.width, ht X, ht Y, hT, Nat.zero_le X, Nat.zero_le Y,
    Nat.zero_le A.width, Nat.zero_le D.width]

namespace Bank

/-- Separate the cost of wide payloads from the allowance per
participating host. `v` is the threshold width for global permutations. -/
theorem realize {F : Type} [Field F] {u : ℕ} {L : Set (Table F)} (P : Bank A D) (k d n T v : ℕ)
    (hu : 3 ≤ u) (hk : ∀ i, P.depth i ≤ k) (hn : d * Fintype.card P.Slot < 2 ^ n)
    (hT : (102 + k) ^ 8 ≤ T) (hv : n + 1 ≤ v)
    (ht : ∀ j w, 1 ≤ j → j ≤ n → v ≤ w → ∃ s ≤ T * (2 ^ j * w), Radix.Tag F j w s) :
    let S := P.channels k d
    Kernel F u L (S.control.pair A) D (S.kernel F)
      (20000 * T * (1 + A.width + D.width + (k + 1) * (10 * P.capacity + 4 * d * Fintype.card P.Slot * v))) := by
  intro S
  let w := fun i : P.Level k d => 2 ^ i.1.val + v
  choose m hm ht using fun i => ht (P.count k d i) (w i) (P.count_range k d hn i).1
    (P.count_range k d hn i).2 (Nat.le_add_left v _)
  have hb := S.realize F (L := L) hu w m (fun _ => Nat.le_add_right _ _) ht
  refine hb.mono (le_trans (Channels.budget S (lt_of_lt_of_le (by positivity) hT) w m ?_ ?_ hm) ?_)
  · intro i
    apply le_trans _ hT
    apply Nat.pow_le_pow_left
    change 101 + (P.depth i.2.val + 1) ≤ 102 + k
    have := hk i.2.val
    omega
  · intro i
    exact ((Nat.add_le_add_right (P.count_range k d hn i).2 1).trans hv).trans (Nat.le_add_left _ _)
  apply Nat.mul_le_mul_left
  change 1 + A.width + D.width + (∑ i, 2 ^ P.localWidth k d i) +
    (∑ i, 2 ^ P.count k d i * (2 ^ i.1.val + v)) ≤ _
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  linarith only [P.local_volume k d, P.packet_volume k d, Nat.mul_le_mul_right v (P.packet_count k d)]

end Bank
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Realizing a bounded number of payload contacts per host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring Transcript
open scoped Classical

def payloadBank (m V k m' V' k' : ℕ) : Bank (Fmt.payload m V k) (Fmt.payload m' V' k') where
  Slot := Slot (2 ^ m) V k ⊕ Slot (2 ^ m') V' k'
  depth := Sum.elim (fun s => s.1.val) (fun s => s.1.val)
  atBit
    | .inl s, i => .inl ⟨s, i⟩
    | .inr s, i => .inr ⟨s, i⟩

variable {m V k m' V' k' d : ℕ} {x : Payload m V k} {y : Payload m' V' k'}

namespace Payload

/-- Within a contact, positions at each end are listed in common
transmission order. Each bit belongs to at most one contact. -/
structure Traffic (x : Payload m V k) (y : Payload m' V' k') (d : ℕ) where
  E : Type
  src : E ↪ B m × Fin d
  dst : E ↪ B m' × Fin d
  length : E → ℕ
  send : ∀ i, Fin (length i) ↪ Fin (x.length (src i).1)
  get : ∀ i, Fin (length i) ↪ Fin (y.length (dst i).1)
  disjoint_send : ∀ e e' i j, (src e).1 = (src e').1 →
    (send e i).val = (send e' j).val → e = e' ∧ i.val = j.val
  disjoint_get : ∀ e e' i j, (dst e).1 = (dst e').1 →
    (get e i).val = (get e' j).val → e = e' ∧ i.val = j.val
  covers : ∀ j : y.Bit, ∃ e t, (⟨(dst e).1, get e t⟩ : y.Bit) = j

namespace Traffic
variable (p : Traffic x y d)

def source (e : p.E) (i : Fin (p.length e)) : x.Bit := ⟨(p.src e).1, p.send e i⟩
def target (e : p.E) (i : Fin (p.length e)) : y.Bit := ⟨(p.dst e).1, p.get e i⟩

private def place : p.E × Bool ↪ (payloadBank m V k m' V' k').Slot × Fin d where
  toFun
    | (e, false) => (.inl (x.seat.write (p.src e).1), (p.src e).2)
    | (e, true) => (.inr (y.seat.write (p.dst e).1), (p.dst e).2)
  inj' := by
    rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ h
    · have he := x.seat.injective (Sum.inl.inj (Prod.mk.inj h).1)
      exact Prod.ext (p.src.injective (Prod.ext he (Prod.mk.inj h).2)) rfl
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).1
    · have he := y.seat.injective (Sum.inr.inj (Prod.mk.inj h).1)
      exact Prod.ext (p.dst.injective (Prod.ext he (Prod.mk.inj h).2)) rfl

def links : (payloadBank m V k m' V' k').Links (max k k') d where
  E := p.E
  place := p.place
  length := p.length
  pointer e b i := match b with
    | false => (p.send e i).castLE (x.fits _)
    | true => (p.get e i).castLE (y.fits _)
  small e b := by
    cases b
    · have he : p.length e ≤ x.length (p.src e).1 := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding (p.send e)
      exact he.trans (x.fits _)
    · have he : p.length e ≤ y.length (p.dst e).1 := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding (p.get e)
      exact he.trans (y.fits _)
  bounded e b := by
    cases b
    · exact (Nat.lt_succ_iff.mp (x.seat.write (p.src e).1).1.isLt).trans (le_max_left _ _)
    · exact (Nat.lt_succ_iff.mp (y.seat.write (p.dst e).1).1.isLt).trans (le_max_right _ _)
  distinct := by
    rintro ⟨e, _ | _⟩ ⟨e', _ | _⟩ i j hs ht
    · obtain ⟨he, hj⟩ := p.disjoint_send _ _ i j (x.seat.injective (Sum.inl.inj hs)) ht
      exact ⟨congrArg (fun z => (z, false)) he, hj⟩
    · cases hs
    · cases hs
    · obtain ⟨he, hj⟩ := p.disjoint_get _ _ i j (y.seat.injective (Sum.inr.inj hs)) ht
      exact ⟨congrArg (fun z => (z, true)) he, hj⟩
  pad i := decide (i ∉ Set.range y.wire)

theorem matches_iff (f : y.Bit → x.Bit) (h : ∀ e t, f (p.target e t) = p.source e t)
    (a : x.Bit → Bool) (b : (Fmt.payload m' V' k').obj) :
    p.links.Matches (x.store a) b ↔ b = y.store (a ∘ f) := by
  have he : p.links.Matches (x.store a) b ↔
      (∀ i ∉ Set.range y.wire, b i = false) ∧
      ∀ e i, x.store a (x.wire (p.source e i)) = b (y.wire (p.target e i)) := by
    unfold Bank.Links.Matches
    simp only [show ∀ i, p.links.pad i = true ↔ i ∉ Set.range y.wire from
      fun _ => decide_eq_true_iff]
    rfl
  rw [he]
  constructor
  · rintro ⟨hp, hb⟩
    refine y.store_unique _ _ ?_ hp
    intro i
    obtain ⟨e, t, ht⟩ := p.covers i
    change p.target e t = i at ht
    rw [← ht, ← hb, read_store, Function.comp_apply, h]
  · rintro rfl
    exact ⟨y.padding _, fun e t => by rw [read_store, read_store, Function.comp_apply, h]⟩

theorem kernel (F : Type) [Field F] (f : y.Bit → x.Bit)
    (h : ∀ e t, f (p.target e t) = p.source e t)
    (a : x.Bit → Bool) (b : (Fmt.payload m' V' k').obj) :
    ((payloadBank m V k m' V' k').channels (max k k') d).kernel F (p.links.plan.control, x.store a) b =
      if b = y.store (a ∘ f) then 1 else 0 := by
  simp only [Channels.kernel, p.links.carries, p.matches_iff f h]

end Traffic
end Payload
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Ordering a contact by destination offset

Given an assignment of destinations to contacts, use their relative
ranks to index packets. The source list for the same packet uses
exactly this order. Source and destination positions do not overlap between contacts.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring
open scoped Classical

namespace Payload
variable {m V k m' V' k' d : ℕ} {x : Payload m V k} {y : Payload m' V' k'}

/-- One channel per contact at each host. -/
structure Contacts (f : y.Bit → x.Bit) (d : ℕ) where
  E : Type
  src : E ↪ B m × Fin d
  dst : E ↪ B m' × Fin d
  edge : y.Bit → E
  from_host : ∀ i, (f i).1 = (src (edge i)).1
  to_host : ∀ i, i.1 = (dst (edge i)).1
  no_repeat : Function.Injective f

namespace Contacts
variable {f : y.Bit → x.Bit} (M : Contacts f d)

abbrev Fiber (e : M.E) :=
  {i : Fin (y.length (M.dst e).1) // M.edge ⟨(M.dst e).1, i⟩ = e}

def ordinal (e : M.E) : Fin (Fintype.card (M.Fiber e)) ≃o M.Fiber e :=
  Fintype.orderIsoFinOfCardEq _ rfl

def receive (e : M.E) : Fin (Fintype.card (M.Fiber e)) ↪ Fin (y.length (M.dst e).1) :=
  (M.ordinal e).toEquiv.toEmbedding.trans (Function.Embedding.subtype _)

def atDest (e : M.E) (t : Fin (Fintype.card (M.Fiber e))) : y.Bit :=
  ⟨(M.dst e).1, M.receive e t⟩

theorem edge_at (e : M.E) (t : Fin (Fintype.card (M.Fiber e))) :
    M.edge (M.atDest e t) = e := (M.ordinal e t).2

theorem source_at (e : M.E) (t : Fin (Fintype.card (M.Fiber e))) :
    (f (M.atDest e t)).1 = (M.src e).1 := by rw [M.from_host, M.edge_at]

private def atSource (e : M.E) (t : Fin (Fintype.card (M.Fiber e))) :
    Fin (x.length (M.src e).1) :=
  (f (M.atDest e t)).2.cast (congrArg x.length (M.source_at e t))

private theorem source_eq (e : M.E) (t : Fin (Fintype.card (M.Fiber e))) :
    f (M.atDest e t) = ⟨(M.src e).1, M.atSource e t⟩ := by
  refine Sigma.ext (M.source_at e t) ?_
  exact (Fin.heq_ext_iff (congrArg x.length (M.source_at e t))).mpr rfl

def send (e : M.E) : Fin (Fintype.card (M.Fiber e)) ↪ Fin (x.length (M.src e).1) where
  toFun := M.atSource e
  inj' i j h := by
    have he : f (M.atDest e i) = f (M.atDest e j) := by rw [M.source_eq, M.source_eq, h]
    have hi := M.no_repeat he
    exact (M.receive e).injective (eq_of_heq (Sigma.mk.inj hi).2)

private theorem dest_eq {e z : M.E} {i : Fin (Fintype.card (M.Fiber e))}
    {j : Fin (Fintype.card (M.Fiber z))} (h : M.atDest e i = M.atDest z j) :
    e = z ∧ i.val = j.val := by
  have hh := congrArg M.edge h
  rw [M.edge_at, M.edge_at] at hh
  subst z
  exact ⟨rfl, congrArg Fin.val ((M.receive e).injective (eq_of_heq (Sigma.mk.inj h).2))⟩

def traffic : Traffic x y d where
  E := M.E
  src := M.src
  dst := M.dst
  length e := Fintype.card (M.Fiber e)
  send := M.send
  get := M.receive
  disjoint_send e z i j hs ht := by
    apply M.dest_eq
    apply M.no_repeat
    rw [M.source_eq, M.source_eq]
    exact Sigma.ext hs ((Fin.heq_ext_iff (congrArg x.length hs)).mpr ht)
  disjoint_get e z i j hs ht := by
    apply M.dest_eq
    exact Sigma.ext hs ((Fin.heq_ext_iff (congrArg y.length hs)).mpr ht)
  covers j := by
    generalize he : M.edge j = e
    have hh := M.to_host j
    rw [he] at hh
    obtain ⟨a, b⟩ := j
    change a = (M.dst e).1 at hh
    subst a
    obtain ⟨i, hi⟩ := (M.ordinal e).surjective ⟨b, he⟩
    exact ⟨e, i, congrArg (fun u : M.Fiber e => (⟨(M.dst e).1, u.val⟩ : y.Bit)) hi⟩

theorem consistent (e : M.traffic.E) (t : Fin (M.traffic.length e)) :
    f (M.traffic.target e t) = M.traffic.source e t := M.source_eq _ _

end Contacts
end Payload

namespace Scheme
variable {F : Type} (S S' : Scheme F) {r : S.format.obj} {r' : S'.format.obj} {V k V' k' d : ℕ}
  (h : S.Fits r V k) (h' : S'.Fits r' V' k') (f : S'.exposed r' → S.exposed r)

def transfer := S.index r h ∘ f ∘ (S'.index r' h').symm

theorem transfer_kernel [Field F] (M : Payload.Contacts (S.transfer S' h h' f) d)
    (a : S.exposed r → Bool) (b : (Fmt.payload S'.m V' k').obj) :
    ((payloadBank S.m V k S'.m V' k').channels (max k k') d).kernel F
      (M.traffic.links.plan.control, S.store r h a) b = if b = S'.store r' h' (a ∘ f) then 1 else 0 := by
  unfold store
  rw [M.traffic.kernel F _ M.consistent]
  have he : (a ∘ (S.index r h).symm) ∘ S.transfer S' h h' f = (a ∘ f) ∘ (S'.index r' h').symm := by
    funext i
    simp [transfer]
  rw [he]

end Scheme
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Logical endpoint addresses

An address contains the side, dyadic host level, ordinal in that
level and ordinal of the contact at its packet level. Both directions
of a contact are generated from a single forward peer index.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.PeerLayout
open Coloring
open scoped Classical

variable {m m' V V' k k' d p w : ℕ}

abbrev lengths (m p w : ℕ) := Format.pair (.vec m (.addr w)) (.vec m (.vec p (.addr w)))
abbrev input (m m' p w : ℕ) := Format.pair (.pair (lengths m p w) (lengths m' p w))
  (.vec (m + p) (.addr (m' + p)))

abbrev hostFmt (a b : ℕ) := Format.pair .bit (.pair (.addr b) (.addr a))
abbrev keyFmt (a b p : ℕ) := Bank.pairCode (hostFmt a b).width p
abbrev bits (k k' : ℕ) := Nat.clog 2 (max k k' + 1)

def hostCode (a b : ℕ) (side : Bool) (v : B w × B m) : B (hostFmt a b).width :=
  (hostFmt a b).serial (side, Intervals.shrink b v.1, Intervals.shrink a v.2)

def address (a b : ℕ) (side : Bool) (x : (lengths m p w).obj) (i : B (m + p)) :
    (keyFmt a b p).obj :=
  let h := Match.rowIndex m p i
  (hostCode a b side (PackRank.assign x.1 h.1), (PackRank.lanes (x.2 h.1) h.2).2)

def enabled (l : ℕ) (v : B w) := decide (0 < v.val ∧ Nat.clog 2 v.val = l)

def active (l : ℕ) (x : (lengths m p w).obj) (i : B (m + p)) :=
  enabled l (x.2 (Match.rowIndex m p i).1 (Match.rowIndex m p i).2)

def rows (a b l : ℕ) (x : (input m m' p w).obj) (j : B (m + p + 1)) :
    (Peers.desc (keyFmt a b p)).obj :=
  let i := Match.rowIndex (m + p) 1 j
  let L := address a b false x.1.1 i.1
  let R := address a b true x.1.2 (x.2 i.1)
  (active l x.1.1 i.1, if i.2 = 0 then (L, R) else (R, L))

def slotCode (a b : ℕ) (side : Bool) (u : Transcript.Slot (2 ^ m) V k) : B (hostFmt a b).width :=
  (hostFmt a b).serial (side, Fin.ofNat (2 ^ b) u.1.val, Fin.ofNat (2 ^ a) u.2.val)

private theorem slotCode_inj (a b : ℕ) (side : Bool) (hm : m ≤ a) (hk : k < 2 ^ b) :
    Function.Injective (slotCode (m := m) (V := V) (k := k) a b side) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ he
  have h := (Prod.mk.inj ((hostFmt a b).serial.injective he)).2
  have hi : i.val < 2 ^ b := (Nat.le_of_lt_succ i.isLt).trans_lt hk
  have hj : j.val < 2 ^ b := (Nat.le_of_lt_succ j.isLt).trans_lt hk
  have hij : i = j := by
    apply Fin.ext
    have hv := congrArg (fun z => z.1.val) h
    change i.val % 2 ^ b = j.val % 2 ^ b at hv
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
  subst j
  have hr : Transcript.seats (2 ^ m) V i.val ≤ 2 ^ a :=
    (min_le_left _ _).trans (Nat.pow_le_pow_right (by decide) hm)
  have hst : s = t := by
    apply Fin.ext
    have hv := congrArg (fun z => z.2.val) h
    change s.val % 2 ^ a = t.val % 2 ^ a at hv
    rwa [Nat.mod_eq_of_lt (s.isLt.trans_le hr), Nat.mod_eq_of_lt (t.isLt.trans_le hr)] at hv
  rw [hst]

def host (m V k m' V' k' : ℕ) :
    (payloadBank m V k m' V' k').Slot ↪ B (hostFmt (max m m') (bits k k')).width where
  toFun := Sum.elim (slotCode _ _ false) (slotCode _ _ true)
  inj' := by
    have h : max k k' < 2 ^ bits k k' := Nat.le_pow_clog (by decide : 1 < 2) (max k k' + 1)
    rintro (s|s) (t|t) he
    · exact congrArg Sum.inl (slotCode_inj _ _ _ (le_max_left _ _) ((le_max_left _ _).trans_lt h) he)
    · exact Bool.false_ne_true (Prod.mk.inj ((hostFmt _ _).serial.injective he)).1 |>.elim
    · exact Bool.false_ne_true (Prod.mk.inj ((hostFmt _ _).serial.injective he.symm)).1 |>.elim
    · exact congrArg Sum.inr (slotCode_inj _ _ _ (le_max_right _ _) ((le_max_right _ _).trans_lt h) he)

theorem assigned_slot (a b : ℕ) (side : Bool) (v : Payload m V k) (x : B m → B w)
    (h : ∀ i, (x i).val = v.length i) (i : B m) :
    hostCode a b side (PackRank.assign x i) = slotCode a b side (v.seat.write i) := by
  obtain ⟨h₁, h₂⟩ := PackRank.correct v x h i
  unfold hostCode slotCode
  exact congrArg _ (Prod.ext rfl (Prod.ext (Fin.ext (congrArg (· % 2 ^ b) h₁)) (Fin.ext (congrArg (· % 2 ^ a) h₂))))

def post (hd : d ≤ 2 ^ p) (e : B m × Fin d) := (Match.rowIndex m p).symm (e.1, e.2.castLE hd)

variable {x : Payload m V k} {y : Payload m' V' k'} (L : Payload.Traffic x y d) (hd : d ≤ 2 ^ p)

structure Fits (v : (input m m' p w).obj) : Prop where
  from_size : ∀ i, (v.1.1.1 i).val = x.length i
  to_size : ∀ i, (v.1.2.1 i).val = y.length i
  send : ∀ e, (v.1.1.2 (L.src e).1 ((L.src e).2.castLE hd)).val = L.length e
  receive : ∀ e, (v.1.2.2 (L.dst e).1 ((L.dst e).2.castLE hd)).val = L.length e
  all_send : ∀ i j, 0 < (v.1.1.2 i j).val → ∃ e, (L.src e).1 = i ∧ (L.src e).2.castLE hd = j
  all_receive : ∀ i j, 0 < (v.1.2.2 i j).val → ∃ e, (L.dst e).1 = i ∧ (L.dst e).2.castLE hd = j
  peer : ∀ e, 0 < L.length e → v.2 (post hd (L.src e)) = post hd (L.dst e)

abbrev P (m V k m' V' k' : ℕ) := payloadBank m V k m' V' k'
abbrev S (m V k m' V' k' d : ℕ) := (P m V k m' V' k').channels (max k k') d

def control (hd : d ≤ 2 ^ p) (v : (input m m' p w).obj) : (S m V k m' V' k' d).peers.obj :=
  fun i => Peers.decode ((P m V k m' V' k').portTable i (host _ _ _ _ _ _) hd)
    (rows (max m m') (bits k k') i.1.val v)

end OAI.LinearAlgebra.MatrixExponent.Assembly.PeerLayout
end

/-! Local addresses and activity flags in parallel at every host and contact. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.PeerLayout

open Coloring
variable (F : Type) [Field F] {p m w a b t : ℕ}

private theorem cheap_host (side : Bool) (ht : m + w + a + b + 1 ≤ t) :
    Cheap F 0 t (.pair (.addr w) (.addr m)) (.addr (hostFmt a b).width)
      (hostCode a b side) 10 := by
  let X := Format.pair (.addr w) (.addr m)
  have hw : X.width ≤ 2 ^ 0 * (100 + t) ^ 1 := by simp [X]; omega
  have x := Cheap.id F hw
  have first := x.fst.comp (Intervals.cheap_shrink F (show w ≤ t by omega) (show b ≤ t by omega))
  have second := x.snd.comp (Intervals.cheap_shrink F (show m ≤ t by omega) (show a ≤ t by omega))
  have flag := Cheap.const F hw (show Format.bit.width ≤ 2 ^ 0 * (100 + t) ^ 1 by simp; omega) side
  let V := hostFmt a b
  have hV : V.width ≤ t := by simp [V, hostFmt]; omega
  have hserial : Cheap F 0 t V (.addr V.width) V.serial 5 := by
    have hi : V.width ≤ 2 ^ 0 * (100 + t) ^ 1 := by simp; omega
    have hj : (Format.addr V.width).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by simp; omega
    have input := Cheap.project F hi (Intervals.vec_bound 0 (show V.width ≤ 100 + t by omega))
      (f := fun (x : V.obj) (_ : B 0) => x) (fun i => i.2) (fun _ _ => rfl)
    have output := Cheap.project F (A := Column 0 V.width) (D := .addr V.width) (column_width 0 hV) hj (f := fun x => x 0)
      (fun i => (0, i)) (fun _ _ => rfl)
    exact ((input.comp (cheap_keys V F 0 hV)).comp output).mono (by decide)
  exact ((flag.pair (first.pair second)).comp hserial).mono (by decide)

private theorem cheap_enabled (l : ℕ) (hw : w ≤ t) :
    Cheap F 0 t (.addr w) .bit (enabled l) 24 := by
  have ha : (Format.addr w).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by simp; omega
  have hc : Format.bit.width ≤ 2 ^ 0 * (100 + t) ^ 1 := by simp; omega
  by_cases h : l < 2 ^ w
  · let c : B w := ⟨l, h⟩
    have hp := ((Cheap.const F ha ha 0).pair (Cheap.id F ha)).comp (Intervals.cheap_compare F hw)
    have he := (((PackRank.cheap_code F w).widen hw).pair (Cheap.const F ha ha c)).comp (cheap_eq F hw)
    have hand : Cheap F 0 t (.pair .bit .bit) .bit (fun z => z.1 && z.2) 2 := by
      refine ⟨_, small (by simp) _, ?_⟩
      simp; ring_nf; omega
    convert ((hp.pair he).comp hand).mono (d := 24) (by decide) using 1
    funext x
    simp [enabled, c, PackRank.code, Fin.ext_iff]
  · convert (Cheap.const F ha hc false).mono (d := 24) (by decide) using 1
    funext x
    have he : Nat.clog 2 x.val ≠ l := ne_of_lt ((PackRank.code x).isLt.trans_le (le_of_not_gt h))
    simp [enabled, he]

theorem lengths_bound (h : w ≤ t) : (lengths m p w).width ≤ 2 ^ (m + p) * (100 + t) ^ 2 := by
  simp only [lengths, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add, pow_add, mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ 2 ^ p * (w + w) := by rw [mul_add]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _
    _ ≤ 2 ^ p * (100 + t) ^ 2 := Nat.mul_le_mul_left _ (by ring_nf; omega)

theorem cheap_active (l : ℕ) (h : w ≤ t) :
    Cheap F (m + p) t (lengths m p w) (.vec (m + p) .bit) (active l) 28 := by
  have ha := lengths_bound (m := m) (p := p) h
  have hw : (Column (m + p) w).width ≤ 2 ^ (m + p) * (100 + t) ^ 2 := by
    simp only [Column, Format.width_vec, Format.width_addr]
    exact Nat.mul_le_mul_left _ (by ring_nf; omega)
  have get := Cheap.project F (A := lengths m p w) (D := Column (m + p) w) ha hw
    (f := fun x i => x.2 (Match.rowIndex m p i).1 (Match.rowIndex m p i).2)
    (fun z => .inr ((Match.rowIndex m p z.1).1, (Match.rowIndex m p z.1).2, z.2)) (fun _ _ => rfl)
  exact (get.comp (Cheap.map _ (fun _ : B (m + p) => cheap_enabled F l h))).mono (by decide)

theorem cheap_address (side : Bool) (ht : m + p + w + a + b + 1 ≤ t) :
    Cheap F (m + p) t (lengths m p w) (.vec (m + p) (keyFmt a b p)) (address a b side) 120 := by
  have x := Cheap.id F (lengths_bound (m := m) (p := p) (show w ≤ t by omega))
  have name := ((PackRank.cheap F m w).widen (show m + w ≤ t by omega)).comp
    (Cheap.map _ (fun _ : B m => cheap_host F side (show m + w + a + b + 1 ≤ t by omega)))
  have host := x.fst.comp (Peers.lift F name (by omega : m ≤ m + p))
  have hw : (hostFmt a b).width ≤ t := by simp [hostFmt]; omega
  have ha : (Column m (hostFmt a b).width).width ≤ 2 ^ (m + p) * (100 + t) ^ 1 :=
    (column_width _ hw).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have spread := Cheap.project F (A := Column m (hostFmt a b).width) (D := Column (m + p) (hostFmt a b).width) ha (column_width (m + p) hw)
    (f := fun x i => x (Match.rowIndex m p i).1) (fun z => ((Match.rowIndex m p z.1).1, z.2))
    (fun _ _ => rfl)
  let K := Format.vec m (.vec p (.pair (.addr w) (.addr p)))
  have ranks : Cheap F (m + p) t (.vec m (.vec p (.addr w))) K (fun x i => PackRank.lanes (x i)) 110 := by
    obtain ⟨l, hl, hb⟩ := (PackRank.cheap_lanes F p w).widen (show p + w ≤ t by omega)
    refine ⟨_, Circuit.map (A := .vec p (.addr w)) (D := .vec p (.pair (.addr w) (.addr p))) (fun _ : B m => PackRank.lanes) (fun _ => hl), ?_⟩
    simpa only [K, Format.width_vec, ← mul_add, pow_add, mul_assoc] using Nat.mul_le_mul_left (2 ^ m) hb
  have hK : K.width ≤ 2 ^ (m + p) * (100 + t) ^ 1 := by
    simp only [K, Format.width_vec, Format.width_pair, Format.width_addr, ← mul_assoc, ← pow_add, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have lane := Cheap.project F (A := K) (D := Column (m + p) p) hK (column_width (m + p) (show p ≤ t by omega))
    (f := fun x i => (x (Match.rowIndex m p i).1 (Match.rowIndex m p i).2).2)
    (fun z => ((Match.rowIndex m p z.1).1, (Match.rowIndex m p z.1).2, .inr z.2)) (fun _ _ => rfl)
  exact ((host.comp spread).pair ((x.snd.comp ranks).comp lane)).zip.mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.PeerLayout
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.BatchDescent.Pieces -/

section
/-!
# Packing port and table rows

Keep a tuple of size at most `u` intact by assigning it to the row of
its first slot and allowing `2*u` slots per row. Both coordinates use
prefix sums. The same construction packs whole positions into bins.
-/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows

variable {m d H : ℕ}

abbrev Blocks (l : Fin m → ℕ) := Σ i, Fin (l i)

def start (l : Fin m → ℕ) (i : Fin m) := Routing.offset l Fin.val i

private theorem ordered (l : Fin m → ℕ) : Routing.Ordered l Fin.val :=
  fun _ _ _ _ he => Fin.ext he

noncomputable def order (l : Fin m → ℕ) : Blocks l ≃ Fin (∑ i, l i) :=
  Routing.pack l Fin.val (ordered l)

theorem order_val (l : Fin m → ℕ) (i : Fin m) (j : Fin (l i)) :
    (order l ⟨i, j⟩).val = start l i + j.val := rfl

def rows (l : Fin m → ℕ) (u : ℕ) := (∑ i, l i) / u + 1

theorem rows_cost (l : Fin m → ℕ) (u : ℕ) :
    rows l u * u ≤ (∑ i, l i) + u := by
  rw [rows, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

/-- The last row is always available, even for an empty trailing tuple. -/
def row (l : Fin m → ℕ) (u : ℕ) (i : Fin m) : Fin (rows l u) :=
  ⟨start l i / u, Nat.lt_succ_of_le (Nat.div_le_div_right
    (by unfold start Routing.offset; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)))⟩

def pack (l : Fin m → ℕ) (u : ℕ) (hu : 0 < u) (hl : ∀ i, l i ≤ u) :
    Blocks l ↪ Fin (rows l u) × Fin (2 * u) where
  toFun t := (row l u t.1, ⟨start l t.1 % u + t.2.val, by
    have := Nat.mod_lt (start l t.1) hu
    have := t.2.isLt.trans_le (hl _)
    omega⟩)
  inj' := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ he
    apply (order l).injective
    apply Fin.ext
    have h := congrArg (fun z => u * z.1.val + z.2.val) he
    simpa only [row, ← Nat.add_assoc, Nat.div_add_mod, order_val] using h

/-- Occurrences are indexed first, incident ports second. -/
abbrev Lengths (m d : ℕ) := Fin m → Fin d → ℕ
abbrev Slots (l : Lengths m d) := Σ i, Blocks (l i)

def arity (l : Lengths m d) (i : Fin m) := ∑ j, l i j

def total (l : Lengths m d) := ∑ i, arity l i

def tables (l : Lengths m d) (u : ℕ) := rows (arity l) u

def port (l : Lengths m d) (j : Fin d) (i : Fin m) := l i j

def ports (l : Lengths m d) (u : ℕ) (j : Fin d) := rows (port l j) (2 * u)

def size (l : Lengths m d) (u : ℕ) := tables l u + (∑ j, ports l u j) + 1

theorem size_cost (l : Lengths m d) (u : ℕ) :
    size l u * u ≤ (d + 2) * u + 2 * total l := by
  have ht : tables l u * u ≤ total l + u := rows_cost _ _
  have hp (j : Fin d) : ports l u j * u ≤ (∑ i, l i j) + u := by
    unfold ports rows
    rw [Nat.add_mul, Nat.one_mul]
    refine Nat.add_le_add_right ?_ _
    exact (Nat.mul_le_mul_left _ (show u ≤ 2 * u by omega)).trans (Nat.div_mul_le_self _ _)
  have hs : (∑ j, ports l u j) * u ≤ total l + d * u := by
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun j _ => hp j) ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp [total, arity]
  unfold size
  simp only [Nat.add_mul, Nat.one_mul]
  omega

noncomputable def tableSlot (l : Lengths m d) (u : ℕ) (hu : 0 < u) (hl : ∀ i, arity l i ≤ u) :
    Slots l ↪ Fin (tables l u) × Fin (2 * u) :=
  (Equiv.sigmaCongrRight (fun i => order (l i))).toEmbedding.trans (pack (arity l) u hu hl)

theorem tableSlot_val (l : Lengths m d) (u : ℕ) (hu : 0 < u) (hl : ∀ i, arity l i ≤ u)
    (i : Fin m) (j : Fin d) (t : Fin (l i j)) :
    let pos := tableSlot l u hu hl ⟨i, j, t⟩
    pos.1.val = start (arity l) i / u ∧
    pos.2.val = start (arity l) i % u + (start (l i) j + t.val) := ⟨rfl, rfl⟩

private def byPort (l : Lengths m d) : Slots l ≃ Σ j, Blocks (port l j) where
  toFun t := ⟨t.2.1, t.1, t.2.2⟩
  invFun t := ⟨t.2.1, t.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def divmod (n u : ℕ) (hu : 0 < u) : Fin n ↪ Fin (n / u + 1) × Fin u where
  toFun t := (⟨t.val / u, Nat.lt_succ_of_le (Nat.div_le_div_right t.isLt.le)⟩,
    ⟨t.val % u, Nat.mod_lt _ hu⟩)
  inj' := by
    intro i j h
    apply Fin.ext
    simpa only [Nat.div_add_mod] using congrArg (fun z => u * z.1.val + z.2.val) h

noncomputable def portSlot (l : Lengths m d) (u : ℕ) (hu : 0 < u) :
    Slots l ↪ Fin (∑ j, ports l u j) × Fin (2 * u) := by
  let e (j : Fin d) : Blocks (port l j) ↪ Fin (ports l u j) × Fin (2 * u) :=
    (order (port l j)).toEmbedding.trans (divmod _ _ (by omega))
  let f : (Σ j, Blocks (port l j)) ↪ Σ j, Fin (ports l u j) × Fin (2 * u) :=
    (Function.Embedding.refl _).sigmaMap e
  exact (byPort l).toEmbedding.trans <| f.trans <|
    (Equiv.sigmaProdDistrib _ _).symm.toEmbedding.trans <|
      (order (ports l u)).toEmbedding.prodMap (.refl _)

theorem portSlot_val (l : Lengths m d) (u : ℕ) (hu : 0 < u)
    (i : Fin m) (j : Fin d) (t : Fin (l i j)) :
    let pos := portSlot l u hu ⟨i, j, t⟩
    let rank := start (port l j) i + t.val
    pos.1.val = start (ports l u) j + rank / (2 * u) ∧
    pos.2.val = rank % (2 * u) := ⟨rfl, rfl⟩

/-- Row reservations for each position include a spare row. -/
def counts (l : Fin H → Lengths m d) (u : ℕ) (i : Fin H) := size (l i) u

def bins (l : Fin H → Lengths m d) (u v : ℕ) := rows (counts l u) v

def place (l : Fin H → Lengths m d) (u v : ℕ) (hv : 0 < v) (hl : ∀ i, size (l i) u ≤ v) :
    Blocks (counts l u) ↪ Fin (bins l u v) × Fin (2 * v) :=
  pack (counts l u) v hv hl

theorem place_val (l : Fin H → Lengths m d) (u v : ℕ) (hv : 0 < v)
    (hl : ∀ i, size (l i) u ≤ v) (i : Fin H) (j : Fin (size (l i) u)) :
    let pos := place l u v hv hl ⟨i, j⟩
    pos.1.val = start (counts l u) i / v ∧ pos.2.val = start (counts l u) i % v + j.val :=
  ⟨rfl, rfl⟩

theorem bins_cost (l : Fin H → Lengths m d) (u v : ℕ) :
    bins l u v * v * u ≤ H * ((d + 2) * u) + 2 * (∑ i, total (l i)) + v * u := by
  have cost : (∑ i, counts l u i) * u ≤ H * ((d + 2) * u) + 2 * (∑ i, total (l i)) := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ i : Fin H, ((d + 2) * u + 2 * total (l i)) :=
        Finset.sum_le_sum (fun i _ => size_cost (l i) u)
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]
  refine (Nat.mul_le_mul_right u (rows_cost (counts l u) v)).trans ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add_right cost _

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

section
/-!
# Common bins for the two endpoint orders

The table rows, port rows and spare row of one position all occupy
the same bin. Slots in each order are injectively placed, so a bit
assignment can be transferred between orders without duplication.
-/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows

variable {H m d u v K : ℕ}

abbrev Inventory (H m d : ℕ) := Fin H → Lengths m d
abbrev Endpoints (l : Inventory H m d) := Σ i, Slots (l i)
abbrev PortRows (l : Inventory H m d) (u : ℕ) := Σ i, Blocks (ports (l i) u)
abbrev Address (v K : ℕ) := Fin K × Fin (2 * v)

/-- The ordinal in the list at one port, independent of its row address. -/
def rank (l : Inventory H m d) (x : Endpoints l) : ℕ :=
  start (port (l x.1) x.2.2.1) x.2.1 + x.2.2.2.val

def portRow (l : Inventory H m d) (u : ℕ) (x : Endpoints l) : PortRows l u :=
  ⟨x.1, x.2.2.1, ⟨rank l x / (2 * u), Nat.lt_succ_of_le (Nat.div_le_div_right
    (order (port (l x.1) x.2.2.1) ⟨x.2.1, x.2.2.2⟩).isLt.le)⟩⟩

structure Layout (l : Inventory H m d) (u v K : ℕ) where
  tableLoc : Fin H → Fin m → Address v K
  tableSlots : Endpoints l ↪ Address v K × Fin (2 * u)
  portSlots : Endpoints l ↪ Address v K × Fin (2 * u)
  portLoc : PortRows l u ↪ Address v K
  tuple : ∀ x, (tableSlots x).1 = tableLoc x.1 x.2.1
  separate : ∀ i j i' j', tableLoc i j = tableLoc i' j' → i = i'
  sameBin : ∀ i j r, (tableLoc i j).1 = (portLoc ⟨i, r⟩).1
  locate : ∀ x, (portSlots x).1 = portLoc (portRow l u x)
  ordinal : ∀ x, (portSlots x).2.val = rank l x % (2 * u)

variable {l : Inventory H m d}

theorem Layout.bin_eq (L : Layout l u v K) (x : Endpoints l) :
    (L.tableSlots x).1.1 = (L.portSlots x).1.1 := by
  rw [L.tuple, L.locate]
  exact L.sameBin _ _ _

theorem Layout.port_iff (L : Layout l u v K) (x : Endpoints l) (r : PortRows l u) (j : Fin (2 * u)) :
    L.portSlots x = (L.portLoc r, j) ↔ portRow l u x = r ∧ rank l x % (2 * u) = j.val := by
  simp only [Prod.ext_iff, L.locate, L.portLoc.injective.eq_iff, Fin.ext_iff, L.ordinal]

theorem Layout.row_eq (L : Layout l u v K) (x y : Endpoints l) :
    (L.portSlots x).1 = (L.portSlots y).1 ↔ (x.1 = y.1 ∧ x.2.2.1 = y.2.2.1) ∧
      rank l x / (2 * u) = rank l y / (2 * u) := by
  rw [L.locate, L.locate, L.portLoc.injective.eq_iff]
  constructor
  · exact fun h => ⟨⟨congrArg (fun z : PortRows l u => z.1) h,
      congrArg (fun z : PortRows l u => z.2.1) h⟩,
      congrArg (fun k => k.2.2.val) h⟩
  · obtain ⟨i, j, p, t⟩ := x
    obtain ⟨i', j', p', t'⟩ := y
    rintro ⟨⟨rfl, rfl⟩, he⟩
    apply congrArg (fun n : Fin (ports (l i) u p) => (⟨i, p, n⟩ : PortRows l u))
    exact Fin.ext he

private def enterTable (l : Lengths m d) (u : ℕ) : Fin (tables l u) ↪ Fin (size l u) :=
  Fin.castLEEmb (by unfold size; omega)

private def enterPort (l : Lengths m d) (u : ℕ) :
    Fin (∑ j, ports l u j) ↪ Fin (size l u) where
  toFun j := ⟨tables l u + j.val, by unfold size; have := j.isLt; omega⟩
  inj' := fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

private def stack (e : Blocks (counts l u) ↪ Address v K)
    (f : ∀ i, Slots (l i) ↪ Fin (size (l i) u) × Fin (2 * u)) :
    Endpoints l ↪ Address v K × Fin (2 * u) :=
  ((Function.Embedding.refl _).sigmaMap f).trans
    ((Equiv.sigmaProdDistrib _ _).symm.toEmbedding.trans (e.prodMap (.refl _)))

variable (l : Inventory H m d) (u v K : ℕ) (hu : 0 < u) (hv : 0 < v)
  (ha : ∀ i j, arity (l i) j ≤ u) (hs : ∀ i, size (l i) u ≤ v) (hk : bins l u v ≤ K)

noncomputable def make : Layout l u v K := by
  let e : Blocks (counts l u) ↪ Address v K :=
    (place l u v hv hs).trans ((Fin.castLEEmb hk).prodMap (.refl _))
  let a (i) := (tableSlot (l i) u hu (ha i)).trans ((enterTable (l i) u).prodMap (.refl _))
  let b (i) := (portSlot (l i) u hu).trans ((enterPort (l i) u).prodMap (.refl _))
  let c (i) := (order (ports (l i) u)).toEmbedding.trans (enterPort (l i) u)
  let t i j := e ⟨i, enterTable (l i) u (row (arity (l i)) u j)⟩
  let p : PortRows l u ↪ Address v K := ((Function.Embedding.refl _).sigmaMap c).trans e
  exact ⟨t, stack e a, stack e b, p, fun _ => rfl,
    fun _ _ _ _ h => congrArg Sigma.fst (e.injective h), fun _ _ _ => rfl,
    fun _ => rfl, fun _ => rfl⟩

theorem make_table (i : Fin H) (j : Fin m) :
    let a := (make l u v K hu hv ha hs hk).tableLoc i j
    a.1.val = start (counts l u) i / v ∧
    a.2.val = start (counts l u) i % v + start (arity (l i)) j / u := ⟨rfl, rfl⟩

theorem make_tuple (i : Fin H) (j : Fin m) (p : Fin d) (t : Fin (l i j p)) :
    ((make l u v K hu hv ha hs hk).tableSlots ⟨i, j, p, t⟩).2.val =
      start (arity (l i)) j % u + (start (l i j) p + t.val) := rfl

theorem make_port (i : Fin H) (p : Fin d) (j : Fin (ports (l i) u p)) :
    let a := (make l u v K hu hv ha hs hk).portLoc ⟨i, p, j⟩
    a.1.val = start (counts l u) i / v ∧
    a.2.val = start (counts l u) i % v + (tables (l i) u + (start (ports (l i) u) p + j.val)) :=
  ⟨rfl, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

section
/-! # The anchor of a position and its consecutive port headers -/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows

variable {H m d : ℕ}

abbrev Anchor (v K : ℕ) := Fin K × Fin v

theorem size_lower (l : Lengths m d) (u : ℕ) : d + 2 ≤ size l u := by
  have hp : d ≤ ∑ j, ports l u j := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      show 1 ≤ ports l u j from Nat.le_add_left _ _)
  have ht : 1 ≤ tables l u := Nat.le_add_left _ _
  unfold size
  omega

variable (l : Inventory H m d) (u v K : ℕ)
  (hv : 0 < v) (hs : ∀ i, size (l i) u ≤ v) (hk : bins l u v ≤ K)

/-- A header for the entire position fits in the first half of its bin. -/
def anchor : Fin H ↪ Anchor v K where
  toFun i := (Fin.castLE hk (row (counts l u) v i), ⟨start (counts l u) i % v, Nat.mod_lt _ hv⟩)
  inj' := by
    intro i j he
    let atStart (k : Fin H) : Blocks (counts l u) :=
      ⟨k, ⟨0, lt_of_lt_of_le (by omega) (size_lower _ _)⟩⟩
    have eq : place l u v hv hs (atStart i) = place l u v hv hs (atStart j) :=
      Prod.ext (Fin.ext (congrArg (fun p => p.1.val) he)) (Fin.ext (congrArg (fun p => p.2.val) he))
    exact congrArg Sigma.fst ((place l u v hv hs).injective eq)

theorem anchor_val (i : Fin H) :
    let a := anchor l u v K hv hs hk i
    a.1.val = start (counts l u) i / v ∧ a.2.val = start (counts l u) i % v := ⟨rfl, rfl⟩

/-- The port headers use distinct consecutive slots in the same bin. -/
def portAnchor : Fin H × Fin d ↪ Address v K :=
  let emb : Fin H × Fin d ↪ Blocks (counts l u) :=
    { toFun := fun p => ⟨p.1, ⟨p.2.val, lt_of_lt_of_le p.2.isLt
        ((Nat.le_add_right d 2).trans (size_lower _ _))⟩⟩
      inj' := fun _ _ he => Prod.ext (congrArg Sigma.fst he) (Fin.ext (congrArg (fun x => x.2.val) he)) }
  (emb.trans (place l u v hv hs)).trans ((Fin.castLEEmb hk).prodMap (.refl _))

theorem portAnchor_val (p : Fin H × Fin d) :
    let a := portAnchor l u v K hv hs hk p
    a.1.val = start (counts l u) p.1 / v ∧ a.2.val = start (counts l u) p.1 % v + p.2.val :=
  ⟨rfl, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

/-!
# Reassembling port rows into table rows

Each bin holds rows indexed by `R`, with slots indexed by `S`. Split
each slot into `R` pieces with bit positions `P`. A slice takes one
piece from every slot of every row, so it has the width of one row.
The same list of sources determines the rearrangement in each slice.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Transcript Classical

abbrev Piece (R P : Type) := R × P
abbrev Row (R S P : Type) := S × Piece R P
abbrev Slice (R S P : Type) := (R × S) × P

variable {G R S P A D X F : Type}

/-- A common routing dictionary and a common table dictionary. Taps
may read any exterior or private position of a larger transcript. -/
structure Bins (F G R S P A D X : Type) where
  move : (A → Bool) → R × S → Option (R × S)
  scalar : (D → Bool) → (Row R S P → Bool) → F
  control : G → A → X ⊕ Bool
  format : G × R → D → X ⊕ Bool
  port : G → R × S → Piece R P → X ⊕ Bool

namespace Bins
variable (B : Bins F G R S P A D X)

def data (x : X → Bool) (g : G) (r : R) (i : Row R S P) : Bool :=
  (B.move (Sum.elim x id ∘ B.control g) (r, i.1)).elim false
    (fun v => Sum.elim x id (B.port g v i.2))

variable [Field F] [Fintype G] [Fintype R]

def value (x : X → Bool) : F :=
  ∏ i : G × R, B.scalar (Sum.elim x id ∘ B.format i) (B.data x i.1 i.2)

private abbrev Stage (G R S P : Type) := (G × R) × Slice R S P

variable [Fintype S] [Fintype P] [Fintype A] [Fintype D] [Fintype X]

/-- All slices are checked in one batch. The second batch multiplies the
entries for the resulting rows, with no restriction on the entries. -/
theorem reassemble {w j u : ℕ} (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w)
    (hu : 3 ≤ u) (ha : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u)
    (hmove : Fintype.card A + 2 * Fintype.card (Row R S P) < j)
    (heval : Fintype.card D + Fintype.card (Row R S P) < j)
    (hrows : Fintype.card (G × R) ≤ 2 ^ j) :
    WideWeight F u (SortTables F w) B.value (100 * Fintype.card X + 200000 * 2 ^ j * (1 + j)) := by
  let T := Slice R S P
  let Y := Stage G R S P
  have width : Fintype.card T = Fintype.card (Row R S P) := by
    simp only [T, Fintype.card_prod]; ring
  let copy (x : A ⊕ T → Bool) (v : T) :=
    (B.move (x ∘ Sum.inl) v.1).elim false (fun i => x (.inr (i, v.2)))
  let src (i : G × R) : A ⊕ T → X ⊕ Bool :=
    Sum.elim (B.control i.1) (fun v => B.port i.1 v.1 (i.2, v.2))
  let f := applyRows copy src (Equiv.refl Y)
  have h₁ := transform (F := F) copy src (Equiv.refl Y) hj hj' hu ha
    (by rw [Fintype.card_sum, width]; omega) hrows
  let k (x : D ⊕ Row R S P → Bool) := B.scalar (x ∘ Sum.inl) (x ∘ Sum.inr)
  let read (i : G × R) : D ⊕ Row R S P → (X ⊕ Y) ⊕ Bool :=
    Sum.elim (fun v => Sum.map Sum.inl id (B.format i v))
      (fun v => .inl (.inr ((i.1, v.2.1), (i.2, v.1), v.2.2)))
  have h₂ := dictionary hj hj' hu ha (by rw [Fintype.card_sum]; exact heval) hrows k read
  have H := bind hu h₁ h₂
  have eqn (x : X → Bool) :
      (∏ i, k (Sum.elim (Sum.elim x (f x)) id ∘ read i)) = B.value x := by
    apply Finset.prod_congr rfl
    intro i _
    unfold k
    apply congrArg₂ B.scalar
    · funext v
      simp only [Function.comp_apply, read, Sum.elim_inl]
      cases B.format i v <;> rfl
    · rfl
  have bound : Fintype.card Y ≤ 2 ^ j * j := by
    change Fintype.card ((G × R) × T) ≤ _
    rw [Fintype.card_prod, width]
    exact Nat.mul_le_mul hrows (by omega)
  rw [← funext eqn]
  intro a i
  obtain ⟨v, hv, hw⟩ := H a i
  refine ⟨v, ?_, hw⟩
  rw [Fintype.card_sum] at hv
  change v ≤ 8 * (Fintype.card X + Fintype.card Y) + 9 * (
    (4 * (Fintype.card X + Fintype.card Y) + 11000 * 2 ^ j * (1 + j)) +
    (4 * (Fintype.card X + Fintype.card Y) + 11000 * 2 ^ j * (1 + j))) at hv
  have arithmetic (z x y p j : ℕ) (hb : y ≤ p * j)
      (ht : z ≤ 8 * (x + y) + 9 * ((4 * (x + y) + 11000 * p * (1 + j)) + (4 * (x + y) + 11000 * p * (1 + j)))) :
      z ≤ 100 * x + 200000 * p * (1 + j) := by linarith
  exact arithmetic _ _ _ _ _ bound hv

end Bins
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-!
# Descriptions of packed table rows

A bin stores a one-hot map from table sockets to port sockets. A row
stores the presence bit, label and argument positions of each occurrence
there. These descriptions contain no payload bits. An unused argument
is read as zero, and an arity-zero occurrence still contributes its entry.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
open Classical

abbrev Socket (v u : ℕ) := Fin (2 * v) × Fin (2 * u)
abbrev Route (v u : ℕ) := Socket v u × Socket v u
abbrev Tag (m ℓ u : ℕ) := Fin m × (Unit ⊕ Fin ℓ ⊕ Fin u × Fin (2 * u))

theorem width_route (v u : ℕ) : Fintype.card (Route v u) = (4 * v * u) ^ 2 := by
  simp only [Route, Socket, Fintype.card_prod, Fintype.card_fin]
  ring

theorem width_tag (m ℓ u : ℕ) : Fintype.card (Tag m ℓ u) = m * (1 + ℓ + 2 * u ^ 2) := by
  simp only [Tag, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]
  ring

variable {H m d u v K ℓ : ℕ} {l : Inventory H m d} {F P X : Type}

abbrev Index (l : Inventory H m d) (u : ℕ) := ∀ i j, Blocks (l i j) ↪ Fin u
abbrev Label (H m ℓ : ℕ) := Fin H → Fin m → Fin ℓ → Bool

def naturalSlot (ha : ∀ i j, arity (l i) j ≤ u) : Index l u :=
  fun i j => (order (l i j)).toEmbedding.trans (Fin.castLEEmb (ha i j))

theorem naturalSlot_val (ha : ∀ i j, arity (l i) j ≤ u) (i j k) (r : Fin (l i j k)) :
    (naturalSlot ha i j ⟨k, r⟩).val = start (l i j) k + r.val := rfl

abbrev Payload (v : ℕ) (P : Type) := Piece (Fin (2 * v)) P
abbrev Entry (F P : Type) (ℓ u v : ℕ) := (Fin ℓ → Bool) → (Fin u × Payload v P → Bool) → F

def Layout.moves (L : Layout l u v K) (g : Fin K) (j : Route v u) : Bool :=
  decide (∃ i, L.tableSlots i = ((g, j.1.1), j.1.2) ∧ L.portSlots i = ((g, j.2.1), j.2.2))

def Layout.format (L : Layout l u v K) (ix : Index l u) (f : Label H m ℓ)
    (r : Address v K) : Tag m ℓ u → Bool
  | (j, .inl _) => decide (∃ i, L.tableLoc i j = r)
  | (j, .inr (.inl k)) => decide (∃ i, L.tableLoc i j = r ∧ f i j k = true)
  | (j, .inr (.inr (k, b))) =>
    decide (∃ i t, L.tableLoc i j = r ∧ ix i j t = k ∧ (L.tableSlots ⟨i, j, t⟩).2 = b)

def move (y : Route v u → Bool) (i : Socket v u) : Option (Socket v u) :=
  if h : ∃ j, y (i, j) = true then some h.choose else none

def args (c : Tag m ℓ u → Bool) (x : Fin (2 * u) × Payload v P → Bool) (j : Fin m)
    (t : Fin u × Payload v P) :=
  decide (∃ i, c (j, .inr (.inr (t.1, i))) = true ∧ x (i, t.2) = true)

def scalar [Field F] (k : Entry F P ℓ u v) (c : Tag m ℓ u → Bool)
    (x : Fin (2 * u) × Payload v P → Bool) : F :=
  ∏ j, if c (j, .inl ()) then k (fun i => c (j, .inr (.inl i))) (args c x j) else 1

def packTables [Field F] (k : Entry F P ℓ u v)
    (control : Fin K → Route v u → X ⊕ Bool) (format : Address v K → Tag m ℓ u → X ⊕ Bool)
    (port : Fin K → Socket v u → Payload v P → X ⊕ Bool) :
    Bins F (Fin K) (Fin (2 * v)) (Fin (2 * u)) P (Route v u) (Tag m ℓ u) X :=
  ⟨move, scalar k, control, format, port⟩

/-- Reindex a tuple of active slot payloads; fill the other entries with zero. -/
def padded (ix : Index l u) (x : Endpoints l → Payload v P → Bool) (i : Fin H) (j : Fin m)
    (t : Fin u × Payload v P) :=
  decide (∃ a, ix i j a = t.1 ∧ x ⟨i, j, a⟩ t.2 = true)

theorem padded_at (ix : Index l u) (x : Endpoints l → Payload v P → Bool) (i j a t) :
    padded ix x i j (ix i j a, t) = x ⟨i, j, a⟩ t := by
  simp [padded, (ix i j).injective.eq_iff]

theorem padded_other (ix : Index l u) (x : Endpoints l → Payload v P → Bool)
    (i j a t) (ha : a ∉ Set.range (ix i j)) : padded ix x i j (a, t) = false := by
  have hh (b) : ix i j b ≠ a := fun h => ha ⟨b, h⟩
  simp [padded, hh]

def readPort (port : Fin K → Socket v u → Payload v P → X ⊕ Bool) (x : X → Bool)
    (i : Address v K × Fin (2 * u)) (t : Payload v P) :=
  Sum.elim x id (port i.1.1 (i.1.2, i.2) t)

variable (L : Layout l u v K)

private theorem selected (i : Endpoints l) :
    let r := L.tableSlots i
    let p := L.portSlots i
    move (L.moves r.1.1) (r.1.2, r.2) = some (p.1.2, p.2) := by
  let r := L.tableSlots i
  let p := L.portSlots i
  have eq (j : Socket v u) : L.moves r.1.1 ((r.1.2, r.2), j) = true ↔ j = (p.1.2, p.2) := by
    simp only [Layout.moves, decide_eq_true_eq]
    change (∃ x, L.tableSlots x = L.tableSlots i ∧ L.portSlots x = ((r.1.1, j.1), j.2)) ↔ _
    simp only [L.tableSlots.injective.eq_iff, exists_eq_left]
    rw [show r.1.1 = p.1.1 from L.bin_eq i]
    simp [p, Prod.ext_iff, eq_comm]
  have h : ∃ j, L.moves r.1.1 ((r.1.2, r.2), j) = true := ⟨_, (eq _).mpr rfl⟩
  change move (L.moves r.1.1) (r.1.2, r.2) = some _
  rw [move, dif_pos h, (eq _).mp h.choose_spec]

private theorem format_key (ix : Index l u) (f : Label H m ℓ) (i : Fin H) (j : Fin m) :
    (fun t => L.format ix f (L.tableLoc i j) (j, .inr (.inl t))) = f i j := by
  have eq (a) : L.tableLoc a j = L.tableLoc i j ↔ a = i :=
    ⟨L.separate _ _ _ _, fun h => by rw [h]⟩
  funext t
  simp [Layout.format, eq]

private theorem format_args (ix : Index l u) (f : Label H m ℓ) (i : Fin H) (j : Fin m)
    (row : Fin (2 * u) × Payload v P → Bool) (y : Endpoints l → Payload v P → Bool)
    (hy : ∀ k t, row ((L.tableSlots ⟨i, j, k⟩).2, t) = y ⟨i, j, k⟩ t) :
    args (L.format ix f (L.tableLoc i j)) row j = padded ix y i j := by
  funext ⟨q, t⟩
  apply Bool.eq_iff_iff.mpr
  simp only [args, Layout.format, padded, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨i', k, he, hk, rfl⟩, hb⟩
    have := L.separate _ _ _ _ he
    subst i'
    exact ⟨k, hk, (hy k t).symm.trans hb⟩
  · rintro ⟨k, hk, hb⟩
    exact ⟨_, ⟨i, k, rfl, hk, rfl⟩, (hy k t).trans hb⟩

variable [Field F] {k : Entry F P ℓ u v}
  {control : Fin K → Route v u → X ⊕ Bool} {format : Address v K → Tag m ℓ u → X ⊕ Bool}
  {port : Fin K → Socket v u → Payload v P → X ⊕ Bool}

private theorem data_eq (x : X → Bool) (hm : ∀ g, Sum.elim x id ∘ control g = L.moves g)
    (s : Endpoints l) (t : Payload v P) :
    (packTables k control format port).data x (L.tableSlots s).1.1 (L.tableSlots s).1.2
      ((L.tableSlots s).2, t) = readPort port x (L.portSlots s) t := by
  simp only [Bins.data, packTables, hm]
  rw [selected L s, L.bin_eq]
  rfl

theorem packed_value (ix : Index l u) (f : Label H m ℓ) (x : X → Bool)
    (hm : ∀ g, Sum.elim x id ∘ control g = L.moves g)
    (hf : ∀ r, Sum.elim x id ∘ format r = L.format ix f r) :
    (packTables k control format port).value x =
      ∏ i, ∏ j, k (f i j) (padded ix (readPort port x ∘ L.portSlots) i j) := by
  let B := packTables k control format port
  let entry (r : Address v K) (j : Fin m) :=
    let c := L.format ix f r
    if c (j, .inl ()) then k (fun i => c (j, .inr (.inl i))) (args c (B.data x r.1 r.2) j) else 1
  have eq : B.value x = ∏ r, ∏ j, entry r j := by
    unfold Bins.value
    apply Finset.prod_congr rfl
    intro r _
    change scalar k (Sum.elim x id ∘ format r) _ = _
    rw [hf]
    rfl
  change B.value x = _
  rw [eq, Finset.prod_comm]
  conv_rhs => rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  let e : Fin H ↪ Address v K := ⟨fun i => L.tableLoc i j, fun _ _ => L.separate _ _ _ _⟩
  have absent (r : Address v K) (hr : r ∉ Finset.univ.map e) : entry r j = 1 := by
    have he : ¬∃ i, L.tableLoc i j = r := fun ⟨i, hi⟩ => hr (Finset.mem_map.mpr ⟨i, by simp, hi⟩)
    simp [entry, Layout.format, he]
  rw [← Finset.prod_subset (Finset.subset_univ _) (fun r _ h => absent r h), Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  have live : L.format ix f (L.tableLoc i j) (j, .inl ()) = true := decide_eq_true ⟨i, rfl⟩
  change entry (L.tableLoc i j) j = _
  simp only [entry, live, ite_true, format_key]
  apply congrArg
  apply format_args L
  intro q t
  have he := data_eq (k := k) (format := format) (port := port) L x hm ⟨i, j, q⟩ t
  rw [L.tuple] at he
  exact he

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

/-!
# Ordered spans as bundles

All spans at an occurrence split into pieces of a common width. A
numbering of those pieces depends only on the short pattern label.
It is independent of the rest of the host and of the row allocation.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Assembly Coloring PackRows Classical

variable {F : Type} {d k e u v p : ℕ}

namespace Parts
variable (A : Pattern F d k e) (z : ℕ)

abbrev Span := B k × B e
abbrev Pin := Σ i : Span (k := k) (e := e), Fin (A.width i.1 i.2)
abbrev Unit := Σ i : Span (k := k) (e := e), Fin (A.width i.1 i.2 / z)

def Uniform : Prop := ∀ i j, z ∣ A.width i j

def join (ha : Uniform A z) : Unit A z × Fin z ≃ Pin A :=
  (Equiv.sigmaProdDistrib _ _).trans (Equiv.sigmaCongrRight fun i =>
    finProdFinEquiv.trans (finCongr (Nat.div_mul_cancel (ha i.1 i.2))))

def number (ha : Fintype.card (Unit A z) ≤ u) : Unit A z ↪ Fin u :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb ha)

/-- One label describes all stations at an occurrence. -/
def value [Field F] (data : Pin A → Bool) : F :=
  ∏ i : B k, A.value i (fun j t => data ⟨(i, j), t⟩)

end Parts

variable (S : Scheme F) (r : S.format.obj)

abbrev pattern (i : B S.m) (j : B S.h) := S.decode ((r i).2 j)
abbrev units (z : ℕ) := Σ i : B S.m, Σ j : B S.h, Parts.Unit (pattern S r i j) z

private def fields : S.Pin r ≃ (Σ i : B S.m, Σ j : B S.h, Parts.Pin (pattern S r i j)) where
  toFun x := ⟨x.1.1.1, x.1.1.2.1, (x.1.1.2.2, x.1.2), x.2⟩
  invFun x := ⟨((x.1, x.2.1, x.2.2.1.1), x.2.2.1.2), x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def join (z : ℕ) (h : ∀ i j, Parts.Uniform (pattern S r i j) z) :
    units S r z × Fin z ≃ S.Pin r :=
  (Equiv.sigmaProdDistrib _ _).trans <|
    (Equiv.sigmaCongrRight fun i => (Equiv.sigmaProdDistrib _ _).trans
      (Equiv.sigmaCongrRight fun j => Parts.join _ _ (h i j))).trans (fields S r).symm

theorem join_val (z : ℕ) (h : ∀ i j, Parts.Uniform (pattern S r i j) z)
    (x : units S r z) (a : Fin z) :
    let t := join S r z h (x, a)
    t.1 = ((x.1, x.2.1, x.2.2.1.1), x.2.2.1.2) ∧ t.2.val = a.val + z * x.2.2.2.val :=
  ⟨rfl, rfl⟩

abbrev bundleSize (v p : ℕ) := 2 * v * p

structure Pieces (l : Inventory (2 ^ S.m) (2 ^ S.h) d) (v p : ℕ) where
  uniform : ∀ i j, Parts.Uniform (pattern S r i j) (bundleSize v p)
  locate : ∀ i j, Parts.Unit (pattern S r i j) (bundleSize v p) ≃ Blocks (l i j)

def keys (ℓ : ℕ) : B ℓ ≃ (Fin ℓ → Bool) := Fintype.equivOfCardEq (by simp)

def labels : Label (2 ^ S.m) (2 ^ S.h) S.ℓ := fun i j => keys _ ((r i).2 j)

def entryAt [Field F] (u v p : ℕ) (A : Pattern F d k e) (x : Fin u × Payload v (Fin p) → Bool) : F :=
  let z := bundleSize v p
  if h : Parts.Uniform A z ∧ Fintype.card (Parts.Unit A z) ≤ u then
    Parts.value A (fun k =>
      let t := (Parts.join A z h.1).symm k
      x (Parts.number A z h.2 t.1, finProdFinEquiv.symm t.2))
  else 0

def entry [Field F] (u v p : ℕ) : Entry F (Fin p) S.ℓ u v := fun code =>
  entryAt u v p (S.decode ((keys _).symm code))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-! # Local description of a bin, independent of host and bin identifiers -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows

open scoped Classical

structure Descriptor (m d ℓ : ℕ) where
  len : Lengths m d
  label : Fin m → Fin ℓ → Bool
  slot : Fin m → Fin d → ℕ → ℕ

abbrev BinKey (v : ℕ) (D : Type) := Fin v × Option D
abbrev BinOut (v u m ℓ : ℕ) (Z : Type) :=
  Route v u ⊕ (Fin (2 * v) × (Tag m ℓ u ⊕ Fin (2 * v) ⊕ Z))

variable {D Z : Type} {H m d ℓ v : ℕ}

namespace Descriptor

variable (u : ℕ) (l : Lengths m d)

def tableRow (b : Fin v) (j : Fin m) := b.val + start (arity l) j / u
def tableCol (j : Fin m) (p : Fin d) (r : ℕ) := start (arity l) j % u + (start (l j) p + r)
def channel (b : Fin v) (p : Fin d) (r : ℕ) := b.val + (tables l u + (start (ports l u) p + r))

def routed (b : Fin v) (t : Route v u) : Prop :=
  ∃ j p r, r < l j p ∧ tableRow u l b j = t.1.1.val ∧ tableCol u l j p r = t.1.2.val ∧
    let k := start (port l p) j + r
    channel u l b p (k / (2 * u)) = t.2.1.val ∧ k % (2 * u) = t.2.2.val

def tagged (a : Descriptor m d ℓ) (b : Fin v) (k : Fin (2 * v)) (t : Tag m ℓ u) : Prop :=
  tableRow u a.len b t.1 = k.val ∧
    match t.2 with
    | .inl _ => True
    | .inr (.inl i) => a.label t.1 i = true
    | .inr (.inr (i, x)) => ∃ p r, r < a.len t.1 p ∧ a.slot t.1 p r = i.val ∧
        tableCol u a.len t.1 p r = x.val

def atPort (b : Fin v) (k : Fin (2 * v)) (P : Fin d → Fin v → Prop) : Prop :=
  ∃ p t, t.val < ports l u p ∧ channel u l b p t.val = k.val ∧ P p t

end Descriptor

open Descriptor

def binQuery (u : ℕ) (code : (D → Bool) → Descriptor m d ℓ)
    (user : (D → Bool) → Fin d → Fin v → Z → Bool) (b : Fin v) (x : D → Bool) :
    BinOut v u m ℓ Z → Prop
  | .inl t => routed u (code x).len b t
  | .inr (k, .inl t) => tagged u (code x) b k t
  | .inr (k, .inr (.inl i)) => atPort u (code x).len b k (fun p _ => i.val = b.val + p.val)
  | .inr (k, .inr (.inr z)) => atPort u (code x).len b k (fun p t => user x p t z = true)

/-- The query only inspects descriptors with their validity flag set. -/
def binFunction (u : ℕ) (code : (D → Bool) → Descriptor m d ℓ)
    (user : (D → Bool) → Fin d → Fin v → Z → Bool) (input : BinKey v D → Bool)
    (out : BinOut v u m ℓ Z) : Bool :=
  decide (∃ b, input (b, none) = true ∧ binQuery u code user b (fun k => input (b, some k)) out)

structure BinData (code : (D → Bool) → Descriptor m d ℓ) (l : Inventory H m d) (u v K : ℕ)
    (hv : 0 < v) (hs : ∀ i, size (l i) u ≤ v) (hk : bins l u v ≤ K)
    (ix : Index l u) (f : Label H m ℓ) (src : Fin H → D → Bool) (inp : Fin K → BinKey v D → Bool) :
    Prop where
  live : ∀ b j, inp b (j, none) = true ↔ (b, j) ∈ Set.range (anchor l u v K hv hs hk)
  bits : ∀ i k, inp (anchor l u v K hv hs hk i).1 ((anchor l u v K hv hs hk i).2, some k) = src i k
  len : ∀ i, (code (src i)).len = l i
  label : ∀ i, (code (src i)).label = f i
  slot : ∀ i j p (k : Fin (l i j p)), (code (src i)).slot j p k.val = (ix i j ⟨p, k⟩).val

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

/-! # Generating the two socket orders and the local controls from bin keys -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows

open Descriptor
open scoped Classical

variable {H m d ℓ u v K : ℕ} {D Z : Type}
  {code : (D → Bool) → Descriptor m d ℓ} {l : Inventory H m d}
  {hv : 0 < v} {hs : ∀ i, size (l i) u ≤ v} {hk : bins l u v ≤ K}
  {ix : Index l u} {f : Label H m ℓ} {src : Fin H → D → Bool} {inp : Fin K → BinKey v D → Bool}
  (data : BinData code l u v K hv hs hk ix f src inp)
  (flags : (D → Bool) → Fin d → Fin v → Z → Bool) (hu : 0 < u) (ha : ∀ i j, arity (l i) j ≤ u)

local notation "anc" => anchor l u v K hv hs hk
local notation "packed" => make l u v K hu hv ha hs hk

include data in
private theorem query (g : Fin K) (t : BinOut v u m ℓ Z) :
    binFunction u code flags (inp g) t = true ↔
      ∃ i, (anc i).1 = g ∧ binQuery u code flags (anc i).2 (src i) t := by
  simp only [binFunction, decide_eq_true_eq, data.live]
  constructor
  · rintro ⟨b, ⟨i, hi⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hi
    exact ⟨i, rfl, by simpa only [data.bits] using h⟩
  · rintro ⟨i, rfl, h⟩
    exact ⟨(anc i).2, ⟨i, rfl⟩, by simpa only [data.bits] using h⟩

private theorem table_eq (i : Fin H) (j : Fin m) (r : Address v K) :
    (packed).tableLoc i j = r ↔ (anc i).1 = r.1 ∧ tableRow u (l i) (anc i).2 j = r.2.val := by
  simp only [Prod.ext_iff, Fin.ext_iff]
  rfl

private theorem port_eq (i : Fin H) (p : Fin d) (j : Fin (ports (l i) u p)) (r : Address v K) :
    (packed).portLoc ⟨i, p, j⟩ = r ↔
      (anc i).1 = r.1 ∧ channel u (l i) (anc i).2 p j.val = r.2.val := by
  simp only [Prod.ext_iff, Fin.ext_iff]
  rfl

include data in
theorem BinData.moves (g : Fin K) (t : Route v u) :
    binFunction u code flags (inp g) (.inl t) = (packed).moves g t := by
  apply Bool.eq_iff_iff.mpr
  rw [query data]
  simp only [binQuery, data.len, routed, Layout.moves, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, j, p, r, hr, h₁, h₂, h₃, h₄⟩
    let x : Endpoints l := ⟨i, j, p, ⟨r, hr⟩⟩
    refine ⟨x, Prod.ext ?_ (Fin.ext h₂), Prod.ext ?_ (Fin.ext h₄)⟩
    · rw [Layout.tuple]
      exact (table_eq hu ha i j _).mpr ⟨hi, h₁⟩
    · rw [Layout.locate]
      exact (port_eq hu ha i p _ _).mpr ⟨hi, h₃⟩
  · rintro ⟨⟨i, j, p, r⟩, h₁, h₂⟩
    have ht := congrArg Prod.fst h₁
    have hp := congrArg Prod.fst h₂
    rw [Layout.tuple] at ht
    rw [Layout.locate] at hp
    obtain ⟨hi, ht⟩ := (table_eq hu ha _ _ _).mp ht
    refine ⟨i, hi, j, p, r.val, r.isLt, ht, congrArg (fun x => x.2.val) h₁,
      (port_eq hu ha i p _ _).mp hp |>.2, congrArg (fun x => x.2.val) h₂⟩

include data in
theorem BinData.format (r : Address v K) (t : Tag m ℓ u) :
    binFunction u code flags (inp r.1) (.inr (r.2, .inl t)) = (packed).format ix f r t := by
  apply Bool.eq_iff_iff.mpr
  rw [query data]
  rcases t with ⟨j, _ | b | ⟨k, z⟩⟩ <;>
    simp only [binQuery, tagged, data.len, data.label, Layout.format, decide_eq_true_eq, and_true]
  · simp only [table_eq hu ha]
  · simp only [table_eq hu ha, and_assoc]
  · constructor
    · rintro ⟨i, hi, hr, p, n, hn, hk', hz⟩
      let a : Fin (l i j p) := ⟨n, hn⟩
      refine ⟨i, ⟨p, a⟩, (table_eq hu ha i j r).mpr ⟨hi, hr⟩, ?_, Fin.ext hz⟩
      exact Fin.ext ((data.slot i j p a).symm.trans hk')
    · rintro ⟨i, ⟨p, n⟩, he, hk', hz⟩
      obtain ⟨hi, hr⟩ := (table_eq hu ha i j r).mp he
      exact ⟨i, hi, hr, p, n.val, n.isLt, (data.slot i j p n).trans (congrArg Fin.val hk'), congrArg Fin.val hz⟩

private theorem port_spec (r : Address v K) (P : Fin H → Fin d → Fin v → Prop) :
    (∃ i, (anc i).1 = r.1 ∧ atPort u (l i) (anc i).2 r.2 (P i)) ↔
      ∃ p : PortRows l u, (packed).portLoc p = r ∧
        ∃ k : Fin v, k.val = p.2.2.val ∧ P p.1 p.2.1 k := by
  constructor
  · rintro ⟨i, hi, p, k, hk', he, hp⟩
    exact ⟨⟨i, p, ⟨k.val, hk'⟩⟩, (port_eq hu ha i p _ r).mpr ⟨hi, he⟩, k, rfl, hp⟩
  · rintro ⟨⟨i, p, j⟩, he, k, hk', hp⟩
    obtain ⟨hi, hr⟩ := (port_eq hu ha i p j r).mp he
    exact ⟨i, hi, p, k, hk'.trans_lt j.isLt, hk' ▸ hr, hp⟩

theorem ports_le (hs : ∀ i, size (l i) u ≤ v) (i : Fin H) (p : Fin d) :
    ports (l i) u p ≤ v := by
  have h := Finset.single_le_sum (f := ports (l i) u) (fun j _ => Nat.zero_le _) (Finset.mem_univ p)
  have h' := hs i
  unfold size at h'
  omega

include data in
theorem BinData.choose (r : Address v K) (t : Fin (2 * v)) :
    binFunction u code flags (inp r.1) (.inr (r.2, .inr (.inl t))) = true ↔
      ∃ p : PortRows l u, (packed).portLoc p = r ∧
        t = (portAnchor l u v K hv hs hk (p.1, p.2.1)).2 := by
  rw [query data]
  simp only [binQuery, data.len]
  rw [port_spec hu ha r (fun i p _ => t.val = (anc i).2.val + p.val)]
  constructor
  · rintro ⟨p, hp, _, _, he⟩
    exact ⟨p, hp, Fin.ext he⟩
  · rintro ⟨p, hp, he⟩
    exact ⟨p, hp, Fin.castLE (ports_le hs p.1 p.2.1) p.2.2, rfl, congrArg Fin.val he⟩

include data in
theorem BinData.user (r : Address v K) (z : Z) :
    binFunction u code flags (inp r.1) (.inr (r.2, .inr (.inr z))) = true ↔
      ∃ p : PortRows l u, (packed).portLoc p = r ∧
        ∃ k : Fin v, k.val = p.2.2.val ∧ flags (src p.1) p.2.1 k z = true := by
  rw [query data]
  simp only [binQuery, data.len]
  exact port_spec hu ha r (fun i p k => flags (src i) p k z = true)

/-- One dictionary handles every physical bin. No host or bin number
is included in its key. -/
theorem binTransform (F : Type) [Field F] {X Y : Type} [Fintype X] [Fintype Y]
    [Fintype Z] [Fintype D] {w j cap : ℕ} (code : (D → Bool) → Descriptor m d ℓ)
    (flags : (D → Bool) → Fin d → Fin v → Z → Bool)
    (input : Fin K → BinKey v D → X ⊕ Bool) (output : Fin K × BinOut v u m ℓ Z ≃ Y)
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hc : 3 ≤ cap) (ha : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ cap)
    (hd : Fintype.card (BinKey v D) + Fintype.card (BinOut v u m ℓ Z) < j) (hk : K ≤ 2 ^ j) :
    Transcript.WideWeight F cap (SortTables F w)
      (fun x : X ⊕ Y → Bool => if applyRows (binFunction u code flags) input output (x ∘ Sum.inl) =
        x ∘ Sum.inr then 1 else 0) (4 * Fintype.card (X ⊕ Y) + 11000 * 2 ^ j * (1 + j)) :=
  transform _ input output hj hj' hc ha hd (by simpa using hk)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.BatchDescent.Plan -/

section
/-!
# Dyadic scales for the many-list descent

The beat count grows like a small fixed multiple of the logarithm of
the tag width. A quadratic exponent in that count is still affordable
for replication, while exponential losses must fit in the width.
-/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Filter

theorem scales (B J : ℕ) (hB : 0 < B) :
    ∀ᶠ w : ℕ in atTop, ∃ j : ℕ, J ≤ j ∧ 1 ≤ j ∧ 2 ^ (B * j) ≤ w ∧ w ≤ 2 ^ (2 * B * j) := by
  filter_upwards [eventually_ge_atTop (2 ^ (B * (J + 1)))] with w hw
  have hw' : 0 < w := (pow_pos (by decide : 0 < 2) _).trans_le hw
  let j := Nat.log 2 w / B
  have low : J + 1 ≤ j := (Nat.le_div_iff_mul_le hB).mpr (by
    rw [mul_comm]
    exact Nat.le_log_of_pow_le (by decide) hw)
  have h₁ : B * j ≤ Nat.log 2 w := Nat.mul_div_le _ _
  have h₂ : Nat.log 2 w < (j + 1) * B := (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self j)
  have h₃ : Nat.log 2 w + 1 ≤ 2 * B * j := by nlinarith
  exact ⟨j, by omega, by omega,
    (Nat.pow_le_pow_right (by decide) h₁).trans (Nat.pow_log_le_self 2 hw'.ne'),
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) w).le.trans
      (Nat.pow_le_pow_right (by decide) h₃)⟩

private theorem cube_le {j : ℕ} (hj : 16 ≤ j) : j ^ 3 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    calc
      _ ≤ 2 * j ^ 3 := by nlinarith [Nat.mul_le_mul_left (j ^ 2) hj]
      _ ≤ _ := by rw [pow_succ' 2 j]; gcongr

theorem replication {κ : ℝ} (hk : 0 < κ) (v : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ w : ℕ, 2 ^ j ≤ w →
      (2 : ℝ) ^ (v * j ^ 2 : ℕ) ≤ ((2 : ℝ) ^ w : ℝ) ^ κ := by
  obtain ⟨J, hJ⟩ := exists_nat_gt ((v : ℝ) / κ)
  filter_upwards [eventually_ge_atTop 16, eventually_ge_atTop J] with j hj hj' w hw
  rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h : (v : ℝ) ≤ j * κ := (div_le_iff₀ hk).mp (hJ.le.trans (Nat.cast_le.mpr hj'))
  have hpow : (j : ℝ) ^ 3 ≤ w := by exact_mod_cast (cube_le hj).trans hw
  push_cast
  calc
    _ ≤ (j * κ) * (j : ℝ) ^ 2 := by gcongr
    _ = (j : ℝ) ^ 3 * κ := by ring
    _ ≤ _ := by gcongr

theorem saving {B j w : ℕ} (hB : 0 < B) (hw : 1 ≤ w) (hu : w ≤ 2 ^ (2 * B * j)) :
    (1 / 2 : ℝ) ^ j ≤ (w : ℝ) ^ (-(1 / (2 * B : ℝ))) := by
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have hp : (w : ℝ) ^ (1 / (2 * B : ℝ)) ≤ (2 : ℝ) ^ j := calc
    _ ≤ ((2 : ℝ) ^ (2 * B * j : ℕ) : ℝ) ^ (1 / (2 * B : ℝ)) := by gcongr; exact_mod_cast hu
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by norm_num)]
      have : ((2 * B * j : ℕ) : ℝ) * (1 / (2 * B : ℝ)) = j := by push_cast; field_simp
      rw [this, Real.rpow_natCast]
  rw [one_div_pow, Real.rpow_neg (Nat.cast_nonneg _), ← one_div]
  exact one_div_le_one_div_of_le (by positivity) hp

/-- Round the slot width down to a multiple of the bin size. Keeping
half of the available space suffices for a uniform per-bit bound. -/
theorem fill {q W w : ℕ} (hq : 0 < q) (hW : 0 < W) (hw : 32 * q * W ≤ w) :
    ∃ z, 0 < z ∧ W ∣ z ∧ 16 * q * z ≤ w ∧ w ≤ 32 * q * z := by
  let b := 16 * q * W
  have hb : 0 < b := by unfold b; positivity
  have hbig : 2 * b ≤ w := by unfold b; nlinarith only [hw]
  let l := w / b
  have hl : 2 ≤ l := (Nat.le_div_iff_mul_le hb).mpr hbig
  refine ⟨W * l, by positivity, dvd_mul_right _ _, ?_, ?_⟩
  · rw [← mul_assoc]; exact Nat.mul_div_le w b
  · have ht : w < (l + 1) * b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self l)
    calc
      _ ≤ (l + 1) * b := ht.le
      _ ≤ 2 * l * b := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by unfold b; ring

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section
/-! # Combining the core and exterior port inventories -/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows

variable {H m d e : ℕ} (l : Inventory H m d) (r : Inventory H m e)

def append : Inventory H m (d + e) := fun i j => Fin.append (l i j) (r i j)

@[simp] theorem append_left (i j k) : append l r i j (Fin.castAdd e k) = l i j k := by
  simp [append]

@[simp] theorem append_right (i j k) : append l r i j (Fin.natAdd d k) = r i j k := by
  simp [append]

@[simp] theorem arity_append (i j) : arity (append l r i) j = arity (l i) j + arity (r i) j := by
  simp [arity, Fin.sum_univ_add]

private def lift {d' : ℕ} (l' : Inventory H m d') (f : Fin d ↪ Fin d')
    (hf : ∀ i j k, l' i j (f k) = l i j k) : Endpoints l ↪ Endpoints l' where
  toFun x := ⟨x.1, x.2.1, f x.2.2.1, x.2.2.2.cast (hf _ _ _).symm⟩
  inj' := by
    rintro ⟨i, j, k, b⟩ ⟨i', j', k', b'⟩ he
    have hi : i = i' := congrArg Sigma.fst he
    have hj : j = j' := congrArg (fun x => x.2.1) he
    have hk : k = k' := f.injective (congrArg (fun x => x.2.2.1) he)
    subst i'; subst j'; subst k'
    have hb : b = b' := Fin.ext (congrArg (fun x => x.2.2.2.val) he)
    subst b'
    rfl

private theorem rank_lift {d' : ℕ} (l' : Inventory H m d') (f : Fin d ↪ Fin d')
    (hf : ∀ i j k, l' i j (f k) = l i j k) (x : Endpoints l) :
    rank l' (lift l l' f hf x) = rank l x := by
  have he : port (l' x.1) (f x.2.2.1) = port (l x.1) x.2.2.1 :=
    funext fun k => hf _ k _
  change start (port (l' x.1) (f x.2.2.1)) _ + _ = _
  rw [he]
  rfl

def extendL : Endpoints l ↪ Endpoints (append l r) :=
  lift l _ (Fin.castAddEmb e) (append_left l r)

def extendR : Endpoints r ↪ Endpoints (append l r) :=
  lift r _ (Fin.natAddEmb d) (append_right l r)

@[simp] theorem rank_extendL (x : Endpoints l) : rank (append l r) (extendL l r x) = rank l x :=
  rank_lift ..

@[simp] theorem rank_extendR (x : Endpoints r) : rank (append l r) (extendR l r x) = rank r x :=
  rank_lift ..

theorem channels_disjoint (x : Endpoints l) (y : Endpoints r) :
    (extendL l r x).2.2.1 ≠ (extendR l r y).2.2.1 := by
  intro he
  have hx := x.2.2.1.isLt
  have hh : x.2.2.1.val = d + y.2.2.1.val := congrArg Fin.val he
  omega

noncomputable def combined : Endpoints l ⊕ Endpoints r ≃ Endpoints (append l r) :=
  Equiv.ofBijective (Sum.elim (extendL l r) (extendR l r)) (by
    constructor
    · rintro (x|x) (y|y) he
      · exact congrArg Sum.inl ((extendL l r).injective he)
      · exact (channels_disjoint l r x y (congrArg (fun x => x.2.2.1) he)).elim
      · exact (channels_disjoint l r y x (congrArg (fun x => x.2.2.1) he.symm)).elim
      · exact congrArg Sum.inr ((extendR l r).injective he)
    · rintro ⟨i, j, k, b⟩
      induction k using Fin.addCases with
      | left k => exact ⟨.inl ⟨i, j, k, b.cast (append_left ..)⟩, rfl⟩
      | right k => exact ⟨.inr ⟨i, j, k, b.cast (append_right ..)⟩, rfl⟩)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

section
/-!
# Ordering internal channels

An oriented lane identifies its two hosts and its direction. Within a
lane order bundles by block, breaking ties by an edge key. Hence each
end computes the same ordinal in its own lane, including for loops.
-/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows

structure Channels (E : Type) (H m d : ℕ) where
  host : Bool → E → Fin H
  block : E → Fin m
  lane : Bool → E → Fin d
  key : E → ℕ
  lanes : ∀ i j b c, (host b i = host c j ∧ lane b i = lane c j) ↔
    b = c ∧ host false i = host false j ∧ host true i = host true j
  unique : ∀ i j, host false i = host false j → block i = block j → key i = key j → i = j

namespace Channels

open Finset
variable {E : Type} [Fintype E] {H m d : ℕ} (A : Channels E H m d)

def position (x : E × Bool) := (A.host x.2 x.1, A.block x.1, A.lane x.2 x.1)

def pool (p : Fin H × Fin m × Fin d) := univ.filter (fun x => A.position x = p)

def inventory : Inventory H m d := fun a b c => (A.pool (a, b, c)).card

def prior (x : E × Bool) :=
  ((A.pool (A.position x)).filter (fun y => A.key y.1 < A.key x.1)).card

private theorem prior_lt (x : E × Bool) :
    A.prior x < A.inventory (A.host x.2 x.1) (A.block x.1) (A.lane x.2 x.1) := by
  apply card_lt_card
  refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨x, ?_, ?_⟩
  · simp [pool]
  · simp

private theorem prior_mono (x y : E × Bool) (he : A.position x = A.position y)
    (hl : A.key x.1 < A.key y.1) : A.prior x < A.prior y := by
  unfold prior
  rw [← he]
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).mpr ⟨x, by simp [pool, hl], by simp⟩
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans hl⟩

private def assign (x : E × Bool) : Endpoints A.inventory :=
  ⟨A.host x.2 x.1, A.block x.1, A.lane x.2 x.1, ⟨A.prior x, A.prior_lt x⟩⟩

private theorem assign_injective : Function.Injective A.assign := by
  intro x y h
  have hp : A.position x = A.position y :=
    congrArg (fun p : Endpoints A.inventory => (p.1, p.2.1, p.2.2.1)) h
  have he : A.prior x = A.prior y := congrArg (fun p => p.2.2.2.val) h
  have hk : A.key x.1 = A.key y.1 := by
    rcases lt_trichotomy (A.key x.1) (A.key y.1) with l | l | l
    · exact ((A.prior_mono x y hp l).ne he).elim
    · exact l
    · exact ((A.prior_mono y x hp.symm l).ne he.symm).elim
  obtain ⟨hb, h₁, _⟩ := (A.lanes x.1 y.1 x.2 y.2).mp
    ⟨congrArg Prod.fst hp, congrArg (·.2.2) hp⟩
  exact Prod.ext (A.unique _ _ h₁ (congrArg (·.2.1) hp) hk) hb

private theorem card_endpoints : Fintype.card (E × Bool) = Fintype.card (Endpoints A.inventory) := by
  have he := card_eq_sum_card_fiberwise (s := univ) (f := A.position) (fun i _ => mem_univ _)
  rw [Fintype.sum_prod_type] at he
  simp only [card_univ, Fintype.sum_prod_type] at he
  unfold Endpoints Slots Blocks
  simp_rw [Fintype.card_sigma, Fintype.card_fin]
  exact he

noncomputable def point : E × Bool ≃ Endpoints A.inventory :=
  Equiv.ofBijective A.assign ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨A.assign_injective, A.card_endpoints⟩)

theorem point_val (i : E) (b : Bool) : A.point (i, b) =
    ⟨A.host b i, A.block i, A.lane b i, ⟨A.prior (i, b), A.prior_lt (i, b)⟩⟩ := rfl

def family (i : E) (v : Fin m) : Finset E :=
  univ.filter fun j => A.host false j = A.host false i ∧ A.host true j = A.host true i ∧ A.block j = v

private def flag (b : Bool) : E ↪ E × Bool := ⟨fun i => (i, b), fun _ _ h => congrArg Prod.fst h⟩

private theorem pool_at (i : E) (b : Bool) (v : Fin m) :
    A.pool (A.host b i, v, A.lane b i) = (A.family i v).map (flag b) := by
  ext ⟨j, c⟩
  simp only [pool, position, family, mem_filter, mem_univ, true_and, Prod.mk.injEq, mem_map]
  constructor
  · rintro ⟨hs, hv, hp⟩
    obtain ⟨rfl, he, he'⟩ := (A.lanes _ _ _ _).mp ⟨hs, hp⟩
    exact ⟨j, ⟨he, he', hv⟩, rfl⟩
  · rintro ⟨x, ⟨hs, ht, hv⟩, eq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    obtain ⟨hs', hp⟩ := (A.lanes x i b b).mpr ⟨rfl, hs, ht⟩
    exact ⟨hs', hv, hp⟩

theorem inventory_at (i : E) (b : Bool) (v : Fin m) :
    A.inventory (A.host b i) v (A.lane b i) = (A.family i v).card := by
  rw [inventory, pool_at, card_map]

theorem prior_at (i : E) (b : Bool) :
    A.prior (i, b) = ((A.family i (A.block i)).filter (fun j => A.key j < A.key i)).card := by
  rw [prior, position, pool_at, filter_map, card_map]
  rfl

theorem rank_eq (i : E) (b : Bool) :
    rank A.inventory (A.point (i, b)) = rank A.inventory (A.point (i, false)) := by
  have he : port (A.inventory (A.host b i)) (A.lane b i) =
      port (A.inventory (A.host false i)) (A.lane false i) := by
    funext v
    simp only [port, inventory_at]
  simp only [rank, point_val, he, prior_at]

variable {u v K d' : ℕ} {r : Inventory H m d'} (L : Layout (append A.inventory r) u v K)

noncomputable def loc (i : E) (b : Bool) := L.portSlots (extendL A.inventory r (A.point (i, b)))

theorem col_eq (i : E) (b : Bool) : (A.loc L i b).2 = (A.loc L i (!b)).2 := by
  apply Fin.ext
  unfold loc
  rw [L.ordinal, L.ordinal, rank_extendL, rank_extendL, A.rank_eq i b, A.rank_eq i (!b)]

theorem row_eq (i j : E) (b c : Bool) :
    (A.loc L i b).1 = (A.loc L j c).1 ↔ b = c ∧
      A.host false i = A.host false j ∧ A.host true i = A.host true j ∧
      rank A.inventory (A.point (i, false)) / (2 * u) = rank A.inventory (A.point (j, false)) / (2 * u) := by
  unfold loc
  rw [L.row_eq, rank_extendL, rank_extendL, A.rank_eq i b, A.rank_eq j c]
  change (A.host b i = A.host c j ∧ (Fin.castAddEmb d') (A.lane b i) = (Fin.castAddEmb d') (A.lane c j)) ∧ _ ↔ _
  rw [(Fin.castAddEmb d').injective.eq_iff, A.lanes, and_assoc, and_assoc]

end Channels
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

/-! # Internal channel inventories from a posted core diagram -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent

namespace BatchDescent.PackRows.Channels

variable {E : Type} [Fintype E] {H m d : ℕ} (A : Channels E H m d)

theorem total_eq : ∑ i, total (A.inventory i) = 2 * Fintype.card E := by
  have he := Fintype.card_congr A.point
  unfold Endpoints Slots Blocks at he
  simp_rw [Fintype.card_sigma, Fintype.card_fin] at he
  rw [Fintype.card_prod, Fintype.card_bool, mul_comm] at he
  exact he.symm

theorem arity_eq (i : Fin H) (j : Fin m) :
    arity (A.inventory i) j =
      ∑ e, ((if A.host false e = i ∧ A.block e = j then 1 else 0) +
            (if A.host true e = i ∧ A.block e = j then 1 else 0)) := by
  let s := Finset.univ.filter (fun t : E × Bool => A.host t.2 t.1 = i ∧ A.block t.1 = j)
  have h (k : Fin d) : A.inventory i j k = (s.filter (fun t => A.lane t.2 t.1 = k)).card := by
    simp only [inventory, pool, position, s, Finset.filter_filter, Prod.mk.injEq, and_assoc]
  unfold arity
  simp_rw [h]
  rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ _)]
  unfold s
  rw [Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun e _ => (Fintype.sum_bool _).trans (Nat.add_comm ..)

end BatchDescent.PackRows.Channels

namespace Assembly.Scheme.Posting
open BatchDescent.PackRows Packing Coloring
open scoped Classical

variable {F T : Type} [Field F] {x y : Wire} {L : Fringe x y T} {h z : ℕ}
    {S : Scheme F} {r : S.format.obj} {G : HostNet F L h z}
    (p : S.Posting r G) (hz : 0 < z)

include hz in
theorem neighbor (i : G.E) (b : Bool) :
    (r (p.host (side G i b))).1 (p.index (side G i b) (side G i (!b))) =
      p.host (side G i (!b)) := by
  cases b
  · exact p.target hz i
  · have he := (p.internal (G.units.bits.symm (i, ⟨0, hz⟩))).1
    change S.peer r (p.toSeating.ends (endBit G i false _)).1 =
      some (p.toSeating.ends (endBit G i true _)).1 at he
    rw [(p.ordered _ _ _).1, (p.ordered _ _ _).1] at he
    have hr := (p.proper _ _ he).1
    rw [peer, p.link] at hr
    exact congrArg (fun j : S.Span => j.1.1) (Option.some.inj hr)

def lane (b : Bool) (i : G.E) : Fin (2 * 2 ^ S.d) :=
  finProdFinEquiv (finTwoEquiv.symm b, p.index (side G i b) (side G i (!b)))

def channels (p : S.Posting r G) (hz : 0 < z) : BatchDescent.PackRows.Channels G.E (2 ^ S.m) (2 ^ S.h) (2 * 2 ^ S.d) where
  host b i := p.host (side G i b)
  block i := p.block (G.ix i)
  lane := p.lane
  key i := (p.stub i false).val
  lanes i j b c := by
    constructor
    · rintro ⟨he, hl⟩
      obtain ⟨hb, ht⟩ := Prod.mk.inj (finProdFinEquiv.injective hl)
      have eq := finTwoEquiv.symm.injective hb
      subst c
      have ho : p.host (side G i (!b)) = p.host (side G j (!b)) := by
        rw [← p.neighbor hz i b, ← p.neighbor hz j b, he, ht]
      cases b
      · exact ⟨rfl, he, ho⟩
      · exact ⟨rfl, ho, he⟩
    · rintro ⟨rfl, hl, hr⟩
      have eq (b) : side G i b = side G j b := by
        cases b
        · exact p.host.injective hl
        · exact p.host.injective hr
      simp only [lane, eq, and_self]
  unique i j hi hb he := by
    apply p.distinct hz
    unfold span spanAt
    rw [hi, hb, Fin.ext he]

theorem channels_arity (i : G.V) (j : Cell h) :
    arity ((p.channels hz).inventory (p.host i)) (p.block j) = degree G.pair (i, j) := by
  rw [BatchDescent.PackRows.Channels.arity_eq, degree_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp [channels, side, arityCost, HostNet.pair, Prod.ext_iff]

end Assembly.Scheme.Posting
end OAI.LinearAlgebra.MatrixExponent
end

/-!
# Recovering the internal channel order from local metadata

The key of a source endpoint is its own stub index. At a destination
it is the peer stub index in the local pattern. Lane sizes and copy
ordinals can thus be computed without looking at other host positions.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring BatchDescent.PackRows Packing
open scoped Classical

namespace Pattern

variable {F : Type} {d k e : ℕ} (p : Pattern F d k e)

/-- The oriented lane and source stub of a positive internal span. -/
def inner (i : B e) : Option (Fin (2 * 2 ^ d) × B e) :=
  if p.width 0 i = 0 then none else
  (p.peer 0 i).map fun a =>
    let t := p.direction 0 i
    (finProdFinEquiv (finTwoEquiv.symm t, a.1), if t then a.2.2 else i)

def innerCount (j : Fin (2 * 2 ^ d)) :=
  (Finset.univ.filter fun i => ∃ a, p.inner i = some (j, a)).card

def innerPrior (j : Fin (2 * 2 ^ d)) (z : B e) :=
  (Finset.univ.filter fun i => ∃ a, p.inner i = some (j, a) ∧ a < z).card

end Pattern

namespace Scheme.Posting

variable {F T : Type} [Field F] {x y : Wire} {L : Fringe x y T} {h z : ℕ}
    {S : Scheme F} {r : S.format.obj} {G : HostNet F L h z}
    (p : S.Posting r G) (hz : 0 < z)

include hz in
theorem inner_spec (i : G.E) (t : Bool) :
    (S.pattern r (p.span i t).1).inner (p.stub i t) = some (p.lane t i, p.stub i false) := by
  have hw := p.length i t
  have hd := p.dir i t
  have hp := p.link i t
  change (S.pattern r (p.span i t).1).width 0 (p.stub i t) = z at hw
  change (S.pattern r (p.span i t).1).direction 0 (p.stub i t) = t at hd
  change (S.pattern r (p.span i t).1).peer 0 (p.stub i t) = _ at hp
  rw [Pattern.inner, hw, if_neg hz.ne', hp, hd]
  cases t <;> rfl

theorem found (a : S.Span) (hs : 0 < S.width r a) (hv : (S.peer r a).isSome) :
    ∃ i : G.E × Bool, p.span i.1 i.2 = a := by
  obtain ⟨q, hq⟩ := p.toSeating.ends.surjective ⟨a, ⟨0, hs⟩⟩
  have he : (p.toSeating.ends q).1 = a := congrArg Sigma.fst hq
  rcases q with (i|e)|(i|e)
  · rw [← he, p.input] at hv
    cases hv
  · obtain ⟨⟨i, j⟩, rfl⟩ := G.units.bits.symm.surjective e
    exact ⟨(i, false), (p.ordered i false j).1.symm.trans he⟩
  · rw [← he, p.output] at hv
    cases hv
  · obtain ⟨⟨i, j⟩, rfl⟩ := G.units.bits.symm.surjective e
    exact ⟨(i, true), (p.ordered i true j).1.symm.trans he⟩

include hz in
theorem inner_iff (i : B S.m) (j : B S.h) (s : B S.e) (l : Fin (2 * 2 ^ S.d)) (u : B S.e) :
    (S.pattern r (i, j, 0)).inner s = some (l, u) ↔
      ∃ w : G.E × Bool, (p.channels hz).position w = (i, j, l) ∧
        p.stub w.1 w.2 = s ∧ p.stub w.1 false = u := by
  constructor
  · intro he
    let a : S.Span := ((i, j, 0), s)
    have hw : 0 < S.width r a := by
      by_contra! h
      have ha : (S.pattern r (i, j, 0)).width 0 s = 0 := Nat.eq_zero_of_le_zero h
      simp [Pattern.inner, ha] at he
    have hv : (S.peer r a).isSome := by
      cases hl : (S.pattern r (i, j, 0)).peer 0 s with
      | none => simp [Pattern.inner, hl] at he
      | some v => simp [a, peer, hl]
    obtain ⟨⟨w, t⟩, eq⟩ := p.found a hw hv
    have hp := p.inner_spec hz w t
    have hs : p.stub w t = s := congrArg Prod.snd eq
    rw [hs, eq, he] at hp
    obtain ⟨hl, hu⟩ := Prod.mk.inj (Option.some.inj hp.symm)
    exact ⟨(w, t), Prod.ext (congrArg (·.1.1) eq) (Prod.ext (congrArg (·.1.2.1) eq) hl), hs, hu⟩
  · rintro ⟨⟨w, t⟩, hp, rfl, rfl⟩
    change (p.host (side G w t), p.block (G.ix w), p.lane t w) = (i, j, l) at hp
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hp |>.imp_right Prod.mk.inj
    exact p.inner_spec hz w t

private theorem filtered (i : B S.m) (j : B S.h) (l : Fin (2 * 2 ^ S.d)) (P : B S.e → Prop)
    [DecidablePred P] :
    (((p.channels hz).pool (i, j, l)).filter (fun w => P (p.stub w.1 false))).card =
      (Finset.univ.filter fun s => ∃ u, (S.pattern r (i, j, 0)).inner s = some (l, u) ∧ P u).card := by
  let A := p.channels hz
  have get (w : G.E × Bool) (hw : w ∈ A.pool (i, j, l)) :
      (S.pattern r (i, j, 0)).inner (p.stub w.1 w.2) = some (l, p.stub w.1 false) :=
    (p.inner_iff hz _ _ _ _ _).mpr ⟨w, (Finset.mem_filter.mp hw).2, rfl, rfl⟩
  refine Finset.card_bij (fun w _ => p.stub w.1 w.2) ?_ ?_ ?_
  · intro w hw
    obtain ⟨hw, hp⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, get w hw, hp⟩
  · intro x hx y hy he
    have hx' := (Finset.mem_filter.mp hx).1
    have hy' := (Finset.mem_filter.mp hy).1
    have hh := get x hx'
    rw [he, get y hy'] at hh
    have hk : A.key x.1 = A.key y.1 := congrArg Fin.val (Prod.mk.inj (Option.some.inj hh.symm)).2
    have ht := (Finset.mem_filter.mp hx').2.trans (Finset.mem_filter.mp hy').2.symm
    obtain ⟨hb, hl, _⟩ := (A.lanes _ _ _ _).mp ⟨congrArg Prod.fst ht, congrArg (·.2.2) ht⟩
    exact Prod.ext (A.unique _ _ hl (congrArg (·.2.1) ht) hk) hb
  · intro s hs
    obtain ⟨u, hu, hp⟩ := (Finset.mem_filter.mp hs).2
    obtain ⟨w, hw, he, hf⟩ := (p.inner_iff hz _ _ _ _ _).mp hu
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, ?_⟩, he⟩
    rwa [hf]

theorem channels_count (i : B S.m) (j : B S.h) (l : Fin (2 * 2 ^ S.d)) :
    (p.channels hz).inventory i j l = (S.pattern r (i, j, 0)).innerCount l := by
  simpa [Channels.inventory, Pattern.innerCount] using p.filtered hz i j l (fun _ => True)

theorem channels_prior (i : G.E) (b : Bool) :
    (p.channels hz).prior (i, b) =
      (S.pattern r (p.span i b).1).innerPrior (p.lane b i) (p.stub i false) :=
  p.filtered hz _ _ _ (fun k => k < p.stub i false)

end Scheme.Posting
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # The dictionary product equals the product of occurrence tables -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Pieces
open Assembly Coloring PackRows Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {d u v K p : ℕ}
  {l : Inventory (2 ^ S.m) (2 ^ S.h) d} (B : Pieces S r l v p)

def equiv : units S r (bundleSize v p) ≃ Endpoints l :=
  Equiv.sigmaCongrRight fun i => Equiv.sigmaCongrRight (B.locate i)

def slots : S.Pin r ≃ Endpoints l × Payload v (Fin p) :=
  (join S r _ B.uniform).symm.trans (B.equiv.prodCongr finProdFinEquiv.symm)

def inside (L : PackRows.Layout l u v K) : S.Pin r ↪ Address v K × Row (Fin (2 * v)) (Fin (2 * u)) (Fin p) :=
  B.slots.toEmbedding.trans <| (L.portSlots.prodMap (.refl _)).trans
    (Equiv.prodAssoc _ _ _).toEmbedding

theorem inside_join (L : PackRows.Layout l u v K) (x : units S r (bundleSize v p))
    (t : Fin (bundleSize v p)) :
    B.inside L (join S r _ B.uniform (x, t)) =
      ((L.portSlots (B.equiv x)).1, (L.portSlots (B.equiv x)).2, finProdFinEquiv.symm t) := by
  unfold inside slots
  simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  rfl

def Room := ∀ i j, arity (l i) j ≤ u

include B in
theorem fits (ha : Room (l := l) (u := u)) (i j) :
    Fintype.card (Parts.Unit (pattern S r i j) (bundleSize v p)) ≤ u := by
  rw [Fintype.card_congr (B.locate i j), Fintype.card_sigma]
  simpa only [Fintype.card_fin, arity] using ha i j

def index (ha : Room (l := l) (u := u)) : Index l u :=
  fun i j => (B.locate i j).symm.toEmbedding.trans (Parts.number _ _ (B.fits ha i j))

variable [Field F]

private theorem eval_entry (ha : Room (l := l) (u := u))
    (y : Endpoints l → Payload v (Fin p) → Bool) (i j) :
    entry S u v p (labels S r i j) (padded (B.index ha) y i j) =
      ∏ k : Coloring.B S.k, S.table r (i, j, k) (Function.uncurry y ∘ B.slots ∘ S.port r (i, j, k)) := by
  unfold entry labels
  rw [Equiv.symm_apply_apply]
  unfold entryAt
  dsimp only
  rw [dif_pos ⟨B.uniform i j, B.fits ha i j⟩]
  unfold Parts.value
  apply Finset.prod_congr rfl
  intro k _
  unfold Scheme.table
  apply congrArg
  funext s t
  let a := (Parts.join _ _ (B.uniform i j)).symm ⟨(k, s), t⟩
  have he : B.index ha i j (B.locate i j a.1) = Parts.number _ _ (B.fits ha i j) a.1 := by
    simp [index]
  change padded (B.index ha) y i j (Parts.number _ _ (B.fits ha i j) a.1, finProdFinEquiv.symm a.2) =
    y ⟨i, j, B.locate i j a.1⟩ (finProdFinEquiv.symm a.2)
  rw [← he, padded_at]

theorem product (ha : Room (l := l) (u := u)) (L : PackRows.Layout l u v K)
    (y : Address v K × Row (Fin (2 * v)) (Fin (2 * u)) (Fin p) → Bool) :
    (∏ i, ∏ j, entry S u v p (labels S r i j)
      (padded (B.index ha) (fun z t => y ((L.portSlots z).1, (L.portSlots z).2, t)) i j)) =
    ∏ v, S.table r v (y ∘ B.inside L ∘ S.port r v) := by
  simp only [Fintype.prod_prod_type, eval_entry]
  rfl

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Pieces
end

/-!
# Padded port slots

Check one row at a time by table lookup. The routing description names
the port sockets actually consumed. Every other socket must be zero
to avoid introducing multiplicities when summing over private wires.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
open Classical Transcript

variable {H m d u v K : ℕ} {l : Inventory H m d} {P X : Type}

def Layout.Padded (L : Layout l u v K) (x : Address v K × Fin (2 * u) → Payload v P → Bool) : Prop :=
  ∀ i ∉ Set.range L.portSlots, ∀ t, x i t = false

private theorem used (L : Layout l u v K) (r : Address v K) (s : Fin (2 * u)) :
    (∃ j, L.moves r.1 (j, r.2, s) = true) ↔ (r, s) ∈ Set.range L.portSlots := by
  simp only [Layout.moves, decide_eq_true_eq]
  constructor
  · rintro ⟨_, i, _, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨((L.tableSlots i).1.2, (L.tableSlots i).2), i, ?_, hi⟩
    exact Prod.ext (Prod.ext ((L.bin_eq i).trans (congrArg (·.1.1) hi)) rfl) rfl

private abbrev Pins (v u : ℕ) (P : Type) := Route v u ⊕ (Fin (2 * u) × Payload v P)

private def ok (x : Pins v u P → Bool) : Prop :=
  ∀ s, (¬∃ j : Socket v u, x (.inl (j, j.1, s)) = true) → ∀ t, x (.inr (s, t)) = false

variable (F : Type) [Field F] (control : Fin K → Route v u → X ⊕ Bool)
    (port : Fin K → Socket v u → Payload v P → X ⊕ Bool)

private def tap (r : Address v K) : Pins v u P → X ⊕ Bool
  | .inl j => control r.1 (j.1, r.2, j.2.2)
  | .inr t => port r.1 (r.2, t.1) t.2

def zeroTest (x : X → Bool) : F :=
  ∏ r, if ok (Sum.elim x id ∘ tap control port r) then 1 else 0

variable {F}

theorem packed_zero [Fintype P] [Fintype X] {w j a : ℕ}
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (ha : 3 ≤ a) (hb : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ a)
    (hwidth : Fintype.card (Route v u) + Fintype.card (Fin (2 * u) × Payload v P) < j)
    (hrows : Fintype.card (Address v K) ≤ 2 ^ j) :
    WideWeight F a (SortTables F w) (zeroTest F control port) (4 * Fintype.card X + 11000 * 2 ^ j * (1 + j)) :=
  dictionary hj hj' ha hb (by rw [Fintype.card_sum]; exact hwidth) hrows
    (fun x => if ok x then 1 else 0) (tap control port)

variable {control port}

theorem zeroTest_eq (L : Layout l u v K) (x : X → Bool) (hm : ∀ g, Sum.elim x id ∘ control g = L.moves g) :
    zeroTest F control port x = if L.Padded (readPort port x) then 1 else 0 := by
  have eq (r : Address v K) : ok (Sum.elim x id ∘ tap control port r) ↔
      ∀ s, (r, s) ∉ Set.range L.portSlots → ∀ t, readPort port x (r, s) t = false := by
    change (∀ s, (¬∃ j, (Sum.elim x id ∘ control r.1) (j, r.2, s) = true) →
      ∀ t, readPort port x (r, s) t = false) ↔ _
    simp only [hm, used]
  simp only [zeroTest, Finset.prod_boole, Finset.mem_univ, forall_const, eq]
  congr 1
  exact propext ⟨fun h i => h i.1 i.2, fun h r s => h (r, s)⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

/-!
# Uniform scale choices for the exact batch descent

The number of terminal blocks and the maximum number of rows in a
bin have independent polynomial bounds in the desired width saving.
Only after fixing these bounds do we choose the fraction of the
address length available for a bundle.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Packing Filter

variable (F : Type) [Field F]

structure Recipe where
  b : ℕ
  n : ℕ
  e : ℕ
  H : ℕ
  C : ℝ
  beats : ∀ j : ℕ, 0 < j → Reduction F 8 3 (b ^ j) (n * j) (e ^ j) (H ^ j) ((1 / 2) ^ j) C

theorem recipe (h : ¬Tagged.Hard F) : Nonempty (Recipe F) := by
  obtain ⟨b, n, e, H, C, _, _, beat⟩ := Packing.beats (.inr h) 8 (by decide)
  exact ⟨⟨b, n, e, H, C, fun j hj => beat j hj F⟩⟩

namespace Recipe
variable {F} (P : Recipe F)

theorem b_pos : 0 < P.b := by simpa using (P.beats 1 Nat.one_pos).unit
theorem H_pos : 0 < P.H := by simpa using (P.beats 1 Nat.one_pos).overhead

def group (j : ℕ) := (P.H + 5) * j
def blocks (R j : ℕ) := R * j + (P.n * j) * P.group j
def batch (R j z : ℕ) := 2 ^ (P.blocks R j) * (P.b ^ j * z)

theorem group_room (j : ℕ) (hj : 1 ≤ j) :
    12 * (P.H ^ j : ℕ) ≤ (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ (P.group j) := by
  have hp : (P.H : ℝ) ≤ (2 : ℝ) ^ P.H := by exact_mod_cast (Nat.lt_two_pow_self (n := P.H)).le
  rw [group, pow_mul, ← mul_pow, pow_add, Nat.cast_pow]
  calc
    _ ≤ (12 : ℝ) ^ j * ((2 : ℝ) ^ P.H) ^ j := by
      gcongr
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12) hj
    _ = (12 * (2 : ℝ) ^ P.H) ^ j := (mul_pow _ _ _).symm
    _ ≤ _ := by apply pow_le_pow_left₀ (by positivity); linarith [pow_pos (by norm_num : (0 : ℝ) < 2) P.H]

theorem expand {a b : Wire} (G : Diagram F a b) (hg : G.Trivalent)
    {M j z : ℕ} (hsize : Fintype.card G.V + wd a + wd b ≤ M)
    (hj : 1 ≤ j) (hz : 0 < z) (R : ℕ) :
    let h := P.blocks R j
    let u := P.b ^ j * z
    (Stack.start G h u).Expands (P.H ^ j * (5 * 2 ^ h * M * P.b ^ j)) (fun Q : HostNet F _ (R * j) z =>
      Q.seats ≤ P.H ^ j * (2 * M * 2 ^ h) ∧ Q.Bounded 3 (8 ^ (P.e ^ j)) ((P.H ^ j : ℕ) * (6 * (u : ℝ))) ∧
      Q.X ≤ (P.batch R j z : ℝ) * ((3 + P.C) * (1 / 2 : ℝ) ^ j * M + P.C * (wd a + wd b : ℕ)) ∧
      Q.seats ≤ P.H ^ j * (Stack.start G h u).seats ∧ Q.mass ≤ 10 * (P.H ^ j) * (P.batch R j z) * M ∧
      (∀ p, Q.past p ≤ 6 * u * (P.H ^ j) * 2 ^ (P.group j)) ∧ (Stack.start G h u).Tracks Q (P.H ^ j)) :=
  Stack.reduce (P.beats j hj) (pow_le_one₀ (by norm_num) (by norm_num)) G hg M (P.group j)
    (R * j) z hsize hz rfl le_rfl (P.group_room j hj)

private theorem power_le (b j : ℕ) : b ^ j ≤ 2 ^ (b * j) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := b)).le j

theorem parameters (R Q W B J : ℕ) (hB : 5 + Q + P.b + W ≤ B)
    {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ w : ℕ in atTop, ∃ j z : ℕ, J ≤ j ∧ 1 ≤ j ∧ 2 ^ (B * j) ≤ w ∧ w ≤ 2 ^ (2 * B * j) ∧
      0 < z ∧ 2 ^ (W * j) ∣ z ∧
      16 * (2 ^ (Q * j) * P.b ^ j) * z ≤ w ∧ w ≤ 32 * (2 ^ (Q * j) * P.b ^ j) * z ∧
      0 < P.batch R j z ∧ (P.batch R j z : ℝ) ≤ ((2 : ℝ) ^ w : ℝ) ^ κ := by
  let v := R + 2 * B + P.n * (P.H + 5)
  obtain ⟨j₀, h₀⟩ := eventually_atTop.mp (replication hk v)
  filter_upwards [scales B (max j₀ J) (by omega)] with w hw
  obtain ⟨j, hj, hj', hl, hu⟩ := hw
  have hr : 32 * (2 ^ (Q * j) * P.b ^ j) * 2 ^ (W * j) ≤ w := calc
    _ ≤ 2 ^ 5 * (2 ^ (Q * j) * 2 ^ (P.b * j)) * 2 ^ (W * j) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 (Nat.mul_le_mul_left _ (power_le P.b j)))
    _ = 2 ^ (5 + (Q * j + P.b * j) + W * j) := by simp only [pow_add]
    _ ≤ 2 ^ (B * j) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    _ ≤ _ := hl
  have hb := P.b_pos
  obtain ⟨z, hz, hdz, hlo, hup⟩ := fill (by positivity) (by positivity) hr
  have hd : 0 < P.batch R j z := by unfold batch; positivity
  refine ⟨j, z, (le_max_right _ _).trans hj, hj', hl, hu, hz, hdz, hlo, hup, hd, ?_⟩
  have hjw : 2 ^ j ≤ w := (Nat.pow_le_pow_right (by decide) (by nlinarith : j ≤ B * j)).trans hl
  have hwidth : P.b ^ j * z ≤ w := calc
    _ ≤ (16 * 2 ^ (Q * j)) * (P.b ^ j * z) := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ _ := by simpa [mul_assoc] using hlo
  have hlayers : P.blocks R j + 2 * B * j ≤ v * j ^ 2 := by
    unfold blocks group v
    nlinarith only [Nat.mul_le_mul_left (R + 2 * B) (show j ≤ j ^ 2 by nlinarith)]
  have hbatch : P.batch R j z ≤ 2 ^ (v * j ^ 2) := calc
    _ ≤ 2 ^ (P.blocks R j) * 2 ^ (2 * B * j) := Nat.mul_le_mul_left _ (hwidth.trans hu)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hlayers
  exact (show (P.batch R j z : ℝ) ≤ (2 : ℝ) ^ (v * j ^ 2) by exact_mod_cast hbatch).trans
    (h₀ j ((le_max_left _ _).trans hj) w hjw)

end Recipe
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end


