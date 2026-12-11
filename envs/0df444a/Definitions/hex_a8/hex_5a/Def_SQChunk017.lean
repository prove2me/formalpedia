-- Prove2me | Definitions.hex_a8.hex_5a.Def_SQChunk017
-- name    : SQChunk017
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T20:27:03.0626+00:00
-- url     : https://prove2.me/theorems/a85a9636-b3b3-5078-8009-6e1e668c062f
-- title:
--   Square exponentiation chunk 17
-- statement:
--   Chunk 17 of the modular Lean proof of the square-exponentiation spectral problem, in topo order after SQChunk016.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_17.metadata.json.

import Definitions.hex_ec.hex_b3.Def_SQChunk001
import Definitions.hex_62.hex_98.Def_SQChunk002
import Definitions.hex_7a.hex_b2.Def_SQChunk003
import Definitions.hex_f8.hex_fa.Def_SQChunk004
import Definitions.hex_97.hex_2a.Def_SQChunk012
import Definitions.hex_c7.hex_c8.Def_SQChunk013
import Definitions.hex_da.hex_47.Def_SQChunk014
import Definitions.hex_a4.hex_b5.Def_SQChunk015
import Definitions.hex_89.hex_6b.Def_SQChunk016
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Log

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Install.SumOut -/
section
/-! # Packing whole fibres into bins of twice the average capacity -/

namespace OAI.LinearAlgebra.MatrixExponent.Install
open Finset

theorem exists_bins {α β : Type} [Fintype α] [DecidableEq β] (group : α → β) (u v : ℕ)
    (hs : ∀ y, (Finset.univ.filter (fun x => group x = y)).card ≤ u)
    (hu : 0 < u) (hc : Fintype.card α ≤ v * u) :
    ∃ e : α ↪ Fin v × Fin (2 * u), ∀ x y, group x = group y → (e x).1 = (e y).1 := by
  classical
  by_cases hv : v = 0
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp (by simpa [hv] using hc)
    exact ⟨⟨isEmptyElim, fun x => isEmptyElim x⟩, fun x => isEmptyElim x⟩
  let _ : NeZero v := ⟨hv⟩
  let bin (p : β → Fin v) (s : Finset β) (j : Fin v) :=
    univ.filter (fun x => group x ∈ s ∧ p (group x) = j)
  have assign (s : Finset β) : ∃ p, ∀ j, (bin p s j).card ≤ 2 * u := by
    induction s using Finset.induction with
    | empty => exact ⟨fun _ => 0, by simp [bin]⟩
    | insert y s hy ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨i, hi⟩ := Fintype.exists_card_fiber_le_of_card_le_mul (f := p ∘ group)
        (n := u) (by simpa using hc)
      let q := Function.update p y i
      refine ⟨q, fun j => ?_⟩
      by_cases he : i = j
      · subst j
        have sub : bin q (insert y s) i ⊆
            univ.filter (fun x => (p ∘ group) x = i) ∪ univ.filter (fun x => group x = y) := by
          intro x hx
          by_cases h : group x = y
          · simp [h]
          · have := (mem_filter.mp hx).2.2
            simp [q, h] at this
            simp [this]
        exact (card_le_card sub).trans ((card_union_le _ _).trans (by simpa [two_mul] using Nat.add_le_add hi (hs y)))
      · apply (card_le_card ?_).trans (hp j)
        intro x hx
        by_cases h : group x = y
        · simp [bin, q, h, he] at hx
        · simpa [bin, q, h] using hx
  let s := univ.image group
  obtain ⟨p, hp⟩ := assign s
  have index (j : Fin v) : ∃ f : α → Fin (2 * u), Set.InjOn f (bin p s j) := by
    obtain ⟨e⟩ : Nonempty (bin p s j ↪ Fin (2 * u)) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hp j)
    refine ⟨fun x => if h : x ∈ bin p s j then e ⟨x, h⟩ else ⟨0, by omega⟩, ?_⟩
    intro x hx y hy he
    simp only [mem_coe] at hx hy
    simp only [dif_pos hx, dif_pos hy] at he
    exact congrArg Subtype.val (e.injective he)
  choose f hf using index
  have mem (x : α) : x ∈ bin p s (p (group x)) := by simp [bin, s]
  let pack (x : α) := (p (group x), f (p (group x)) x)
  have inj : Function.Injective pack := by
    intro x y e
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    rw [h₁] at h₂
    exact hf _ (h₁ ▸ mem x) (mem y) h₂
  exact ⟨⟨pack, inj⟩, fun _ _ h => congrArg p h⟩

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-! # Pushing a weighted network through deterministic postprocessing -/

namespace OAI.LinearAlgebra.MatrixExponent.Install

theorem push {F I J : Type} [Field F] [Fintype J] {a b : Wire}
    {f : Val a → Val b → F} {m n : ℕ} (hf : Net F a b f m) (i : I ≃ slots b)
    {g : (I → Bool) → (J → Bool)} (hg : BNet F g n)
    (valid : (J → Bool) → Prop) (orig : (I → Bool) → F) (result : (J → Bool) → F)
    (h : ∀ x y, f x y ≠ 0 → let z := bits b y ∘ i
      valid (g z) ∧ result (g z) = orig z) :
    ∃ v ≤ m + n, ∃ (c : Wire) (j : J ≃ slots c) (k : Val a → Val c → F),
      Net F a c k v ∧ (∀ x y, k x y ≠ 0 → valid (bits c y ∘ j)) ∧
      ∀ x, (∑ y, f x y * orig (bits b y ∘ i)) = ∑ y, k x y * result (bits c y ∘ j) := by
  let c := word (Fintype.card J)
  let _ : DecidableEq (Val c) := valDecidableEq c
  let j : J ≃ slots (word (Fintype.card J)) := Fintype.equivOfCardEq (by simp)
  let emit (y : Val b) := (bits c).symm (g (bits b y ∘ i) ∘ j.symm)
  have eqn (y) : bits c (emit y) ∘ j = g (bits b y ∘ i) := by
    simp [emit, Function.comp_def]
  obtain ⟨u, hu, emit_net⟩ := hg b c i j
  refine ⟨m + u, Nat.add_le_add_left hu m, c, j, _, hf.comp emit_net, ?_, ?_⟩
  · intro x z hz
    by_contra hn
    apply hz
    apply Finset.sum_eq_zero
    intro y _
    change f x y * (@ite F (emit y = z) (valDecidableEq c _ _) 1 0) = 0
    by_cases hy : f x y = 0
    · simp [hy]
    · have ne : emit y ≠ z := by
        rintro rfl
        exact hn (by rw [eqn]; exact (h x y hy).1)
      simp [ne]
  · intro x
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    change _ = f x y * result (bits c (emit y) ∘ j)
    by_cases hy : f x y = 0
    · simp [hy]
    · rw [eqn, (h x y hy).2]

end OAI.LinearAlgebra.MatrixExponent.Install
end

/-! # Summing a weight over hidden indices -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Install.Weight
open Classical

variable {F I J : Type} [Field F] [Fintype I] [Fintype J]

private theorem free (a : Wire) : Net F .unit a (fun _ _ => 1) (wd a) := by
  induction a with
  | unit => exact Net.empty
  | bit => exact Net.table _ _ _ (by decide)
  | pair a b ha hb =>
    simpa only [one_mul, wd] using (ha.par hb).pre (.unit' _)

private theorem sum_aux (b : Wire) (j : J ≃ slots b) {f : (I ⊕ J → Bool) → F} {m : ℕ} (h : Weight F f m) :
    Weight F (fun x => ∑ y : J → Bool, f (Sum.elim x y)) (Fintype.card I + Fintype.card J + m) := by
  intro a i
  obtain ⟨n, hn, k⟩ := h (.pair a b) (i.sumCongr j)
  obtain ⟨u, hu, id⟩ := DNet.id F a
  have G := ((id.par (free b)).pre (.unit' _)).comp k
  refine ⟨u + wd b + n, ?_, ?_⟩
  · simpa [Fintype.card_congr i, Fintype.card_congr j] using Nat.add_le_add (Nat.add_le_add_right hu (wd b)) hn
  have he (x : Val a) (y : Val b) : bits (.pair a b) (x, y) ∘ (i.sumCongr j) =
      Sum.elim (bits a x ∘ i) (bits b y ∘ j) := by funext z; cases z <;> rfl
  convert G using 1
  funext x _
  change (∑ y : J → Bool, f (Sum.elim (bits a x ∘ i) y)) = ∑ p : Val a × Val b,
    ((if x = p.1 then 1 else 0) * 1) * f (bits (.pair a b) p ∘ (i.sumCongr j))
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [mul_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, he]
  let e := (bits b).trans (j.symm.arrowCongr (Equiv.refl Bool))
  exact (e.sum_comp (fun y => f (Sum.elim (bits a x ∘ i) y))).symm

theorem sum_out {f : (I ⊕ J → Bool) → F} {m : ℕ} (h : Weight F f m) :
    Weight F (fun x => ∑ y : J → Bool, f (Sum.elim x y)) (Fintype.card I + Fintype.card J + m) :=
  sum_aux (word (Fintype.card J)) (Fintype.equivOfCardEq (by simp)) h

end OAI.LinearAlgebra.MatrixExponent.Install.Weight
end

section
/-! # Running a finite family of circuits on shared input bits -/

namespace OAI.LinearAlgebra.MatrixExponent.Install.BNet

theorem finite_share {F I J C : Type} [Field F] [Fintype I] [Fintype J] [Fintype C]
    {m : ℕ} (f : C → (I → Bool) → J → Bool) (h : ∀ c, BNet F (f c) m) :
    BNet F (fun x (p : C × J) => f p.1 x p.2)
      (Fintype.card I + Fintype.card C * (5 * Fintype.card I + m)) := by
  classical
  refine Fintype.induction_empty_option
    (P := fun T => ∀ f : T → (I → Bool) → J → Bool, (∀ c, BNet F (f c) m) →
      BNet F (fun x (p : T × J) => f p.1 x p.2)
        (Fintype.card I + Fintype.card T * (5 * Fintype.card I + m)))
    ?_ ?_ ?_ C f h
  · intro A B _ e ih g hg
    let := Fintype.ofEquiv B e.symm
    have h' := (ih (g ∘ e) (fun c => hg (e c))).rename (.refl I) (e.prodCongr (.refl J))
    rw [Fintype.card_congr e] at h'
    convert h' using 1
    funext x ⟨b, j⟩
    simp
  · intro g _
    have h' : Depends (fun x (p : PEmpty × J) => g p.1 x p.2) 0 := fun p => p.1.elim
    simpa using h'.bnet F
  · intro A _ ih g hg
    have h' := (hg none).pair (ih (fun a => g (some a)) (fun a => hg (some a)))
    convert h'.rename (.refl I) optionProdEquiv.symm using 1
    · funext x ⟨a, j⟩
      cases a <;> rfl
    · rw [Fintype.card_option]
      ring

end OAI.LinearAlgebra.MatrixExponent.Install.BNet
end

section
/-!
# Assigning endpoint records to batches

Compute a bucket mask for each batch and look up the mask bit at
each endpoint's source. The batch is active if the mask is nonempty.
The lookup works for repeated source identifiers.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {I J : Type}

private def masked (x : Bus I J ⊕ I → Bool) : Records I J :=
  Sum.elim (fun i => x (.inl (.inl i)) && x (.inr i)) (fun z => x (.inl (.inr z)))

private theorem masked_local : Depends (masked (I := I) (J := J)) 2 := by
  classical
  rintro (i | z)
  · refine ⟨{.inl (.inl i), .inr i}, by simp, fun x y he => ?_⟩
    exact congrArg₂ Bool.and (he _ (by simp)) (he _ (by simp))
  · exact ⟨{.inl (.inr z)}, by simp, fun _ _ he => he _ (by simp)⟩

variable (F : Type) [Field F] {w r : ℕ} (ids : slots (word w) → Fin r)

private abbrev Port (w r : ℕ) := Bus (Idx w) (Fin r)

private def oneBatch (q j : ℕ) (x : Port w r → Bool) : Unit ⊕ Port w r → Bool :=
  Sum.elim (fun _ => decide (∃ i, bucket q j (x ∘ Sum.inl) i = true))
    (select (fun v => Control.decode w (v ∘ ids)) q j x)

private theorem oneBatch_net (q j : ℕ) :
    BNet F (oneBatch ids q j) (100000 * 2 ^ w * ((1 + w) ^ 4 + r)) := by
  have hb := Control.bucket_bnet F w q j
  have test := (hb.pull (Sum.inl : Idx w → Port w r)).comp (BNet.any F (Idx w))
  have both := hb.parallel (BNet.id F (Idx w × Fin r))
  have get := (Control.read_net F w).pull (Sum.map id (Prod.map id ids))
  have mask := (BNet.id F (Port w r)).pair (both.comp get)
  have mark := (masked_local (I := Idx w) (J := Fin r)).bnet F
  have all := test.pair (mask.comp mark)
  convert all.mono (n := 100000 * 2 ^ w * ((1 + w) ^ 4 + r)) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_slots, wd_word, localCost]
    have hp := Nat.one_le_pow w 2 (by decide)
    ring_nf
    omega) using 1
  funext x z
  cases z with
  | inl b =>
    rw [Bool.eq_iff_iff]
    simp only [oneBatch, Sum.elim_inl, Function.comp_apply, decide_eq_true_eq]
    rfl
  | inr z => cases z <;> rfl

private theorem batches_net (q t : ℕ) :
    BNet F (batches (fun v => Control.decode w (v ∘ ids)) q t)
      (10000000 * 2 ^ t * 2 ^ w * ((1 + w) ^ 4 + r)) := by
  have k := BNet.share t (fun j => oneBatch ids q j.val) (fun j => oneBatch_net F ids q j.val)
  let layout : Idx t × (Unit ⊕ Port w r) ≃ Bus (Idx t) (Port w r) :=
    (Equiv.prodSumDistrib _ _ _).trans ((Equiv.prodUnique _ Unit).sumCongr (.refl _))
  have h := k.rename (.refl _) layout
  convert h.mono (n := 10000000 * 2 ^ t * 2 ^ w * ((1 + w) ^ 4 + r)) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring_nf
    omega) using 1
  funext x z
  cases z <;> rfl

theorem Plan.distribute_net (p : Plan) (F : Type) [Field F] :
    BNet F p.distribute (10000000 * 2 ^ (p.g + p.t) * 2 ^ p.width * ((1 + p.width) ^ 4 + p.layer.r)) := by
  have k := BNet.family p.g (fun _ => batches p.idOf p.q p.t)
    (fun _ => batches_net F p.ids p.q p.t)
  apply (k.rename (.refl _) p.layout).mono
  rw [pow_add]
  exact le_of_eq (by ring)

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-!
# Grouped transports before batching

The count and width of candidate groups may depend on the fixed
height ratio. The total width actually used must have a uniform bound.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

structure Grid where
  g : ℕ
  b : ℕ
  r : ℕ
  orientation : Fin r
  ids : slots (word b) → Fin r
  disjoint : ∀ i, ids i ≠ orientation

namespace Grid

variable (p : Grid)

abbrev Ports := Idx p.g × Bus (Idx p.b) (Fin p.r)

def block (x : p.Ports → Bool) (i : Idx p.g) (j : Bus (Idx p.b) (Fin p.r)) : Bool := x (i, j)

noncomputable def idOf (v : Fin p.r → Bool) : Idx p.b :=
  Control.decode p.b (v ∘ p.ids)

def Valid (n : ℕ) (x : p.Ports → Bool) : Prop :=
  (∀ i, Aligned p.orientation p.idOf (p.block x i)) ∧
    (∑ i, (marked (p.block x i)).card) ≤ n

open Classical in
noncomputable def close (F : Type) [Field F] (x : p.Ports → Bool) : F :=
  if ∀ i, Closed p.orientation (p.block x i) then 1 else 0

def Open (F : Type) [Field F] (h v m n : ℕ) : Prop :=
  ∃ (b : Wire) (e : p.Ports ≃ slots b) (f : Val (Tagged.inputs h (word v)) → Val b → F),
    Net F (Tagged.inputs h (word v)) b f m ∧
    (∀ x y, f x y ≠ 0 → p.Valid n (bits b y ∘ e)) ∧
    ∀ x, Tagged.tag F h (word v) x () = ∑ y, f x y * p.close F (bits b y ∘ e)

end Grid

def Plan.grid (p : Plan) : Grid :=
  ⟨p.g, p.width, p.layer.r, p.layer.orientation, p.ids, p.disjoint⟩

/-- Configurable core transports in fixed groups, with endpoint
payloads padded to a common chunk length. -/
def GroupProtocol (F : Type) [Field F] : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ τ : ℝ, 0 < τ → ∃ Y : ℝ, 0 < Y ∧ ∃ B J : ℕ,
    ∀ A : ℕ, J ≤ A → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ h : ℕ in Filter.atTop,
      ∃ (p : Grid) (m n : ℕ), (p.b : ℝ) ≤ τ * h ∧ B + 18 ≤ p.b ∧ p.g + p.b ≤ h + B ∧
        Y * (h : ℝ) ^ A ≤ p.r ∧ 1 + p.b ≤ p.r ∧ p.r ≤ h ^ A ∧
        (n : ℝ) * p.r ≤ C * (2 : ℝ) ^ h * (h : ℝ) ^ A ∧
        (m : ℝ) ≤ (2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ ζ ∧ p.Open F h (h ^ A) m n

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-!
# Sizing the installation

The slack in each group is one batch. Choosing its exponent below the
group height absorbs the excess candidate capacity. Rounding the total
installed width to a power of two costs a factor at most two.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

private theorem round_up (n : ℕ) (hn : 0 < n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  cases h : Nat.clog 2 n with
  | zero => simp; omega
  | succ k =>
    have hk : 2 ^ k < n := Nat.pow_lt_of_lt_clog (by omega)
    rw [pow_succ]
    omega

private theorem reserve (g q B h n : ℕ) (hh : g + q ≤ h) (hn : n ≤ 2 ^ (g + (q + 18 + B))) :
    ∃ o, 1 ≤ o ∧ o ≤ g + (B + 36) ∧
      (n + 2 ^ g * 2 ^ q) * 131072 ≤ 2 ^ o * 2 ^ q ∧
      2 ^ o * 2 ^ (q + 18) * 2 ≤ 2 ^ 37 * (n + 2 ^ h) := by
  let N := n + 2 ^ g * 2 ^ q
  let a := Nat.clog 2 N
  have hq : q ≤ a := by
    have h : 2 ^ q ≤ N := by
      apply le_trans _ (Nat.le_add_left ..)
      exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    simpa [a, Nat.clog_pow] using Nat.clog_mono_right 2 h
  have ha : a ≤ g + (q + 18 + B) + 1 := by
    apply Nat.clog_le_of_le_pow
    have hl : 2 ^ (g + q) ≤ 2 ^ (g + (q + 18 + B)) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at hl
    rw [pow_succ]
    omega
  let o := 17 + a - q
  have he : 2 ^ o * 2 ^ q = 2 ^ 17 * 2 ^ a := by rw [← pow_add, show o + q = 17 + a by omega, pow_add]
  refine ⟨o, by omega, by omega, ?_, ?_⟩
  · rw [he, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) N)
  · have hp : N ≤ n + 2 ^ h := by
      unfold N
      rw [← pow_add]
      exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hh) _
    have hs := (round_up N (by unfold N; positivity)).trans (Nat.mul_le_mul_left 2 hp)
    calc
      2 ^ o * 2 ^ (q + 18) * 2 = (2 ^ o * 2 ^ q) * 2 ^ 18 * 2 := by rw [pow_add]; ring
      _ = 2 ^ 36 * 2 ^ a := by rw [he]; ring
      _ ≤ 2 ^ 36 * (2 * (n + 2 ^ h)) := Nat.mul_le_mul_left _ hs
      _ = _ := by ring

theorem Grid.plan_exists (G : Grid) (h B n : ℕ)
    (hb : B + 18 ≤ G.b) (hc : G.g + G.b ≤ h + B) (hr : 1 + G.b ≤ G.r)
    (hn : n ≤ 2 ^ (G.g + G.b)) :
    ∃ p : Plan, p.grid = G ∧ p.layer.l ≤ G.b ∧ G.r ≤ p.layer.u ∧
      p.layer.u ≤ 2 * G.r ∧ p.g + p.t ≤ G.g + B + 36 ∧
      (n + 2 ^ G.g * 2 ^ p.q) * 131072 ≤ 2 ^ p.layer.o * 2 ^ p.q ∧
      2 ^ p.layer.o * 2 ^ p.layer.l * p.layer.u ≤ 2 ^ 37 * (n + 2 ^ h) * G.r := by
  obtain ⟨g, b, r, orientation, ids, disjoint⟩ := G
  change B + 18 ≤ b at hb
  change g + b ≤ h + B at hc
  change 1 + b ≤ r at hr
  obtain ⟨q, hq⟩ : ∃ q, b = q + 18 + B := ⟨b - B - 18, by omega⟩
  subst b
  obtain ⟨o, ho, ht, hcap, hcost⟩ := reserve g q B h n (by omega) hn
  let l : Layer := ⟨q + 18, 2 * r, o, g + (B + 36) - o, B, r, orientation, by omega, ho, by omega⟩
  have he : o + (g + (B + 36) - o) = g + (B + 36) := by omega
  let f : Idx g × Idx (B + 36) ≃ Idx (o + (g + (B + 36) - o)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_prod, Fintype.card_fin, he, pow_add])
  let p : Plan := ⟨l, g, B + 36, q, f, by change q + 18 + B ≤ B + 36 + q; omega,
    le_rfl, ids, disjoint⟩
  refine ⟨p, rfl, Nat.le_add_right .., ?_, le_rfl, ?_, hcap, ?_⟩
  · change r ≤ 2 * r
    omega
  · exact (Nat.add_assoc g B 36).ge
  · change 2 ^ o * 2 ^ (q + 18) * (2 * r) ≤ 2 ^ 37 * (n + 2 ^ h) * r
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right r hcost

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-! # Converting bounded groups into candidate batches -/

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {F : Type} [Field F] {h v m n : ℕ}

theorem Grid.Open.trim {G : Grid} (ho : G.Open F h v m n) :
    G.Open F h v m (min n (2 ^ (G.g + G.b))) := by
  obtain ⟨b, e, f, hf, hx, he⟩ := ho
  refine ⟨b, e, f, hf, fun x y hy => ?_, he⟩
  obtain ⟨ha, hb⟩ := hx x y hy
  refine ⟨ha, le_min hb ?_⟩
  trans ∑ _ : Idx G.g, 2 ^ G.b
  · exact Finset.sum_le_sum (fun _ _ => (Finset.card_le_card (Finset.subset_univ _)).trans_eq
      (Finset.card_fin _))
  · simp [pow_add]

theorem Plan.compile (p : Plan) (ho : p.grid.Open F h v m n)
    (hc : (n + 2 ^ p.g * 2 ^ p.q) * 131072 ≤ 2 ^ p.layer.o * 2 ^ p.q) :
    ∃ m' ≤ m + 10000000 * 2 ^ (p.g + p.t) * 2 ^ p.width * ((1 + p.width) ^ 4 + p.layer.r),
      p.layer.Open F h v m' := by
  obtain ⟨b, e, f, hf, hv, hs⟩ := ho
  have hw (x y) (hne : f x y ≠ 0) : p.Valid (bits b y ∘ e) := by
    obtain ⟨ha, hb⟩ := hv x y hne
    exact ⟨ha, (Nat.mul_le_mul_right _ (Nat.add_le_add_right hb _)).trans hc⟩
  obtain ⟨t, ht, c, i, g, hg, hw, he⟩ := push hf e (p.distribute_net F)
    p.layer.Valid (p.close F) (p.layer.close F) (fun x y hy => p.distributed F _ (hw x y hy))
  exact ⟨t, ht, c, i, g, hg, hw, fun x => (hs x).trans (he x)⟩

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-!
# Cost of distributing the transports

The distribution cost can depend on the excess capacity `B`, which
is fixed before the height tends to infinity. The coefficient in the
bound on installed payload is independent of `B`.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

private theorem Plan.capacity (p : Plan) : p.layer.o + p.layer.c = p.g + p.t := by
  have he := Fintype.card_congr p.partition
  simp only [Fintype.card_prod, Fintype.card_fin, ← pow_add] at he
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) he.symm

private theorem Plan.expense (p : Plan) {h B A : ℕ} (hh : B + 36 ≤ h) (ha : 4 ≤ A)
    (hg : p.g + p.width ≤ h + B) (ht : p.g + p.t ≤ p.g + B + 36)
    (hu : p.layer.u ≤ 2 * p.layer.r) (hr : p.layer.r ≤ h ^ A) :
    10000000 * 2 ^ (p.g + p.t) * 2 ^ p.width * ((1 + p.width) ^ 4 + p.layer.r) + p.layer.work ≤
      1000000000 * 2 ^ (2 * B + 36) * 2 ^ h * h ^ A := by
  have scale : 2 ^ (p.g + p.t) * 2 ^ p.width ≤ 2 ^ (2 * B + 36) * 2 ^ h := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have big : h ≤ h ^ A := Nat.le_pow (by omega)
  have fourth : (1 + p.width) ^ 4 ≤ 81 * h ^ A := calc
    (1 + p.width) ^ 4 ≤ (3 * h) ^ 4 := Nat.pow_le_pow_left (by omega) _
    _ = 81 * h ^ 4 := by ring
    _ ≤ 81 * h ^ A := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ha)
  have overhead : (1 + p.width) ^ 4 + p.layer.r ≤ 82 * h ^ A := by omega
  have inner : 1 + p.layer.o + p.layer.c + 2 ^ p.width * (1 + p.width + p.layer.u) ≤
      2 ^ p.width * (10 * h ^ A) := by
    have cap := p.capacity
    calc
      _ ≤ 2 ^ p.width * (1 + p.layer.o + p.layer.c) + 2 ^ p.width * (1 + p.width + p.layer.u) :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) _
      _ ≤ _ := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have hw : p.layer.work ≤ 2 ^ (p.g + p.t) * 2 ^ p.width * (10 * h ^ A) := by
    unfold Layer.work
    rw [p.capacity, Nat.add_assoc 1 p.layer.l, mul_assoc]
    exact Nat.mul_le_mul_left _ inner
  calc
    _ ≤ 10000000 * 2 ^ (p.g + p.t) * 2 ^ p.width * (82 * h ^ A) + 2 ^ (p.g + p.t) * 2 ^ p.width * (10 * h ^ A) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ overhead) hw
    _ = 820000010 * (2 ^ (p.g + p.t) * 2 ^ p.width) * h ^ A := by ring
    _ ≤ 1000000000 * (2 ^ (2 * B + 36) * 2 ^ h) * h ^ A :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) scale)
    _ = _ := by ring

private theorem Plan.installed (p : Plan) {n h A : ℕ} {C : ℝ}
    (hr : p.layer.r ≤ h ^ A)
    (hn : (n : ℝ) * p.layer.r ≤ C * (2 : ℝ) ^ h * (h : ℝ) ^ A)
    (hc : 2 ^ p.layer.o * 2 ^ p.layer.l * p.layer.u ≤ 2 ^ 37 * (n + 2 ^ h) * p.layer.r) :
    (2 : ℝ) ^ p.layer.o * (2 : ℝ) ^ p.layer.l * p.layer.u ≤ (2 ^ 37 * (C + 1)) * (2 : ℝ) ^ h * (h : ℝ) ^ A := by
  have hv : (p.layer.r : ℝ) ≤ (h : ℝ) ^ A := by exact_mod_cast hr
  calc
    _ ≤ (2 : ℝ) ^ 37 * (n + (2 : ℝ) ^ h) * p.layer.r := by exact_mod_cast hc
    _ = (2 : ℝ) ^ 37 * (n * p.layer.r + (2 : ℝ) ^ h * p.layer.r) := by ring
    _ ≤ (2 : ℝ) ^ 37 * (C * (2 : ℝ) ^ h * (h : ℝ) ^ A + (2 : ℝ) ^ h * (h : ℝ) ^ A) := by gcongr
    _ = _ := by ring

private theorem absorb {s h A m D : ℕ} {ζ : ℝ} (hh : 0 < h)
    (hm : (m : ℝ) ≤ (2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ (ζ / 2))
    (hD : (↑(D + 2) : ℝ) ≤ (h : ℝ) ^ (ζ / 2)) (hcost : s ≤ m + D * 2 ^ h * h ^ A) :
    (s : ℝ) ≤ (2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ ζ := by
  have hd : (D : ℝ) + 2 ≤ (h : ℝ) ^ (ζ / 2) := by simpa using hD
  have hsquared : (h : ℝ) ^ (ζ / 2) + D ≤ (h : ℝ) ^ ζ := by
    have he : (h : ℝ) ^ ζ = (h : ℝ) ^ (ζ / 2) * (h : ℝ) ^ (ζ / 2) := by
      rw [← Real.rpow_add (by exact_mod_cast hh), add_halves]
    rw [he]
    nlinarith [Nat.cast_nonneg (α := ℝ) D]
  calc
    (s : ℝ) ≤ m + (D : ℝ) * (2 : ℝ) ^ h * (h : ℝ) ^ A := by exact_mod_cast hcost
    _ ≤ (2 : ℝ) ^ h * (h : ℝ) ^ A * ((h : ℝ) ^ (ζ / 2) + D) := by linarith only [hm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsquared (by positivity)

theorem open_of_groups {F : Type} [Field F] (hg : GroupProtocol F) : OpenProtocol F := by
  obtain ⟨C, hC, H⟩ := hg
  refine ⟨2 ^ 37 * (C + 1), by linarith, fun τ hτ => ?_⟩
  obtain ⟨Y, hY, B, J, hJ⟩ := H τ hτ
  refine ⟨Y, hY, J + 4, fun A hA ζ hζ => ?_⟩
  let D := 1000000000 * 2 ^ (2 * B + 36)
  have grow := (tendsto_rpow_atTop (half_pos hζ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hJ A (by omega) _ (half_pos hζ), grow.eventually_ge_atTop (D + 2 : ℕ),
    Filter.eventually_ge_atTop (B + 36)] with h Hh hD hh
  obtain ⟨G, m, n, hl, hb, hcap, hwidth, hr, hr', hn, hm, ho⟩ := Hh
  obtain ⟨p, rfl, hle, hu, hu', hpt, hp, hv⟩ :=
    G.plan_exists h B (min n (2 ^ (G.g + G.b))) hb hcap hr (min_le_right ..)
  obtain ⟨s, hs, hs'⟩ := p.compile ho.trim hp
  refine ⟨p.layer, s, le_trans (by exact_mod_cast hle) hl,
    hwidth.trans (by exact_mod_cast hu), ?_, ?_, hs'⟩
  · apply p.installed hr' hn
    exact hv.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (min_le_left ..) _)))
  · have hcost : s + p.layer.work ≤ m + D * 2 ^ h * h ^ A := by
      have he := p.expense hh (by omega : 4 ≤ A) hcap hpt hu' hr'
      exact (Nat.add_le_add_right hs _).trans ((Nat.add_assoc ..).le.trans (Nat.add_le_add_left he m))
    exact absorb (by omega) hm hD hcost

end OAI.LinearAlgebra.MatrixExponent.Install
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Lookup.Single -/
section
/-! # Uniqueness of the guessed multiplicities and their product -/

namespace OAI.LinearAlgebra.MatrixExponent.Lookup

variable {F : Type} [Field F]

def expected (a : Wire) (xs : List (Val a)) :
    (l : ℕ) → Val (tree l a) → Val (tree l (count a))
  | 0, z => bits _ (xs.count z)
  | l + 1, z => (expected a xs l z.1, expected a xs l z.2)

def weight (a : Wire) (f : Val a → F) :
    (l : ℕ) → Val (tree l a) → Val (tree l (count a)) → F
  | 0, z, c => f z ^ value _ c
  | l + 1, z, c => weight a f l z.1 c.1 * weight a f l z.2 c.2

private theorem fold_queries (a : Wire) (z : Val a) (ok : Bool) (k : ℕ) :
    (List.replicate k (query a z)).foldl (step a) (ok, zero _) = (ok, bits _ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', List.foldl_append, ih]
    simp [step, query, bits, Function.iterate_succ_apply']

theorem fold_dict (a : Wire) (xs : List (Val a)) (l : ℕ)
    (z : Val (tree l a)) (c : Val (tree l (count a))) (ok : Bool) :
    ((flatten l (dict a l z c)).flatMap (group a xs)).foldl (step a) (ok, zero _) =
      (ok && decide (expected a xs l z = c), zero _) := by
  induction l generalizing ok with
  | zero =>
    simp only [flatten, dict, List.flatMap_singleton, group, List.foldl_append]
    rw [fold_queries a z ok]
    rfl
  | succ l ih =>
    simp only [flatten, dict, List.flatMap_append, List.foldl_append, ih, expected]
    simp [Prod.ext_iff, Bool.and_assoc]

private theorem product_counts (a : Wire) (xs zs : List (Val a)) (f : Val a → F)
    (hn : zs.Nodup) (hall : ∀ z, z ∈ zs) :
    (zs.map fun z => f z ^ xs.count z).prod = (xs.map f).prod := by
  rw [← List.prod_toFinset _ hn, Finset.prod_list_map_count xs f]
  symm
  apply Finset.prod_subset
  · exact fun i _ => List.mem_toFinset.mpr (hall i)
  · intro i _ hi
    rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr hi), pow_zero]

private theorem weight_expected (a : Wire) (f : Val a → F) (xs : List (Val a))
    (hxs : xs.length < 2 ^ (wd a + 1)) (l : ℕ) (z : Val (tree l a)) :
    weight a f l z (expected a xs l z) = ((flatten l z).map fun x => f x ^ xs.count x).prod := by
  induction l with
  | zero =>
    simp only [weight, expected, flatten, List.map_singleton, List.prod_singleton]
    rw [value_bits (List.count_le_length.trans_lt hxs)]
  | succ l ih =>
    simp only [weight, expected, flatten, List.map_append, List.prod_append, ih]

theorem weight_lookup (a : Wire) (f : Val a → F) (x z : Val (tree (wd a) a))
    (hn : (flatten (wd a) z).Nodup) (hall : ∀ y : Val a, y ∈ flatten (wd a) z) :
    weight a f (wd a) z (expected a (flatten (wd a) x) (wd a) z) =
      ((flatten (wd a) x).map f).prod := by
  have len (l : ℕ) (x : Val (tree l a)) : (flatten l x).length = 2 ^ l := by
    induction l with
    | zero => rfl
    | succ l ih => simp [flatten, ih, pow_succ, mul_two]
  have hxs : (flatten (wd a) x).length < 2 ^ (wd a + 1) := by
    rw [len, pow_succ]
    have := pow_pos (by decide : 0 < 2) (wd a)
    omega
  rw [weight_expected a f _ hxs, product_counts _ _ _ _ hn hall]

end OAI.LinearAlgebra.MatrixExponent.Lookup
end

section
/-!
# Simultaneous evaluation at all query positions

One sorting call handles query rows and a fixed dictionary carrying
guessed counts. The trace contracts the count wires with binary weights.
Exactly one assignment passes the scan, including in positive characteristic.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Lookup

variable (K : Type) [Field K] (a : Wire)

theorem queries_net (l : ℕ) :
    DNet K (tree l a) (tree l (row a)) (queries a l) (2 ^ l * wd (row a)) := by
  induction l with
  | zero =>
    rw [pow_zero, one_mul]
    exact ((DNet.id K a).par (const_net K (state a) (false, zero _))).pre (.unit' _)
  | succ l ih =>
    rw [pow_succ, mul_two, add_mul]
    exact ih.par ih

theorem dict_net (l : ℕ) (z : Val (tree l a)) :
    DNet K (tree l (count a)) (tree l (row a)) (dict a l z) (2 ^ l * wd (row a)) := by
  induction l with
  | zero =>
    rw [pow_zero, one_mul]
    have payload := ((const_net K .bit true).par (DNet.id K (count a))).pre
      ((Rewire.unit' _).comp (.swap _ _))
    exact ((const_net K a z).par payload).pre ((Rewire.unit' _).comp (.swap _ _))
  | succ l ih =>
    rw [pow_succ, mul_two, add_mul]
    exact (ih z.1).par (ih z.2)

theorem weights_net (f : Val a → K) (l : ℕ) (z : Val (tree l a)) :
    Net K .unit (tree l (count a)) (fun _ y => weight a f l z y) (2 ^ l * (wd a + 1)) := by
  induction l with
  | zero =>
    rw [pow_zero, one_mul]
    exact weight_net K _ (f z)
  | succ l ih =>
    rw [pow_succ, mul_two, add_mul]
    exact ((ih z.1).par (ih z.2)).pre (.unit' .unit)

private theorem batch (f : Val a → K) (z : Val (tree (wd a) a))
    (hn : (flatten (wd a) z).Nodup) (hall : ∀ y : Val a, y ∈ flatten (wd a) z)
    {sort : Val (tree (wd a + 1) (row a)) → Val (tree (wd a + 1) (row a))} {m : ℕ}
    (hs : DNet K (tree (wd a + 1) (row a)) (tree (wd a + 1) (row a)) sort m)
    (he : ∀ x c, flatten (wd a + 1) (sort (queries a (wd a) x, dict a (wd a) z c)) =
      (flatten (wd a) (dict a (wd a) z c)).flatMap (group a (flatten (wd a) x))) :
    ∃ v ≤ m + 2006 * 2 ^ (wd a) * (1 + wd a),
      Net K (tree (wd a) a) .unit (fun x _ => ((flatten (wd a) x).map f).prod) v := by
  let t := wd a
  have prep := (queries_net K a t).par (dict_net K a t z)
  obtain ⟨v, hv, accept⟩ := (prep.comp hs).comp (scan_net K a (t + 1))
  have pin := Net.table (F := K) .bit .unit (fun b _ => if b then 1 else 0) (by decide)
  have test := accept.comp pin
  have valid : Net K (.pair (tree t a) (tree t (count a))) .unit
      (fun y _ => if expected a (flatten t y.1) t z = y.2 then 1 else 0) (v + 1) := by
    convert test using 1
    funext y u
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have eqn : scan a (t + 1) (sort (queries a t y.1, dict a t z y.2)) =
        decide (expected a (flatten t y.1) t z = y.2) := by
      unfold scan
      rw [he, fold_dict a (flatten t y.1) t z y.2 true, Bool.true_and]
    simp only [eqn, decide_eq_true_eq]
  have out := ((valid.par (weights_net K a f t z)).pre (.unit' _)).trace
  refine ⟨v + 1 + 2 ^ t * (wd a + 1), ?_, ?_⟩
  · have h2 : 0 < 2 ^ t := pow_pos (by decide) _
    simp only [wd, wd_word, pow_succ] at hv
    change v + 1 + 2 ^ t * (wd a + 1) ≤ m + 2006 * 2 ^ t * (1 + wd a)
    nlinarith only [h2, hv]
  · simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      t, weight_lookup a f _ z hn hall] using out

/-- The constant is uniform over extensions, table arities and entries. -/
theorem lookup_net {F : Type} [Field F] {p : ℝ} (hp : 1 ≤ p) (hs : Sorting F p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type) (_ : Field K) (_ : Algebra F K) (a : Wire) (f : Val a → K),
      ∃ v : ℕ, Net K (tree (wd a) a) .unit (fun x _ => ((flatten (wd a) x).map f).prod) v ∧
        (v : ℝ) ≤ C * (2 : ℝ) ^ wd a * (1 + (wd a : ℝ)) ^ p := by
  obtain ⟨C, hC⟩ := hs
  refine ⟨max C 0 + 2006, by linarith [le_max_right C 0], ?_⟩
  intro K _ _ a f
  obtain ⟨z, sort, m, hn, hall, ⟨w, hw, hsort⟩, hm, he⟩ := hC a
  have hsort' : DNet K (tree (wd a + 1) (row a)) (tree (wd a + 1) (row a)) sort m := by
    refine ⟨w, hw, ?_⟩
    simpa only [apply_ite (algebraMap F K), map_one, map_zero] using hsort.map (algebraMap F K)
  obtain ⟨v, hv, hnet⟩ := batch K a f z hn hall hsort' he
  refine ⟨v, hnet, ?_⟩
  have h : (1 + (wd a : ℝ)) ≤ (1 + (wd a : ℝ)) ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + (wd a : ℝ) by simp) hp
  calc
    (v : ℝ) ≤ m + 2006 * (2 : ℝ) ^ wd a * (1 + (wd a : ℝ)) := by exact_mod_cast hv
    _ ≤ C * (2 : ℝ) ^ wd a * (1 + (wd a : ℝ)) ^ p +
        2006 * (2 : ℝ) ^ wd a * (1 + (wd a : ℝ)) ^ p :=
      add_le_add hm (mul_le_mul_of_nonneg_left h (by positivity))
    _ = (C + 2006) * (2 : ℝ) ^ wd a * (1 + (wd a : ℝ)) ^ p := by ring
    _ ≤ _ := by gcongr; exact le_max_left _ _

end OAI.LinearAlgebra.MatrixExponent.Lookup
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Lookup.Network -/
/-!
# Substituting batched lookups into a wide network

A vertex of arity `t` uses batches of `2^t` copies. Repeating these to reach
a common batch size `2^u` costs at most a constant times `(1 + u)^(p - 1)`
per incident bit per copy, with one extra unit per vertex.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Lookup

variable {K : Type} [Field K] {a b : Wire}

private def paired (k : Val a → Val b → K) (x : Val (.pair a b)) (_ : Val .unit) : K :=
  k x.1 x.2

private theorem power_paired (k : Val a → Val b → K) (d : ℕ)
    (x : Val (.pair (copies a d) (copies b d))) :
    power (paired k) d (zipCopies a b d x) (unitCopies d) = power k d x.1 x.2 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [power, paired, zipCopies, unitCopies, ih]

private theorem split_batch {k : Val a → Val b → K} {t v : ℕ}
    (h : Net K (tree t (.pair a b)) .unit
      (fun x _ => ((flatten t x).map (fun z => k z.1 z.2)).prod) v) :
    Net K (copies a (2 ^ t)) (copies b (2 ^ t)) (power k (2 ^ t)) (v + 2 ^ t * wd b) := by
  let d := 2 ^ t
  have g : Net K (copies (.pair a b) d) (copies .unit d) (power (paired k) d) v :=
    h.rewire (.treeCopies (.pair a b) t) (.unitCopies d)
      (fun x _ => power_tree (paired k) t x (unitCopies d))
  have j := (g.pre (.zipCopies a b d)).post (.unitCopies d)
  simp only [power_paired] at j
  simpa only [wd_copies] using j.curry

private theorem vertex_cost {C p : ℝ} (hC : 1 ≤ C) (hp : 1 ≤ p) {t u v b : ℕ}
    (ht : t ≤ u) (hb : b ≤ t) (hv : (v : ℝ) ≤ C * (2 : ℝ) ^ t * (1 + (t : ℝ)) ^ p) :
    ((2 ^ (u - t) * (v + 2 ^ t * b) : ℕ) : ℝ) ≤
      (C + 1) * (2 : ℝ) ^ u * (1 + (u : ℝ)) ^ (p - 1) * (1 + (t : ℝ)) := by
  have hbase : 1 ≤ 1 + (t : ℝ) := by simp
  have hb' : (b : ℝ) ≤ (1 + (t : ℝ)) ^ p := calc
    (b : ℝ) ≤ (t : ℝ) := by exact_mod_cast hb
    _ ≤ 1 + (t : ℝ) := by linarith
    _ ≤ _ := by simpa using Real.rpow_le_rpow_of_exponent_le hbase hp
  have hpow : (2 : ℝ) ^ (u - t) * 2 ^ t = 2 ^ u := by rw [← pow_add, Nat.sub_add_cancel ht]
  have hsplit : (1 + (t : ℝ)) ^ p = (1 + (t : ℝ)) ^ (p - 1) * (1 + (t : ℝ)) := by
    rw [Real.rpow_sub (by positivity), Real.rpow_one, div_mul_cancel₀ _ (by positivity)]
  push_cast
  calc
    _ ≤ 2 ^ (u - t) * (C * 2 ^ t * (1 + (t : ℝ)) ^ p + 2 ^ t * (1 + (t : ℝ)) ^ p) := by gcongr
    _ = (C + 1) * (2 : ℝ) ^ u * (1 + (t : ℝ)) ^ (p - 1) * (1 + (t : ℝ)) := by rw [← hpow, hsplit]; ring
    _ ≤ _ := by gcongr

/-- A uniform sorting bound suffices for arbitrary labels and all extensions. -/
theorem lookup_network {F : Type} [Field F] {p : ℝ} (hp : 1 ≤ p) (hs : Sorting F p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type) (_ : Field K) (_ : Algebra F K)
      (u : ℕ) (L : Set (Table K)) (a b : Wire) (k : Val a → Val b → K) (s : ℕ),
      Wide K u L a b k s →
      ∃ v : ℕ, Net K (copies a (2 ^ u)) (copies b (2 ^ u)) (power k (2 ^ u)) v ∧
        (v : ℝ) ≤ C * (2 : ℝ) ^ u * s * (1 + (u : ℝ)) ^ (p - 1) := by
  obtain ⟨C, hC, batch⟩ := lookup_net hp hs
  refine ⟨C + 1, by linarith, ?_⟩
  intro K fk ak u L a b k s h
  rw [mul_right_comm ((C + 1) * (2 : ℝ) ^ u)]
  apply h.substitute
  intro A B f hab
  let t := wd A + wd B
  obtain ⟨v, hv, hb⟩ := batch K fk ak (.pair A B) (fun z => f z.1 z.2)
  let d := 2 ^ (u - t)
  refine ⟨d * (v + 2 ^ t * wd B), ?_, vertex_cost hC hp hab (Nat.le_add_left _ _) hb⟩
  have hpow : 2 ^ t * d = 2 ^ u := by dsimp [d, t]; rw [← pow_add, Nat.add_sub_of_le hab]
  rw [← hpow]
  exact ((split_batch (k := f) hv).power d).rewire
    (.joinCopies A (2 ^ t) d) (.joinCopies B (2 ^ t) d) (power_join f (2 ^ t) d)

end OAI.LinearAlgebra.MatrixExponent.Lookup

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Radix.Short -/
section
/-!
# Checking a tagged permutation by sorting

Mark the labelled inputs and the proposed outputs with opposite bits.
Sort by the common address and payload, ignoring empty slots. Since
input labels are distinct, a permutation is characterized by consecutive
pairs with equal keys and opposite marks. Their order within a pair is free.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Radix

private def side {α : Type} (b : Bool) (xs : List (Bool × α)) : List α :=
  (xs.filter (fun r => r.1 == b)).map Prod.snd

private def paired {α : Type} : List (Bool × α) → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => x.1 ≠ y.1 ∧ x.2 = y.2 ∧ paired xs

private theorem paired_iff {α : Type} [LinearOrder α] (xs : List (Bool × α))
    (hs : xs.Pairwise (fun i j => i.2 ≤ j.2)) (hn : (side false xs).Nodup) :
    paired xs ↔ (side false xs).Perm (side true xs) := by
  induction xs using List.twoStepInduction with
  | nil => simp [paired, side]
  | singleton x => obtain ⟨_ | _, _⟩ := x <;> simp [paired, side]
  | cons_cons x y xs ih _ =>
    obtain ⟨hx, hys⟩ := List.pairwise_cons.mp hs
    obtain ⟨hy, hxs⟩ := List.pairwise_cons.mp hys
    have mate (h : (side false (x::y::xs)).Perm (side true (x::y::xs))) :
        x.1 ≠ y.1 ∧ x.2 = y.2 := by
      have hn' : (side x.1 (x::y::xs)).Nodup := by
        cases x.1
        · exact hn
        · exact h.nodup hn
      have hp : (side x.1 (x::y::xs)).Perm (side (!x.1) (x::y::xs)) := by
        cases x.1
        · exact h
        · exact h.symm
      have hm := hp.subset (show x.2 ∈ side x.1 (x::y::xs) by simp [side])
      have hmy : x.2 ∈ side (!x.1) (y::xs) := by simpa [side] using hm
      obtain ⟨z, hz, he⟩ := List.mem_map.mp hmy
      have ey : x.2 = y.2 := by
        apply le_antisymm (hx y (by simp))
        rw [← he]
        rcases List.mem_cons.mp (List.mem_filter.mp hz).1 with rfl | h
        · exact le_rfl
        · exact hy _ h
      refine ⟨fun e => ?_, ey⟩
      simp [side, e, ey] at hn'
    by_cases good : x.1 ≠ y.1 ∧ x.2 = y.2
    · have drop (b : Bool) : side b (x::y::xs) = x.2 :: side b xs := by
        obtain ⟨p, u⟩ := x
        obtain ⟨q, v⟩ := y
        cases p <;> cases q <;> cases b <;> simp_all [side]
      rw [drop] at hn
      simp only [paired, good.1, good.2, ne_eq, not_false_eq_true, true_and, drop, List.perm_cons]
      exact ih hxs (List.nodup_cons.mp hn).2
    · exact iff_of_false (fun h => good ⟨h.1, h.2.1⟩) (fun h => good (mate h))

private abbrev recWire (n : ℕ) := word (n + 1)
private abbrev pairState (n : ℕ) := word (n + 3)

private def pairStep (n : ℕ) (s : Val (pairState n)) (r : Val (recWire n)) :
    Val (pairState n) :=
  (s.1 && (!s.2.1 || (decide (s.2.2.1 ≠ r.1) && decide (s.2.2.2 = r.2))), !s.2.1, r)

private def slotStep (n : ℕ) (s : Val (pairState n)) (r : Val (slot (recWire n))) :
    Val (pairState n) := if r.1 then s else pairStep n s r.2

private def finish (n : ℕ) (s : Val (pairState n)) : Bool := s.1 && !s.2.1

private theorem skip_empty (n : ℕ) (xs : List (Val (slot (recWire n)))) (s : Val (pairState n)) :
    xs.foldl (slotStep n) s = (real xs).foldl (pairStep n) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b, r⟩ := x
    cases b <;> simp [slotStep, real, ih]

private theorem check_pairs (n : ℕ) (xs : List (Val (recWire n))) (ok : Bool)
    (last : Val (recWire n)) :
    finish n (xs.foldl (pairStep n) (ok, false, last)) = true ↔ ok = true ∧ paired xs := by
  induction xs using List.twoStepInduction generalizing ok last with
  | nil => simp [finish, paired]
  | singleton x => simp [finish, pairStep, paired]
  | cons_cons x y xs ih _ =>
    simp [pairStep, paired, Bool.and_eq_true, ih, and_assoc]

variable (F : Type) [Field F]

private theorem slot_net (n : ℕ) :
    DNet F (.pair (pairState n) (slot (recWire n))) (pairState n)
      (fun x => slotStep n x.1 x.2) (500 * (n + 1)) := by
  have old := DNet.fst F (pairState n) (slot (recWire n))
  have next := DNet.snd F (pairState n) (slot (recWire n))
  have ok := old.comp (DNet.fst F .bit (word (n + 2)))
  have prev := old.comp (DNet.snd F .bit (word (n + 2)))
  have wait := (prev.comp (DNet.fst F .bit (recWire n))).comp
    (DNet.table F .bit .bit (fun b => !b) (by decide))
  have blank := next.comp (DNet.fst F .bit (recWire n))
  have x := prev.comp (DNet.snd F .bit (recWire n))
  have y := next.comp (DNet.snd F .bit (recWire n))
  have both := DNet.table F (.pair .bit .bit) .bit (fun p => p.1 && p.2) (by decide)
  have either := DNet.table F (.pair .bit .bit) .bit (fun p => p.1 || p.2) (by decide)
  have diff := DNet.table F (.pair .bit .bit) .bit (fun p => decide (p.1 ≠ p.2)) (by decide)
  have test := (((diff.par (Lookup.eq_net F n)).pre (.middle .bit (word n) .bit (word n))).comp both)
  have matchRow := (x.pair y).comp test
  have step := ((ok.pair ((wait.pair matchRow).comp either)).comp both).pair (wait.pair y)
  have h := ((old.pair step).pair blank).comp (selectWord F (n + 3))
  exact h.mono (by simp only [wd, wd_word]; omega)

private def checked (n l : ℕ) (x : Val (tree l (slot (recWire n)))) : Bool :=
  finish n ((flatten l x).foldl (slotStep n) (true, false, Lookup.zero _))

private theorem check_net (n l : ℕ) :
    DNet F (tree l (slot (recWire n))) .bit (checked n l) (1000 * 2 ^ l * (n + 1)) := by
  have seed := ((Lookup.const_net F (pairState n) (true, false, Lookup.zero _)).par
    (DNet.id F (tree l (slot (recWire n))))).pre ((Rewire.unit' _).comp (.swap _ _))
  have done := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 && !x.2) (by decide)
  have readout := ((DNet.id F .bit).par (DNet.fst F .bit (recWire n))).comp done
  have net := (seed.comp (Lookup.fold_net F (slot_net F n) l)).comp readout
  apply net.mono
  simp only [wd_tree, wd, wd_word]
  have h : 1 ≤ 2 ^ l := Nat.one_le_pow _ _ (by decide)
  nlinarith [Nat.mul_le_mul_right n h]

private def blanks (n : ℕ) : (l : ℕ) → Val (tree l (slot (recWire n)))
  | 0 => (true, Lookup.zero _)
  | l + 1 => (blanks n l, blanks n l)

private theorem blanks_empty (n l : ℕ) : real (flatten l (blanks n l)) = [] := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [blanks, flatten, real, List.filter_append, List.map_append] at *
    rw [ih, List.nil_append]

private def mark {a : Wire} {n : ℕ} (e : Val a → Val (word n)) (b : Bool) (x : Val a) :
    Val (slot (recWire n)) := (false, b, e x)

private abbrev addr (w : ℕ) := Tagged.row w (word w)

private def prepare (w : ℕ) (e : Val (addr w) → Val (word (2 * w)))
    (x : Val (Tagged.inputs w (word w))) : Val (tree (w + 2) (slot (recWire (2 * w)))) :=
  ((Tagged.mapRows (mark e false) w (Tagged.label w x.1), Tagged.mapRows (mark e true) w x.2),
    blanks _ _)

private theorem prepared {w : ℕ} (e : Val (addr w) → Val (word (2 * w)))
    (x : Val (Tagged.inputs w (word w))) :
    real (flatten (w + 2) (prepare w e x)) =
      (flatten w (Tagged.label w x.1)).map (fun u => (false, e u)) ++
      (flatten w x.2).map (fun u => (true, e u)) := by
  have hm (b : Bool) (xs : List (Val (addr w))) :
      real (xs.map (mark e b)) = xs.map (fun u => (b, e u)) := by
    induction xs with
    | nil => rfl
    | cons y ys ih => simpa [real, mark] using congrArg (List.cons (b, e y)) ih
  have ha (xs ys : List (Val (slot (recWire (2 * w))))) :
      real (xs ++ ys) = real xs ++ real ys := by simp [real]
  simp only [prepare, blanks, flatten, Tagged.flatten_mapRows, ha, hm]
  rw [blanks_empty (2 * w) w, List.nil_append, List.append_nil]

private theorem prepare_net {w : ℕ} {e : Val (addr w) → Val (word (2 * w))}
    (he : Rewire (addr w) (word (2 * w)) e) :
    DNet F (Tagged.inputs w (word w)) (tree (w + 2) (slot (recWire (2 * w))))
      (prepare w e) (100 * 2 ^ w * (w + 1)) := by
  have hm (b : Bool) : DNet F (addr w) (slot (recWire (2 * w))) (mark e b)
      (2 + wd (addr w)) := by
    have flag := Lookup.const_net F (.pair .bit .bit) (false, b)
    exact (((flag.par ((DNet.id F _).post he)).pre
      ((Rewire.unit' _).comp (.swap _ _))).post (.assoc _ _ _))
  have h₁ := (Tagged.label_net F w (word w)).comp (Tagged.mapRows_net (hm false) w)
  have h₂ := Tagged.mapRows_net (hm true) w
  have padding := Lookup.const_net F _ (blanks (2 * w) (w + 1))
  apply (((h₁.par h₂).par padding).pre (.unit' _)).mono
  simp only [wd_tree, wd_word, wd]
  ring_nf
  omega

private theorem check_spec {w : ℕ} {e : Val (addr w) → Val (word (2 * w))}
    (he : Function.Injective e) (x : Val (Tagged.inputs w (word w)))
    (y : Val (tree (w + 2) (slot (recWire (2 * w)))))
    (hp : (real (flatten (w + 2) y)).Perm (real (flatten (w + 2) (prepare w e x))))
    (hs : (real (flatten (w + 2) y)).Pairwise (fun i j => (wordOrder (2 * w)).le i.2 j.2)) :
    checked (2 * w) (w + 2) y = true ↔ (flatten w x.2).Perm (flatten w (Tagged.label w x.1)) := by
  let ys := real (flatten (w + 2) y)
  have hm (b : Bool) : (side b ys).Perm (side b (real (flatten (w + 2) (prepare w e x)))) :=
    (hp.filter _).map _
  rw [prepared e x] at hm
  have hl : (side false ys).Perm ((flatten w (Tagged.label w x.1)).map e) := by
    simpa [side, List.filter_map, Function.comp_def] using hm false
  have hr : (side true ys).Perm ((flatten w x.2).map e) := by
    simpa [side, List.filter_map, Function.comp_def] using hm true
  have hn := hl.symm.nodup ((Tagged.label_nodup w x.1).map he)
  rw [checked, skip_empty, check_pairs, eq_self_iff_true, true_and, paired_iff _ hs hn]
  exact ⟨fun h => (List.map_perm_map_iff he).mp (hr.symm.trans (h.symm.trans hl)),
    fun h => hl.trans ((h.symm.map e).trans hr.symm)⟩

/-- One sort of the marked union suffices. It uses twice the number of
live rows as payloads, leaving half of its slots empty. -/
theorem tag_of_sort {F : Type} [Field F] {w m : ℕ}
    {sort : Val (tree (w + 2) (slot (word (2 * w + 1)))) → Val (tree (w + 2) (slot (word (2 * w + 1))))}
    (h : DNet F (tree (w + 2) (slot (word (2 * w + 1)))) (tree (w + 2) (slot (word (2 * w + 1)))) sort m)
    (hs : ∀ x, (real (flatten (w + 2) x)).length ≤ 2 ^ (w + 1) →
      (real (flatten (w + 2) (sort x))).Perm (real (flatten (w + 2) x)) ∧
      (real (flatten (w + 2) (sort x))).Pairwise (fun i j => (wordOrder (2 * w)).le i.2 j.2)) :
    ∃ v ≤ m + 100000 * 2 ^ w * (w + 1), Net F (Tagged.inputs w (word w)) .unit
      (Tagged.tag F w (word w)) v := by
  obtain ⟨e, he, hinj⟩ := Rewire.exists_of_width (a := addr w) (b := word (2 * w))
    (by simp [wd, two_mul])
  have good (x : Val (Tagged.inputs w (word w))) :
      checked (2 * w) (w + 2) (sort (prepare w e x)) = true ↔
        (flatten w x.2).Perm (flatten w (Tagged.label w x.1)) := by
    obtain ⟨hp, ho⟩ := hs (prepare w e x) (by
      rw [prepared e x]
      rw [List.length_append, List.length_map, List.length_map, Tagged.length_flatten,
        Tagged.length_flatten, pow_succ]
      omega)
    exact check_spec hinj x _ hp ho
  obtain ⟨v, hv, net⟩ := ((prepare_net F he).comp h).comp (check_net F (2 * w) (w + 2))
  have pin := Net.table (F := F) .bit .unit (fun b _ => if b then 1 else 0) (by decide)
  refine ⟨v + 1, ?_, ?_⟩
  · have hpos : 0 < 2 ^ w := by positivity
    rw [pow_add] at hv
    ring_nf at hv ⊢
    omega
  · convert net.comp pin using 1
    funext x _
    simp only [Tagged.tag, Tagged.permuted, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, good]

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section
/-!
# Sorting a long key by stable digit passes

The last digits are sorted first. When an earlier digit is processed, each
sublist with that digit retains its order. A rewiring keeps the unused key
prefix attached to the suffix during the construction of each digit circuit.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Radix

private theorem split_word (n s : ℕ) :
    ∃ f : Val (word (n + s)) → Val (.pair (word s) (word n)),
      Rewire (word (n + s)) (.pair (word s) (word n)) f ∧
      ∀ x y, x ≤ y ↔ (f x).1 < (f y).1 ∨ (f x).1 = (f y).1 ∧ (f x).2 ≤ (f y).2 := by
  induction s with
  | zero =>
    refine ⟨_, (Rewire.unit' _).comp (.swap _ _), ?_⟩
    intro x y
    simp
  | succ s ih =>
    obtain ⟨f, hf, ho⟩ := ih
    refine ⟨_, ((Rewire.id .bit).par hf).comp (.assoc' _ _ _), ?_⟩
    rintro ⟨b, x⟩ ⟨c, y⟩
    change toLex (b, x) ≤ toLex (c, y) ↔
      toLex (b, (f x).1) < toLex (c, (f y).1) ∨
        (b, (f x).1) = (c, (f y).1) ∧ (f x).2 ≤ (f y).2
    rw [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex, Prod.mk.injEq, ho]
    tauto

private theorem combine {α : Type} {s n : ℕ} {d : α → Val (word s)}
    {low : α → Val (word n)} {xs ys : List α} (hs : Stable d xs ys)
    (hl : xs.Pairwise (fun x y => low x ≤ low y)) :
    ys.Pairwise (fun x y => d x < d y ∨ d x = d y ∧ low x ≤ low y) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  rcases (List.pairwise_iff_getElem.mp hs.2.1 i j hi hj hij).lt_or_eq with h | h
  · exact .inl h
  · refine .inr ⟨h, ?_⟩
    have hk := hl.filter (fun x => d x = d ys[j])
    rw [← hs.2.2] at hk
    exact List.pairwise_iff_getElem.mp (List.pairwise_filter.mp hk) i j hi hj hij
      (decide_eq_true h) (decide_eq_true rfl)

variable {F : Type} [Field F] {a : Wire} {n s : ℕ}

private theorem pad_key {p : ℕ} (hp : n ≤ p) (f : Val a → Val (word n))
    (hf : DNet F a (word n) f (wd a)) :
    ∃ g : Val a → Val (word p), DNet F a (word p) g (wd a + p) ∧
      ∀ x y, g x ≤ g y → f x ≤ f y := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨u, hu, ho⟩ := split_word n j
  obtain ⟨v, hv, hi⟩ := hu.inverse
  have hz := Tagged.literal_net F (word j) (Lookup.zero j)
  have net := ((hz.par hf).pre ((Rewire.unit' a).comp (.swap _ _))).post hv
  refine ⟨_, net.mono (by simp only [wd_word]; omega), ?_⟩
  intro x y h
  have huv (z) : u (v z) = z := (hi _ _).mpr rfl
  rw [ho, huv, huv] at h
  exact (h.resolve_left (lt_irrefl _)).2

/-- A pass can rearrange empty slots freely. Only its action on the real
records matters, and the occupancy bound is preserved by permutation. -/
theorem radix (F : Type) [Field F] (a : Wire) (h s M : ℕ) (hs : 0 < s)
    (H : ∀ d : Val a → Val (word s), DNet F a (word s) d (100 * (1 + wd a + s)) →
      ∃ f, DNet F (tree h (slot a)) (tree h (slot a)) f M ∧
        ∀ x, 2 * (real (flatten h x)).length ≤ 2 ^ h →
          Stable d (real (flatten h x)) (real (flatten h (f x))))
    {n : ℕ} (hn : n ≤ wd a) (f : Val a → Val (word n)) (hf : DNet F a (word n) f (wd a)) :
    ∃ g, DNet F (tree h (slot a)) (tree h (slot a)) g ((n / s + 1) * M + 2 ^ h * (1 + wd a)) ∧
      ∀ x, 2 * (real (flatten h x)).length ≤ 2 ^ h →
        (real (flatten h (g x))).Perm (real (flatten h x)) ∧
        (real (flatten h (g x))).Pairwise (fun i j => (wordOrder n).le (f i) (f j)) := by
  let A := tree h (slot a)
  have aux (k : ℕ) (b : Wire) (hw : wd b + s * k ≤ wd a + s)
      (q : Val a → Val (.pair b (word (s * k))))
      (hq : DNet F a (.pair b (word (s * k))) q (2 * wd a + s)) :
      ∃ g, DNet F A A g (k * M + wd A) ∧
        ∀ x, 2 * (real (flatten h x)).length ≤ 2 ^ h →
          (real (flatten h (g x))).Perm (real (flatten h x)) ∧
          (real (flatten h (g x))).Pairwise (fun i j => (q i).2 ≤ (q j).2) := by
    induction k generalizing b with
    | zero =>
      refine ⟨_, (DNet.id F A).mono (by simp), fun x _ => ⟨.refl _, ?_⟩⟩
      exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => (wordOrder 0).le_refl ()
    | succ k ih =>
      obtain ⟨u, hu, ho⟩ := split_word (s * k) s
      have key := hq.post ((Rewire.id b).par hu)
      have low := key.post (.assoc' _ _ _)
      obtain ⟨g, hg, ok⟩ := ih (.pair b (word s))
        (by simp only [wd, wd_word, Nat.mul_succ] at hw ⊢; omega) _ low
      have high := (key.comp (DNet.snd F b _)).comp (DNet.fst F (word s) (word (s * k)))
      obtain ⟨z, hz, ok'⟩ := H (fun x => (u (q x).2).1)
        (high.mono (by simp only [wd, wd_word, Nat.mul_succ] at hw ⊢; omega))
      refine ⟨_, (hg.comp hz).mono (by rw [Nat.succ_mul]; omega), fun x hx => ?_⟩
      obtain ⟨hp, hl⟩ := ok x hx
      have hst := ok' (g x) (by rwa [hp.length_eq])
      refine ⟨hst.1.trans hp, ?_⟩
      exact (combine hst hl).imp fun e => (ho _ _).mpr e
  have hw : s * (n / s + 1) ≤ wd a + s := by
    rw [Nat.mul_succ, Nat.mul_comm s]
    exact Nat.add_le_add_right ((Nat.div_mul_le_self n s).trans hn) s
  obtain ⟨key, hkey, ho⟩ := pad_key (Nat.lt_mul_div_succ n hs).le f hf
  have net := hkey.post ((Rewire.unit' _).comp (.swap _ _))
  obtain ⟨g, hg, ok⟩ := aux (n / s + 1) .unit (by simpa [wd] using hw) _ (net.mono (by omega))
  refine ⟨g, by simpa only [A, wd_tree, wd] using hg, fun x hx => ?_⟩
  obtain ⟨hp, hl⟩ := ok x hx
  exact ⟨hp, hl.imp (fun e => ho _ _ e)⟩

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section
/-!
# Wider payloads at linear cost

Duplicate only the position tags when joining two verifiers. Payloads
go directly to the two networks, so recursive doubling incurs no
logarithmic factor in their total width.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Radix
open Tagged

variable {F : Type} [Field F] {a b c : Wire} {m w : ℕ}

private theorem common_input {k : Val (.pair a b) → Val .unit → F}
    (h : Net F (.pair a b) .unit k m) :
    ∃ v ≤ wd a + 2 * m, Net F (.pair a (.pair b b)) .unit
      (fun x z => k (x.1, x.2.1) z * k (x.1, x.2.2) z) v := by
  obtain ⟨u, hu, dup⟩ := DNet.dup F a
  have both := ((h.par h).pre (.middle a a b b)).post (.unit' _)
  have rin := (Rewire.assoc a (.pair b b) (.pair a a)).comp
    ((Rewire.id a).par (.swap _ _))
  have net := (((dup.par both).pre rin).post (.swap _ _)).trace
  refine ⟨u + (m + m), by omega, ?_⟩
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using net

private theorem map_map (f : Val a → Val b) (g : Val b → Val c) (w : ℕ)
    (x : Val (tree w a)) : mapRows g w (mapRows f w x) = mapRows (fun y => g (f y)) w x := by
  induction w with
  | zero => rfl
  | succ w ih => exact Prod.ext (ih _) (ih _)

private theorem separate (w : ℕ) (a b : Wire) :
    Rewire (tree w (.pair a b)) (.pair (tree w a) (tree w b))
      (fun x => (mapRows (a := .pair a b) Prod.fst w x, mapRows (a := .pair a b) Prod.snd w x)) := by
  induction w with
  | zero => exact .id _
  | succ w ih => exact (ih.par ih).comp (.middle _ _ _ _)

private abbrev data (w : ℕ) (a : Wire) := Wire.pair (tree w a) (tree w a)
private abbrev tags (w : ℕ) := tree w (word w)

private def extract (w : ℕ) (a : Wire) (x : Val (inputs w a)) : Val (.pair (tags w) (data w a)) :=
  (mapRows (a := row w a) Prod.fst w x.2, x.1, mapRows (a := row w a) Prod.snd w x.2)

private theorem extract_wire (w : ℕ) (a : Wire) :
    Rewire (inputs w a) (.pair (tags w) (data w a)) (extract w a) :=
  ((Rewire.id _).par (separate w (word w) a)).comp <|
    (Rewire.assoc' _ _ _).comp <| ((Rewire.swap _ _).par (.id _)).comp (.assoc _ _ _)

private theorem extract_project (f : Val a → Val b) (w : ℕ) (x : Val (inputs w a)) :
    extract w b (project w f x) =
      ((extract w a x).1, mapRows f w (extract w a x).2.1, mapRows f w (extract w a x).2.2) := by
  simp only [extract, project, map_map, Prod.map, id_eq]

private theorem double (h : Net F (inputs w a) .unit (tag F w a) m) :
    ∃ v ≤ 2 ^ w * w + 2 * m, Net F (inputs w (.pair a a)) .unit (tag F w (.pair a a)) v := by
  obtain ⟨join, hj, he⟩ := (extract_wire w a).inverse
  obtain ⟨v, hv, net⟩ := common_input (h.pre hj)
  have sep := separate w a a
  have split := (sep.par sep).comp (.middle _ _ _ _)
  have hn := net.pre ((extract_wire w (.pair a a)).comp ((Rewire.id _).par split))
  refine ⟨v, by simpa [tags, wd_tree] using hv, ?_⟩
  convert hn using 1
  funext x y
  rw [tag_pair]
  congr 2 <;> exact (he _ _).mp (extract_project _ w x)

private theorem double_iter (h : Net F (inputs w a) .unit (tag F w a) m) (k : ℕ) :
    ∃ n, Net F (inputs w (tree k a)) .unit (tag F w (tree k a)) n ∧
      n + 2 ^ w * w ≤ 2 ^ k * (m + 2 ^ w * w) := by
  induction k with
  | zero => exact ⟨m, h, by simp⟩
  | succ k ih =>
    obtain ⟨v, hv, hc⟩ := ih
    obtain ⟨n, hn, g⟩ := double hv
    refine ⟨n, g, ?_⟩
    rw [pow_succ, mul_two, add_mul]
    omega

private theorem dyadic_cover {u v : ℕ} (hu : 1 ≤ u) (hv : u ≤ v) :
    ∃ k : ℕ, v ≤ 2 ^ k * u ∧ 2 ^ k * u ≤ 2 * v := by
  have hex : ∃ k : ℕ, v ≤ 2 ^ k * u :=
    ⟨v, (Nat.lt_two_pow_self.le).trans (by simpa using Nat.mul_le_mul_left (2 ^ v) hu)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases he : Nat.find hex with
  | zero => simpa using (show u ≤ 2 * v by omega)
  | succ k =>
    have h := Nat.find_min hex (show k < Nat.find hex by omega)
    rw [pow_succ, mul_two, add_mul]
    omega

/-- Split the payload into a dyadic number of slices and pad the last
slice. The overhead is uniform in the ratio of the two widths. -/
theorem widen {u v : ℕ} (hw : 1 ≤ w) (hu : w ≤ u) (hv : u ≤ v) (ht : Tag F w u m) :
    ∃ n, Tag F w v n ∧ n * u ≤ 2 * v * m + 100 * 2 ^ w * v * u := by
  obtain ⟨k, h₁, h₂⟩ := dyadic_cover (hw.trans hu) hv
  obtain ⟨l, hl, hc⟩ := double_iter ht k
  obtain ⟨n, hn, net⟩ := tag_shrink (b := word v) (Batch.of_net hl 1)
    (by simpa only [wd_tree, wd_word] using h₁)
  refine ⟨n, ?_, ?_⟩
  · simpa only [power, mul_one, Tag] using (net.pre (.unit' _)).post (.unit' _)
  · simp only [wd_tree, wd_word, one_mul] at hn
    have hb : n ≤ 2 ^ k * m + 3 * 2 ^ w * (2 ^ k * u) := by
      have hw' := Nat.mul_le_mul_left (2 ^ k * 2 ^ w) hu
      ring_nf at hw' hn hc ⊢
      omega
    calc
      n * u ≤ (2 ^ k * m + 3 * 2 ^ w * (2 ^ k * u)) * u := Nat.mul_le_mul_right _ hb
      _ = (2 ^ k * u) * m + 3 * 2 ^ w * (2 ^ k * u) * u := by ring
      _ ≤ (2 * v) * m + 3 * 2 ^ w * (2 * v) * u := by gcongr
      _ ≤ _ := by ring_nf; omega

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section
/-!
# The wide-record recursion

It is enough to install calls at the threshold width. Once the height
ratio `τ` and width ratio `Y` are fixed, take the threshold exponent
`A` large enough that `τ^A ≤ Y`. Every recursive call then still
meets the wide-record threshold. Slicing handles widths above it.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Radix

variable {F : Type} [Field F]

private theorem bounded_heights (A N : ℕ) :
    ∃ B : ℕ, ∀ h < N, ∃ m ≤ B, Tag F h (h ^ A) m := by
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨m, hm, _⟩ := Net.dense _ _ (Tagged.tag F N (word (N ^ A)))
    refine ⟨B + m, fun h hh => ?_⟩
    rcases (Nat.lt_succ_iff.mp hh).eq_or_lt with rfl | hn
    · exact ⟨m, by omega, hm⟩
    · obtain ⟨k, hk, ht⟩ := hB h hn
      exact ⟨k, by omega, ht⟩

private theorem widen_bound {D ζ : ℝ} (hD : 204 ≤ D) (hζ : 0 < ζ)
    {h u v m : ℕ} (hh : 1 ≤ h) (hu : h ≤ u) (hv : u ≤ v) (ht : Tag F h u m)
    (hm : (m : ℝ) ≤ (1 + D / 4) * (2 : ℝ) ^ h * u * (h : ℝ) ^ ζ) :
    ∃ n, Tag F h v n ∧ (n : ℝ) ≤ D * (2 : ℝ) ^ h * v * (h : ℝ) ^ ζ := by
  obtain ⟨n, hn, hc⟩ := widen hh hu hv ht
  refine ⟨n, hn, le_of_mul_le_mul_right (a := (u : ℝ)) ?_ (by exact_mod_cast (show 0 < u by omega))⟩
  have hr := Real.one_le_rpow (by exact_mod_cast hh : 1 ≤ (h : ℝ)) hζ.le
  calc
    (n : ℝ) * u ≤ 2 * v * m + 100 * (2 : ℝ) ^ h * v * u := by exact_mod_cast hc
    _ ≤ 2 * v * ((1 + D / 4) * (2 : ℝ) ^ h * u * (h : ℝ) ^ ζ) + 100 * (2 : ℝ) ^ h * v * u * (h : ℝ) ^ ζ :=
      add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
        (le_mul_of_one_le_right (by positivity) hr)
    _ = (102 + D / 2) * ((2 : ℝ) ^ h * v * (h : ℝ) ^ ζ * u) := by ring
    _ ≤ D * ((2 : ℝ) ^ h * v * (h : ℝ) ^ ζ * u) := by gcongr; linarith
    _ = _ := by ring

theorem wide_of_protocol (prot : Protocol F) : WideTag F := by
  intro ζ hζ
  obtain ⟨C, hC, prop⟩ := prot
  let τ := ((4 * C)⁻¹) ^ ζ⁻¹
  have ht : 0 < τ := by unfold τ; positivity
  have ht' : τ < 1 := Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
    (inv_pos.mpr hζ)
  have hct : C * τ ^ ζ = 1 / 4 := by
    unfold τ
    rw [Real.rpow_inv_rpow (by positivity) hζ.ne']
    field_simp
  obtain ⟨Y, hY, J, rec⟩ := prop τ ht
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one hY ht'
  let A := a + J + 2
  have hA : 2 ≤ A := by omega
  have hratio : τ ^ A ≤ Y := (pow_le_pow_of_le_one ht.le ht'.le (show a ≤ A by omega)).trans ha.le
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (rec A (by omega) ζ hζ)
  obtain ⟨B, hB⟩ := bounded_heights (F := F) A N
  let D : ℝ := 204 + 4 * B
  have hD : 204 ≤ D := by unfold D; linarith
  refine ⟨A, hA, D, ?_⟩
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro v hh hv
    have hh' : 1 ≤ (h : ℝ) := by exact_mod_cast hh
    have base : ∃ m, Tag F h (h ^ A) m ∧ (m : ℝ) ≤ (1 + D / 4) * (2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ ζ := by
      by_cases hsmall : h < N
      · obtain ⟨m, hm, hs⟩ := hB h hsmall
        refine ⟨m, hs, ?_⟩
        calc
          (m : ℝ) ≤ B := by exact_mod_cast hm
          _ ≤ (1 + D / 4) * 1 * 1 * 1 := by unfold D; linarith
          _ ≤ _ := by
            gcongr
            · exact one_le_pow₀ (by norm_num)
            · exact one_le_pow₀ hh'
            · exact Real.one_le_rpow hh' hζ.le
      obtain ⟨l, u, M, L, hl, hlt, hu, hsize, hM, make⟩ := hN h (le_of_not_gt hsmall)
      have hle : l < h := by
        exact_mod_cast hlt.trans_lt (mul_lt_of_lt_one_left (by linarith) ht')
      have hwide : l ^ A ≤ u := by
        have hp := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) l) hlt A
        rw [mul_pow] at hp
        exact_mod_cast hp.trans ((mul_le_mul_of_nonneg_right hratio (by positivity)).trans hu)
      obtain ⟨s, hs, hc⟩ := ih l hle u hl hwide
      obtain ⟨m, hm, htag⟩ := make s hs
      have hr : (l : ℝ) ^ ζ ≤ τ ^ ζ * (h : ℝ) ^ ζ := by
        rw [← Real.mul_rpow ht.le (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hlt hζ.le
      have hcost : (L : ℝ) * s ≤ (D / 4) * (2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ ζ := by
        calc
          (L : ℝ) * s ≤ L * (D * (2 : ℝ) ^ l * u * (l : ℝ) ^ ζ) := mul_le_mul_of_nonneg_left hc (by positivity)
          _ = D * (L * (2 : ℝ) ^ l * u) * (l : ℝ) ^ ζ := by ring
          _ ≤ D * (C * (2 : ℝ) ^ h * (h : ℝ) ^ A) * (τ ^ ζ * (h : ℝ) ^ ζ) := by gcongr
          _ = D * (C * τ ^ ζ) * (2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ ζ := by ring
          _ = _ := by rw [hct]; ring
      refine ⟨m, htag, ?_⟩
      calc
        (m : ℝ) ≤ M + (L : ℝ) * s := by exact_mod_cast hm
        _ ≤ _ := by linarith only [hM, hcost]
    obtain ⟨m, htag, hm⟩ := base
    exact widen_bound hD hζ hh (Nat.le_pow (by omega)) hv htag (by simpa using hm)

end OAI.LinearAlgebra.MatrixExponent.Radix
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Radix.Budget -/
section
/-!
# Packing a stable local sort

The ordered prefix consists, for each digit, of its real rows followed by a
full pack of blanks. Thus even an unaligned pack contains at most one real
digit. At most one live pack extends past this prefix.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Radix

section Grouping
variable {α β : Type} [LinearOrder β] [DecidableEq β]

private theorem split_first (f : α → β) (k : β) (xs : List α)
    (ho : xs.Pairwise (fun x y => f x ≤ f y)) (hle : ∀ x ∈ xs, k ≤ f x) :
    xs = xs.filter (fun x => f x = k) ++ xs.filter (fun x => f x ≠ k) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h, hs⟩ := List.pairwise_cons.mp ho
    by_cases hx : f x = k
    · simpa [hx] using ih hs (fun y hy => hle y (by simp [hy]))
    · have hne : ∀ y ∈ x :: xs, f y ≠ k := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact ((lt_of_le_of_ne (hle x (by simp)) (Ne.symm hx)).trans_le (h y hy)).ne'
      rw [List.filter_eq_nil_iff.mpr (by simpa using hne), List.nil_append,
        List.filter_eq_self.mpr (by simpa using hne)]

/-- Read the least keys one at a time, leaving all larger keys as a tail. -/
private theorem group_prefix (f : α → β) (tail : α → Bool) (ks : List β)
    (hk : ks.Pairwise (· < ·)) (ht : ∀ k ∈ ks, ∀ x, tail x = true → k < f x)
    (xs : List α) (ho : xs.Pairwise (fun x y => f x ≤ f y))
    (hc : ∀ x ∈ xs, f x ∈ ks ∨ tail x = true) :
    xs = ks.flatMap (fun k => xs.filter (fun x => f x = k)) ++ xs.filter tail := by
  induction ks generalizing xs with
  | nil => simpa using (List.filter_eq_self.mpr (by simpa using hc)).symm
  | cons k ks ih =>
    obtain ⟨hmin, hk⟩ := List.pairwise_cons.mp hk
    have hle (x : α) (hx : x ∈ xs) : k ≤ f x := by
      rcases hc x hx with he | h
      · rcases List.mem_cons.mp he with h | h
        · exact h.ge
        · exact (hmin _ h).le
      · exact (ht k (by simp) x h).le
    let zs := xs.filter (fun x => f x ≠ k)
    have hc' : ∀ x ∈ zs, f x ∈ ks ∨ tail x = true := by
      intro x hx
      obtain ⟨hx, hne⟩ := List.mem_filter.mp hx
      simpa [of_decide_eq_true hne] using hc x hx
    have keep (p : α → Bool) (h : ∀ x, p x = true → f x ≠ k) :
        zs.filter p = xs.filter p := by
      unfold zs
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      cases hx : p x
      · simp
      · simp [h x hx]
    have hh := ih hk (fun i hi => ht i (by simp [hi])) zs (ho.filter _) hc'
    rw [keep tail (fun x hx => (ht k (by simp) x hx).ne')] at hh
    have he : ks.flatMap (fun j => zs.filter (fun x => f x = j)) =
        ks.flatMap (fun j => xs.filter (fun x => f x = j)) := by
      apply List.flatMap_congr
      intro j hj
      exact keep _ (fun _ he => (of_decide_eq_true he) ▸ (hmin j hj).ne')
    rw [he] at hh
    rw [List.flatMap_cons, List.append_assoc, ← hh]
    exact split_first f k xs ho hle

end Grouping

private theorem filter_groups {α β : Type} [DecidableEq β] (f : α → β) (g : β → List α)
    (h : ∀ k x, x ∈ g k → f x = k) (ks : List β) (hn : ks.Nodup) (k : β) :
    (ks.flatMap g).filter (fun x => f x = k) = if k ∈ ks then g k else [] := by
  induction ks with
  | nil => simp
  | cons i ks ih =>
    rw [List.flatMap_cons, List.filter_append, ih hn.of_cons]
    by_cases he : i = k
    · subst i
      rw [List.filter_eq_self.mpr (by simpa using h k)]
      simp [(List.nodup_cons.mp hn).1]
    · rw [List.filter_eq_nil_iff.mpr (by
        intro x hx
        simp [h i x hx, he])]
      simp [Ne.symm he]

variable {α : Type} {s : ℕ} (d : α → Val (word s))

private theorem real_subset {xs ys : List (Bool × α)} (h : xs.Sublist ys) :
    (real xs).Sublist (real ys) := (h.filter _).map _

private def Windows (P : ℕ) (xs : List (Bool × α)) : Prop :=
  ∀ i r, r ≤ P → homogeneous d (real ((xs.drop i).take r))

private theorem windows_blank {P : ℕ} {xs : List (Bool × α)} (hx : real xs = []) :
    Windows d P xs := by
  intro i r _
  have h := real_subset ((xs.drop i).take_sublist r |>.trans (xs.drop_sublist i))
  simp only [hx, List.sublist_nil] at h
  simp [h, homogeneous]

private theorem windows_cons {P : ℕ} {xs : List (Bool × α)} (junk : α)
    (h : Windows d P xs) : Windows d P ((true, junk) :: xs) := by
  rintro (_ | i) (_ | r) hr
  · simp [real, homogeneous]
  · simpa [real] using h 0 r (by omega)
  · simp [real, homogeneous]
  · exact h i (r + 1) hr

private theorem windows_group {P : ℕ} {xs : List (Bool × α)} (h : Windows d P xs)
    (junk : α) (ys : List (Bool × α)) (hy : homogeneous d (real ys)) :
    Windows d P (ys ++ List.replicate P (true, junk) ++ xs) := by
  induction ys with
  | nil =>
    have pad (n : ℕ) : Windows d P (List.replicate n (true, junk) ++ xs) := by
      induction n with
      | zero => exact h
      | succ n ih => simpa only [List.replicate_succ, List.cons_append] using windows_cons d junk ih
    exact pad P
  | cons y ys ih =>
    rintro (_ | i) r hr
    · let buf := (y :: ys) ++ List.replicate P (true, junk)
      change homogeneous d (real ((buf ++ xs).take r))
      rw [List.take_append_of_le_length (by simp [buf]; omega)]
      have hs := (real_subset (List.take_sublist r buf)).subset
      have hb : real buf = real (y :: ys) := by unfold buf; rw [real_append]; simp [real]
      rw [hb] at hs
      exact fun _ hu _ hv => hy _ (hs hu) _ (hs hv)
    · have hs := (real_subset (List.sublist_cons_self y ys)).subset
      exact ih (fun _ hu _ hv => hy _ (hs hu) _ (hs hv)) i r hr

private theorem windows_chunk {P : ℕ} {bs : List (List (Bool × α))}
    (h : Windows d P bs.flatten) (b : List (Bool × α)) (hb : b ∈ bs) (hl : b.length = P) :
    homogeneous d (real b) := by
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hb
  simpa only [List.flatten_append, List.flatten_cons, List.drop_left, List.take_left] using
    h l.flatten.length b.length hl.le

private theorem no_live {bs : List (List (Bool × α))} (h : real bs.flatten = []) :
    bs.filter live = [] := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatten_cons, real_append, List.append_eq_nil_iff] at h
    simp [live, h.1, ih h.2]

private theorem live_bound {P : ℕ} (bs : List (List (Bool × α)))
    (hl : ∀ b ∈ bs, b.length = P) (xs zs : List (Bool × α))
    (hz : real zs = []) (he : bs.flatten = xs ++ zs) :
    (bs.filter live).length * P ≤ xs.length + P := by
  induction bs generalizing xs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hb, hl⟩ := List.forall_mem_cons.mp hl
    have hh : bs.flatten = (xs ++ zs).drop P := by
      rw [← he, List.flatten_cons, ← hb, List.drop_left]
    have ht : (bs.filter live).length * P ≤ xs.length := by
      by_cases hp : P ≤ xs.length
      · rw [List.drop_append_of_le_length hp] at hh
        simpa [Nat.sub_add_cancel hp] using ih hl _ hh
      · rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append] at hh
        have hs := real_subset (List.drop_sublist (P - xs.length) zs)
        rw [← hh, hz, List.sublist_nil] at hs
        simp [no_live hs]
    rw [List.filter_cons]
    split
    · rw [List.length_cons, Nat.succ_mul]; omega
    · omega

private def digitBlock (xs : List α) (junk : α) (P : ℕ) (k : Val (word s)) :
    List (Bool × α) :=
  (xs.filter (fun x => d x = k)).map (false, ·) ++ List.replicate P (true, junk)

private theorem real_mark (xs : List α) : real (xs.map (false, ·)) = xs := by
  simp [real, List.filter_map, Function.comp_def]

private theorem real_pad (junk : α) (P : ℕ) :
    real (List.replicate P (true, junk)) = [] := by simp [real]

private theorem block_bounds (xs : List α) (junk : α) (P : ℕ) (ks : List (Val (word s)))
    (tail : List (Bool × α)) (ht : real tail = []) :
    let body := ks.flatMap (digitBlock d xs junk P)
    Windows d P (body ++ tail) ∧ body.length = (real body).length + ks.length * P ∧
      real body = ks.flatMap (fun k => xs.filter (fun x => d x = k)) := by
  induction ks with
  | nil => simpa [real] using windows_blank d ht
  | cons k ks ih =>
    obtain ⟨hh, hl, hr⟩ := ih
    simp only [List.flatMap_cons, List.append_assoc, digitBlock, real_append, real_mark, real_pad,
      List.length_append, List.length_cons, List.length_map, List.length_replicate,
      Nat.succ_mul, List.nil_append]
    refine ⟨?_, by omega, by rw [hr]⟩
    rw [← List.append_assoc]
    apply windows_group d hh junk
    rw [real_mark]
    intro x hx y hy
    exact (of_decide_eq_true (List.mem_filter.mp hx).2).trans
      (of_decide_eq_true (List.mem_filter.mp hy).2).symm

private abbrev Row (s : ℕ) (α : Type) := Val (word (s + 1)) × (Bool × α)

private theorem filter_decorate (xs : List (Bool × α)) (k : Val (word s)) :
    ((xs.map (decorate d)).filter (fun x => x.1 = (false, k))).map Prod.snd =
      ((real xs).filter (fun x => d x = k)).map (false, ·) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨f, x⟩ := x
    cases f <;> by_cases h : d x = k <;> simp_all [decorate, real]

private theorem filter_filler (junk : α) (keys : List (Val (word s))) (hn : keys.Nodup)
    (P e : ℕ) (k : Val (word s)) (hk : k ∈ keys) :
    ((filler junk keys P e).filter (fun x => x.1 = (false, k))).map Prod.snd =
      List.replicate P (true, junk) := by
  let mark (i : Val (word s)) : Val (word (s + 1)) := (false, i)
  have hm : Function.Injective mark := fun _ _ h => congrArg Prod.snd h
  let pads (i : Val (word (s + 1))) := List.replicate P (i, true, junk)
  have hx := filter_groups Prod.fst pads (by simp [pads]) (keys.map mark)
    (hn.map hm) (mark k)
  rw [if_pos (List.mem_map.mpr ⟨k, hk, rfl⟩)] at hx
  simp only [List.flatMap_map, mark, pads] at hx
  simp [filler, hx]

private theorem blank_tail (ys : List (Row s α)) (xs : List (Bool × α)) (junk : α)
    (keys : List (Val (word s))) (P e : ℕ)
    (h : ys.Perm (xs.map (decorate d) ++ filler junk keys P e)) :
    real ((ys.filter (fun y => y.1.1)).map Prod.snd) = [] := by
  unfold real
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hy, ht⟩ := List.mem_filter.mp hy
  rcases List.mem_append.mp (h.mem_iff.mp hy) with hy | hy
  · obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    simpa [decorate] using ht
  · simp [filler] at hy
    grind

private theorem real_perm (ys : List (Row s α)) (xs : List (Bool × α)) (junk : α)
    (keys : List (Val (word s))) (P e : ℕ)
    (h : ys.Perm (xs.map (decorate d) ++ filler junk keys P e)) :
    (real (ys.map Prod.snd)).Perm (real xs) := by
  have he : real ((filler junk keys P e).map Prod.snd) = [] := by
    simp [filler, real, List.filter_flatMap, List.map_flatMap]
  have hp : (real (ys.map Prod.snd)).Perm
      (real ((xs.map (decorate d) ++ filler junk keys P e).map Prod.snd)) :=
    ((h.map _).filter _).map _
  simpa [real_append, he, decorate, Function.comp_def] using hp

private theorem layout (xs : List (Bool × α)) (junk : α)
    (keys ks : List (Val (word s))) (hn : keys.Nodup) (ha : ∀ k, k ∈ keys)
    (hk : ks.Pairwise (· < ·)) (hall : ∀ k, k ∈ ks) (P e : ℕ) (ys : List (Row s α))
    (hs : Stable (s := s + 1) Prod.fst (xs.map (decorate d) ++ filler junk keys P e) ys) :
    ys.map Prod.snd = ks.flatMap (digitBlock d (real xs) junk P) ++
      (ys.filter (fun y => y.1.1)).map Prod.snd := by
  let mark (k : Val (word s)) : Val (word (s + 1)) := (false, k)
  have ho : (ks.map mark).Pairwise (wordOrder (s + 1)).lt := by
    apply List.pairwise_map.mpr
    refine hk.imp fun {a b} h => ?_
    exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, h⟩)
  have ht (k) (hm : k ∈ ks.map mark) (x : Row s α) (hx : x.1.1 = true) :
      (wordOrder (s + 1)).lt k x.1 := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    exact Prod.Lex.toLex_lt_toLex.mpr (.inl (by simp [hx]))
  have hc (x : Row s α) (_ : x ∈ ys) : x.1 ∈ ks.map mark ∨ x.1.1 = true := by
    obtain ⟨⟨_ | _, k⟩, _⟩ := x
    · exact .inl (List.mem_map.mpr ⟨k, hall k, rfl⟩)
    · exact .inr rfl
  have eq := @group_prefix _ _ (wordOrder (s + 1)) (valDecidableEq _) Prod.fst
    (fun y : Row s α => y.1.1) (ks.map mark) ho ht ys hs.2.1 hc
  conv_lhs => rw [eq]
  rw [List.map_append, List.flatMap_map, List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro k _
  rw [hs.2.2 (mark k), List.filter_append, List.map_append]
  exact congrArg₂ (· ++ ·) (filter_decorate d xs k) (filter_filler junk keys hn P e k (ha k))

private theorem ordered_groups (xs : List α) (ks : List (Val (word s)))
    (hk : ks.Pairwise (· < ·)) :
    (ks.flatMap (fun k => xs.filter (fun x => d x = k))).Pairwise (fun x y => d x ≤ d y) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    refine List.pairwise_iff_get.mpr fun x y _ => ?_
    have he (j) : d ((xs.filter (fun x => d x = i)).get j) = i :=
      of_decide_eq_true (List.mem_filter.mp (List.get_mem _ j)).2
    rw [he, he]
  · refine hk.imp fun h x hx y hy => ?_
    rw [of_decide_eq_true (List.mem_filter.mp hx).2, of_decide_eq_true (List.mem_filter.mp hy).2]
    exact h.le

/-- Local stable sorting with P delimiters per digit isolates all digits in
the output packs. Only packs overlapping the real-key prefix can be live. -/
theorem packing (xs : List (Bool × α)) (junk : α) (keys : List (Val (word s)))
    (hn : keys.Nodup) (ha : ∀ k, k ∈ keys) (P e : ℕ) (_hp : 0 < P)
    (ys : List (Val (word (s + 1)) × (Bool × α)))
    (hs : Stable (s := s + 1) Prod.fst (xs.map (decorate d) ++ filler junk keys P e) ys)
    (bs : List (List (Bool × α))) (hl : ∀ b ∈ bs, b.length = P) (hf : bs.flatten = ys.map Prod.snd) :
    (∀ b ∈ bs, homogeneous d (real b)) ∧
      (bs.filter live).length * P ≤ (real xs).length + (keys.length + 1) * P ∧
      Stable d (real xs) (real bs.flatten) := by
  let ks := keys.insertionSort (· ≤ ·)
  have hk : ks.Perm keys := List.perm_insertionSort _ _
  have hall := fun k => hk.mem_iff.mpr (ha k)
  have hnodup := hk.nodup_iff.mpr hn
  have hord : ks.Pairwise (· < ·) :=
    ((List.pairwise_insertionSort (· ≤ ·) keys).and hnodup).imp (fun h => lt_of_le_of_ne h.1 h.2)
  let body := ks.flatMap (digitBlock d (real xs) junk P)
  let tail := (ys.filter (fun y => y.1.1)).map Prod.snd
  have hey : bs.flatten = body ++ tail :=
    hf.trans (layout d xs junk keys ks hn ha hord hall P e ys hs)
  have ht : real tail = [] := blank_tail d ys xs junk keys P e hs.1
  obtain ⟨hw, hm, hg⟩ := block_bounds d (real xs) junk P ks tail ht
  have hp : (real bs.flatten).Perm (real xs) := by
    rw [hf]
    exact real_perm d ys xs junk keys P e hs.1
  have hr : real bs.flatten = real body := by rw [hey, real_append, ht, List.append_nil]
  refine ⟨(fun b hb => windows_chunk d (hey ▸ hw) b hb (hl b hb)), ?_, hp, ?_, ?_⟩
  · calc
      _ ≤ body.length + P := live_bound bs hl body tail ht hey
      _ = _ := by rw [hm, ← hr, hp.length_eq, hk.length_eq, Nat.succ_mul, Nat.add_assoc]
  · rw [hr, hg]
    exact ordered_groups d (real xs) ks hord
  · intro k
    rw [hr, hg, filter_groups d _ (by simp) _ hnodup, if_pos (hall k)]

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section
/-!
# Stable sorting with tagged permutations

Label each record by its input position. Compare by digit, then by
position. A final comparison by record makes the order total even
outside the set of correctly labelled records.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Radix
open Tagged

variable {a : Wire} {s w : ℕ}

theorem indices_sorted (w : ℕ) : (flatten w (indices w)).Pairwise (· < ·) := by
  induction w with
  | zero => simp [flatten]
  | succ w ih =>
    simp only [indices, flatten, flatten_mapRows, List.pairwise_append, List.pairwise_map]
    refine ⟨?_, ?_, ?_⟩
    · refine ih.imp fun h => ?_
      exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, h⟩)
    · refine ih.imp fun h => ?_
      exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, h⟩)
    · intro x hx y hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      exact Prod.Lex.toLex_lt_toLex.mpr (.inl (show false < true by decide))

private theorem label_values (w : ℕ) (x : Val (tree w a)) :
    (flatten w (label w x)).map Prod.snd = flatten w x := by
  have h (n : ℕ) (y : Val (tree n a)) (i : Val (tree n (word w))) :
      (flatten n (zipRows (c := row w a) (fun u v => (v, u)) n y i)).map Prod.snd =
        flatten n y := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [flatten, zipRows, List.map_append, ih]
  exact h w x (indices w)

private abbrev priority [LinearOrder (Val a)] (d : Val a → Val (word s)) (w : ℕ) :
    LinearOrder (Val (row w a)) :=
  LinearOrder.lift' (fun z : Val (row w a) => toLex (d z.2, toLex z))
    (fun _ _ h => congrArg Prod.snd h)

private theorem stable_label [LinearOrder (Val a)] (d : Val a → Val (word s))
    (x : Val (tree w a)) (ys : List (Val (row w a)))
    (hp : ys.Perm (flatten w (label w x))) (hs : ys.Pairwise (priority d w).le) :
    Stable d (flatten w x) (ys.map Prod.snd) := by
  rw [← label_values w x]
  refine ⟨hp.map _, List.pairwise_map.mpr ?_, ?_⟩
  · refine hs.imp fun {i j} h => ?_
    rcases (Prod.Lex.toLex_le_toLex (x := (d i.2, toLex i)) (y := (d j.2, toLex j))).mp h with h | h
    · exact h.le
    · exact h.1.le
  · intro k
    let p : Val (row w a) → Bool := fun i => decide (d i.2 = k)
    have hi : (flatten w (label w x)).Pairwise (fun i j => i.1 < j.1) :=
      List.pairwise_map.mp (by rw [label_tags]; exact indices_sorted w)
    have hx : ((flatten w (label w x)).filter p).Pairwise (priority d w).le := by
      refine List.pairwise_filter.mpr (hi.imp fun {i j} h h₁ h₂ => ?_)
      exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨(of_decide_eq_true h₁).trans (of_decide_eq_true h₂).symm,
        Prod.Lex.toLex_le_toLex.mpr (.inl h)⟩)
    let _ := priority d w
    have he := List.Perm.eq_of_pairwise' (hs.filter p) hx (hp.filter p)
    rw [List.filter_map, List.filter_map]
    exact congrArg (List.map Prod.snd) he

variable {F : Type} [Field F] {W m c : ℕ}

theorem stable_net {digit : Val a → Val (word s)} (hd : DNet F a (word s) digit c)
    (hW : 1 + w + wd a + s ≤ W) (h : Net F (inputs w (word W)) .unit (tag F w (word W)) m) :
    ∃ f : Val (tree w a) → Val (tree w a),
      DNet F (tree w a) (tree w a) f (4 * m + 1000000 * 2 ^ w * (W + c)) ∧
      ∀ x, Stable digit (flatten w x) (flatten w (f x)) := by
  obtain ⟨encode, he, hi⟩ := Rewire.exists_of_width (wd_word (wd a)).symm
  let _ : LinearOrder (Val a) := LinearOrder.lift' encode hi
  have acmp : DNet F (.pair a a) .bit (fun x => decide (x.1 < x.2)) (100 * (wd a + 1)) :=
    (compare_lt F (wd a)).pre (he.par he)
  have cmp : letI := priority digit w
      letI : LT (Val (row w a)) := (priority digit w).toLT
      DNet F (.pair (row w a) (row w a)) .bit (fun x => decide (x.1 < x.2)) (800 * W + 2 * c) := by
    let _ : LinearOrder (Val (row w a)) :=
      @Prod.Lex.instLinearOrder _ _ (wordOrder w) inferInstance
    have key := ((DNet.snd F (word w) a).comp hd).pair (DNet.id F (row w a))
    have pos := lex_compare (compare_lt F w) acmp
    have all := (key.par key).comp (lex_compare (compare_lt F s) pos)
    exact all.mono (n := 800 * W + 2 * c) (by simp only [wd, wd_word]; omega)
  let _ := priority digit w
  have ha := tag_slices (b := row w a) (Batch.of_net h 1) 0
    (by simp only [wd, wd_word]; omega)
  have hs := sort_of_tag ha cmp
  have net := ((label_net F w a).comp ((hs.pre (.unit' _)).post (.unit _))).comp
    (mapRows_net (DNet.snd F (word w) a) w)
  refine ⟨_, net.mono ?_, ?_⟩
  · simp only [wd, wd_word]
    have hm := Nat.mul_le_mul_left (2 ^ w) hW
    ring_nf at hm ⊢
    omega
  · intro x
    rw [flatten_mapRows]
    exact stable_label digit x _ (sortTree_perm ..) (sortTree_sorted ..)

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section
/-!
# Sorting packs and discarding the empty tail

All records in a nonempty pack agree on their digit. Stability on packs
therefore preserves order within each digit at the level of records.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Radix

variable {α β : Type} {s : ℕ} (d : α → Val (word s))
    (key : β → Val (word (s + 1))) (load : β → List α)

def packSpec (b : β) : Prop :=
  ((key b).1 = true ↔ load b = []) ∧ ∀ x ∈ load b, key b = (false, d x)

private theorem filter_load (z : Val (word s)) (bs : List β)
    (hm : ∀ b ∈ bs, packSpec d key load b) :
    (bs.flatMap load).filter (fun x => d x = z) =
      (bs.filter (fun b => key b = (false, z))).flatMap load := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := (hm b (by simp)).2
    have he := ih (fun i hi => hm i (by simp [hi]))
    by_cases h : key b = (false, z)
    · have hs : (load b).filter (fun x => d x = z) = load b :=
        List.filter_eq_self.mpr fun x hx => by
          simp only [decide_eq_true_eq]
          exact congrArg Prod.snd ((hb x hx).symm.trans h)
      simp [h, he, hs]
    · have hs : (load b).filter (fun x => d x = z) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by
          simp only [decide_eq_true_eq]
          exact fun e => h (by rw [hb x hx, e])
      simp [h, he, hs]

private theorem unpack_order (xs : List β) (hm : ∀ b ∈ xs, packSpec d key load b)
    (hs : xs.Pairwise (fun b c => (wordOrder (s + 1)).le (key b) (key c))) :
    (xs.flatMap load).Pairwise (fun x y => d x ≤ d y) := by
  have transfer (b c : β) (hb : b ∈ xs) (hc : c ∈ xs)
      (he : (wordOrder (s + 1)).le (key b) (key c)) (x : α) (hx : x ∈ load b)
      (y : α) (hy : y ∈ load c) : d x ≤ d y := by
    rw [(hm b hb).2 x hx, (hm c hc).2 y hy] at he
    exact ((Prod.Lex.toLex_le_toLex.mp he).resolve_left (lt_irrefl false)).2
  apply List.pairwise_flatMap.mpr
  refine ⟨?_, hs.imp_of_mem (fun hb hc he => transfer _ _ hb hc he)⟩
  intro b hb
  exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ =>
    transfer _ _ hb hb ((wordOrder (s + 1)).le_refl _) _ (List.getElem_mem _) _ (List.getElem_mem _)

theorem sort_packs (xs ys zs : List β) (hm : ∀ b ∈ xs, packSpec d key load b)
    (hs : Stable (s := s + 1) key xs (ys ++ zs))
    (hcap : (xs.filter (fun b => !(load b).isEmpty)).length ≤ ys.length) :
    Stable d (xs.flatMap load) (ys.flatMap load) := by
  obtain ⟨hp, ho, hf⟩ := hs
  have ht : ∀ b ∈ ys ++ zs, packSpec d key load b := fun b hb => hm b (hp.subset hb)
  have hz : zs.flatMap load = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro z hz
    by_contra hload
    have hkey := (ht z (List.mem_append_right _ hz)).1
    have hz' : (key z).1 = false := Bool.eq_false_iff.mpr (mt hkey.mp hload)
    have hy : ys.filter (fun b => !(load b).isEmpty) = ys := by
      apply List.filter_eq_self.mpr
      intro y hy
      have hc := (List.pairwise_append.mp ho).2.2 y hy z hz
      have hx := (ht y (List.mem_append_left _ hy)).1
      have hl : load y ≠ [] := by
        intro e
        have := Prod.Lex.toLex_le_toLex.mp hc
        simp [hx.mpr e, hz'] at this
        exact (by decide : ¬ (true < false)) this
      simp [hl]
    have hp' := (hp.filter (fun b => !(load b).isEmpty)).length_eq
    rw [List.filter_append, hy, List.length_append] at hp'
    have hv : z ∈ zs.filter (fun b => !(load b).isEmpty) := by simp [hz, hload]
    have := List.length_pos_of_mem hv
    omega
  have he : (ys ++ zs).flatMap load = ys.flatMap load := by simp [hz]
  rw [← he]
  refine ⟨hp.flatMap (fun _ _ => .refl _), unpack_order d key load _ ht ho, fun z => ?_⟩
  rw [filter_load d key load z _ ht, filter_load d key load z _ hm, hf]

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section
/-! # Reading the digit of a pack in linear time -/

namespace OAI.LinearAlgebra.MatrixExponent.Radix

variable {a : Wire} {s : ℕ} (d : Val a → Val (word s))

abbrev pack (q : ℕ) (a : Wire) := tree q (slot a)

def content (q : ℕ) (x : Val (pack q a)) : List (Val a) :=
  real (flatten q x)

private def readDigit (k : Val (word (s + 1))) (x : Val (slot a)) : Val (word (s + 1)) :=
  if x.1 then k else (false, d x.2)

def packKey (q : ℕ) (x : Val (pack q a)) : Val (word (s + 1)) :=
  (flatten q x).foldl (readDigit d) (true, Lookup.zero s)

private theorem scan_key (xs : List (Val (slot a))) (k : Val (word (s + 1))) :
    (real xs = [] ∧ xs.foldl (readDigit d) k = k) ∨
      ∃ x ∈ real xs, xs.foldl (readDigit d) k = (false, d x) := by
  induction xs generalizing k with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons x xs ih =>
    rcases x with ⟨_ | _, x⟩
    · right
      change ∃ y ∈ x :: real xs, xs.foldl (readDigit d) (false, d x) = (false, d y)
      rcases ih (false, d x) with ⟨_, he⟩ | ⟨y, hy, he⟩
      · exact ⟨x, .head _, he⟩
      · exact ⟨y, .tail _ hy, he⟩
    · exact ih k

theorem packKey_spec (q : ℕ) (x : Val (pack q a)) (h : homogeneous d (content q x)) :
    packSpec d (packKey d q) (content q) x := by
  rcases scan_key d (flatten q x) (true, Lookup.zero s) with ⟨hx, he⟩ | ⟨y, hy, he⟩
  · simp [packSpec, packKey, he, content, hx]
  · have hk : packKey d q x = (false, d y) := he
    have hl : content q x ≠ [] := List.ne_nil_of_mem hy
    refine ⟨by simp [hk, hl], fun z hz => ?_⟩
    rw [hk, h _ hy _ hz]

variable {F : Type} [Field F] {d}

theorem packKey_net (hd : DNet F a (word s) d (100 * (1 + wd a + s))) (q : ℕ) :
    DNet F (pack q a) (word (s + 1)) (packKey d q) (1000 * 2 ^ q * (1 + wd a + s)) := by
  let k := word (s + 1)
  have old := DNet.fst F k (slot a)
  have slotNet := DNet.snd F k (slot a)
  have flag := slotNet.comp (DNet.fst F .bit a)
  have get := (slotNet.comp (DNet.snd F .bit a)).comp hd
  have key := ((Lookup.const_net F .bit false).par get).pre ((Rewire.unit' _).comp (.swap _ _))
  have step : DNet F (.pair k (slot a)) k (fun x => readDigit d x.1 x.2)
      (500 * (1 + wd a + s)) :=
    (((old.pair key).pair flag).comp (selectWord F (s + 1))).mono
      (by simp only [wd, k, wd_word]; omega)
  have start := Lookup.const_net F k (true, Lookup.zero s)
  have seed := (start.par (DNet.id F (pack q a))).pre ((Rewire.unit' _).comp (.swap _ _))
  apply (seed.comp (Lookup.fold_net F step q)).mono
  simp only [k, wd, wd_tree, wd_word]
  have h := Nat.one_le_pow q 2 (by decide)
  nlinarith [Nat.mul_le_mul_right s h]

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section
/-! # Crossing a block boundary without permuting the records -/

namespace OAI.LinearAlgebra.MatrixExponent.Radix

variable {a : Wire} {s : ℕ}

def gather (q : ℕ) : (b : ℕ) → Val (tree (q + b) a) → Val (tree b (tree q a))
  | 0, x => x
  | b + 1, x => (gather q b x.1, gather q b x.2)

def scatter (q : ℕ) : (b : ℕ) → Val (tree b (tree q a)) → Val (tree (q + b) a)
  | 0, x => x
  | b + 1, x => (scatter q b x.1, scatter q b x.2)

theorem gather_wire (q b : ℕ) : Rewire (tree (q + b) a) (tree b (tree q a)) (gather q b) := by
  induction b with
  | zero => exact .id _
  | succ b ih => exact ih.par ih

theorem scatter_wire (q b : ℕ) : Rewire (tree b (tree q a)) (tree (q + b) a) (scatter q b) := by
  induction b with
  | zero => exact .id _
  | succ b ih => exact ih.par ih

theorem flatten_gather (q b : ℕ) (x : Val (tree (q + b) a)) :
    (flatten b (gather q b x)).flatMap (flatten q) = flatten (q + b) x := by
  induction b with
  | zero => simp [gather, flatten]
  | succ b ih =>
    change (flatten b (gather q b x.1) ++ flatten b (gather q b x.2)).flatMap (flatten q) = flatten (q + b) x.1 ++ flatten (q + b) x.2
    exact List.flatMap_append.trans (congrArg₂ (· ++ ·) (ih x.1) (ih x.2))

theorem scatter_content (q b : ℕ) (x : Val (tree b (pack q a))) :
    real (flatten (q + b) (scatter q b x)) = (flatten b x).flatMap (content q) := by
  induction b with
  | zero => simp [scatter, flatten, content]
  | succ b ih =>
    change real (flatten (q + b) (scatter q b x.1) ++ flatten (q + b) (scatter q b x.2)) =
      (flatten b x.1 ++ flatten b x.2).flatMap (content q)
    rw [real_append, List.flatMap_append, ih, ih]

/-- A partial pass before sorting the packs. The additional space for
separators is charged once per input block. -/
structure Blocked (d : Val a → Val (word s)) (q k : ℕ)
    (xs : List (Val a)) (bs : List (Val (pack q a))) : Prop where
  homo : ∀ b ∈ bs, homogeneous d (content q b)
  bound : (bs.filter (fun b => !(content q b).isEmpty)).length * 2 ^ q ≤
    xs.length + 2 ^ k * ((2 ^ s + 1) * 2 ^ q)
  perm : (bs.flatMap (content q)).Perm xs
  keep : ∀ z, (bs.flatMap (content q)).filter (fun x => d x = z) = xs.filter (fun x => d x = z)

variable {q k : ℕ} {d : Val a → Val (word s)}

theorem Blocked.append {xs ys : List (Val a)} {bs cs : List (Val (pack q a))}
    (h : Blocked d q k xs bs) (g : Blocked d q k ys cs) :
    Blocked d q (k + 1) (xs ++ ys) (bs ++ cs) where
  homo b hb := (List.mem_append.mp hb).elim (h.homo b) (g.homo b)
  bound := by
    rw [List.filter_append, List.length_append, List.length_append, add_mul, pow_succ, mul_two,
      add_mul]
    exact (Nat.add_le_add h.bound g.bound).trans_eq (by omega)
  perm := by rw [List.flatMap_append]; exact h.perm.append g.perm
  keep z := by rw [List.flatMap_append, List.filter_append, List.filter_append, h.keep, g.keep]

theorem Blocked.finish {xs : List (Val a)} {bs cs es : List (Val (pack q a))}
    (h : Blocked d q k xs bs)
    (hg : Stable (packKey d q) bs (cs ++ es))
    (hc : xs.length + 2 ^ k * ((2 ^ s + 1) * 2 ^ q) ≤ cs.length * 2 ^ q) :
    Stable d xs (cs.flatMap (content q)) := by
  have hm := fun i hi => packKey_spec d q i (h.homo i hi)
  have hb := Nat.le_of_mul_le_mul_right (h.bound.trans hc) (pow_pos (by decide) q)
  obtain ⟨hp, ho, he⟩ := sort_packs d (packKey d q) (content q) bs cs es hm hg hb
  exact ⟨hp.trans h.perm, ho, fun z => (he z).trans (h.keep z)⟩

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section
/-!
# A local radix pass

Double the number of slots and fill the new half with separators.
Stable sorting by the augmented key leaves enough empty slots between
digits to make each pack homogeneous.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Radix

variable {F : Type} [Field F] {a : Wire} {s q b U x : ℕ} {d : Val a → Val (word s)}

private theorem filler_length (junk : Val a) (keys : List (Val (word s))) (P e : ℕ) :
    (filler junk keys P e).length = keys.length * P + e := by
  simp [filler, List.length_flatMap]

private theorem packs_content (bs : List (Val (pack q a))) :
    real (bs.map (flatten q)).flatten = bs.flatMap (content q) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, List.flatten_cons, real_append, ih, List.flatMap_cons, content]

private theorem blocked_of_packing (xs : List (Val (slot a))) (junk : Val a)
    (keys : List (Val (word s))) (hn : keys.Nodup) (ha : ∀ k, k ∈ keys) (hk : keys.length = 2 ^ s)
    (e : ℕ) (ys : List (Val (aug s a)))
    (hs : Stable (s := s + 1) Prod.fst (xs.map (decorate d) ++ filler junk keys (2 ^ q) e) ys)
    (bs : List (Val (pack q a))) (hf : bs.flatMap (flatten q) = ys.map Prod.snd) :
    Blocked d q 0 (real xs) bs := by
  have hl : ∀ b ∈ bs.map (flatten q), b.length = 2 ^ q := by
    intro b hb
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hb
    exact Tagged.length_flatten q z
  obtain ⟨hh, hb, ho⟩ := packing d xs junk keys hn ha (2 ^ q) e (by positivity) ys hs
    (bs.map (flatten (a := slot a) q)) hl hf
  rw [packs_content] at ho
  refine ⟨fun z hz => hh _ (List.mem_map.mpr ⟨z, hz, rfl⟩), ?_, ho.1, ho.2.2⟩
  simpa only [List.filter_map, List.length_map, Function.comp_def, live, content, hk, pow_zero,
    one_mul] using hb

theorem local_net (hd : DNet F a (word s) d (100 * (1 + wd a + s)))
    (hb : s + 2 ≤ b) (hU : 6 + q + b + wd a + 2 * s ≤ U) (hT : Tag F (q + b + 1) U x) :
    ∃ f, DNet F (tree (q + b) (slot a)) (tree (b + 1) (pack q a)) f
      (4 * x + 10000000 * 2 ^ (q + b + 1) * U) ∧
      ∀ y, Blocked d q 0 (real (flatten (q + b) y)) (flatten (b + 1) (f y)) := by
  obtain ⟨z, hn, ha, _⟩ := Lookup.ordered_keys (word s)
  let keys := flatten (wd (word s)) z
  have hk : keys.length = 2 ^ s := by simp [keys, Tagged.length_flatten]
  let junk := (bits a).symm (fun _ => false)
  let e := 2 ^ (q + b) - 2 ^ s * 2 ^ q
  have hlen : (filler junk keys (2 ^ q) e).length = 2 ^ (q + b) := by
    rw [filler_length, hk, Nat.add_sub_of_le]
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨pad, hp⟩ := Lookup.as_tree (a := aug s a) (q + b) _ hlen
  have hx : DNet F (slot a) (aug s a) (decorate d) (200 * U) :=
    (((DNet.id F .bit).par hd).pair (DNet.id F (slot a))).mono (by simp only [wd]; omega)
  have prepared := ((Tagged.mapRows_net hx (q + b)).par (Tagged.literal_net F _ pad)).pre (.unit' _)
  obtain ⟨sort, hsort, ok⟩ := stable_net (s := s + 1) (DNet.fst F (word (s + 1)) (slot a))
    (by simp only [wd, wd_word]; omega) hT
  have proj := Tagged.mapRows_net (DNet.snd F (word (s + 1)) (slot a)) (q + b + 1)
  have net := ((prepared.comp hsort).comp proj).post (gather_wire q (b + 1))
  refine ⟨_, net.mono ?_, fun y => ?_⟩
  · simp only [wd_tree, wd, wd_word, pow_succ]
    have he := Nat.mul_le_mul_left (2 ^ (q + b)) hU
    ring_nf at he ⊢
    omega
  · have hs := ok (Tagged.mapRows (a := slot a) (b := aug s a) (decorate d) (q + b) y, pad)
    change Stable (s := s + 1) Prod.fst
      (flatten (q + b) (Tagged.mapRows (a := slot a) (b := aug s a) (decorate d) (q + b) y) ++
        flatten (q + b) pad) _ at hs
    rw [Tagged.flatten_mapRows, hp] at hs
    apply blocked_of_packing _ junk keys hn ha hk e _ hs
    rw [flatten_gather]
    exact Tagged.flatten_mapRows (a := aug s a) (b := slot a) Prod.snd (q + b + 1) _

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section
/-! # Cost allowances for a radix pass and all passes combined -/

namespace OAI.LinearAlgebra.MatrixExponent.Radix

def passCost (q b k U V x y : ℕ) : ℕ :=
  2 ^ k * (4 * x + 10000000 * 2 ^ (q + b + 1) * U) + (4 * y + 2000000000 * 2 ^ (b + k + 1) * V)

def budget (w s q b k U V x y : ℕ) : ℕ :=
  (2 * w / s + 1) * passCost q b k U V x y + 200000 * 2 ^ w * (w + 1)

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section
/-!
# A radix pass at fixed capacity

Half the slots are reserved for padding. All blocks are processed
independently, then a single stable sort reorders their packs. If the
number of packs per block is at least four times the digit alphabet
size, the trailing half is entirely empty and can be discarded.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Radix

private theorem blocks_net {F : Type} [Field F] {a : Wire} {q b s m : ℕ}
    {d : Val a → Val (word s)} (k : ℕ)
    (h : ∃ f, DNet F (tree (q + b) (slot a)) (tree (b + 1) (pack q a)) f m ∧
      ∀ y, Blocked d q 0 (real (flatten (q + b) y)) (flatten (b + 1) (f y))) :
    ∃ f, DNet F (tree (q + (b + k)) (slot a)) (tree (b + k + 1) (pack q a)) f (2 ^ k * m) ∧
      ∀ y, Blocked d q k (real (flatten (q + (b + k)) y)) (flatten (b + k + 1) (f y)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    obtain ⟨f, hf, he⟩ := ih
    rw [pow_succ, mul_two, add_mul]
    refine ⟨fun y => (f y.1, f y.2), hf.par hf, fun y => ?_⟩
    change Blocked _ _ _ (real (flatten (q + (b + k)) y.1 ++ flatten (q + (b + k)) y.2))
      (flatten (b + k + 1) (f y.1) ++ flatten (b + k + 1) (f y.2))
    rw [real_append]
    exact (he y.1).append (he y.2)

private theorem capacity {s q b k n : ℕ} (hb : s + 2 ≤ b) (hn : 2 * n ≤ 2 ^ (q + (b + k))) :
    n + 2 ^ k * ((2 ^ s + 1) * 2 ^ q) ≤ 2 ^ (b + k) * 2 ^ q := by
  have h : 2 * (2 ^ s + 1) ≤ 2 ^ b := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hb
    have := (pow_pos (by decide : 0 < 2) s)
    rw [pow_add] at *
    omega
  have h' := Nat.mul_le_mul_right (2 ^ k * 2 ^ q) h
  simp only [pow_add] at hn ⊢
  ring_nf at hn h' ⊢
  omega

private theorem finish_net {F : Type} [Field F] {a : Wire} {q b k s V y : ℕ}
    {d : Val a → Val (word s)} (hd : DNet F a (word s) d (100 * (1 + wd a + s)))
    (hV : (4 + b + k + s + wd a) * 2 ^ q ≤ V) (hT : Tag F (b + k + 1) V y) (hb : s + 2 ≤ b) :
    ∃ f, DNet F (tree (b + k + 1) (pack q a)) (tree (q + (b + k)) (slot a)) f
        (4 * y + 2000000000 * 2 ^ (b + k + 1) * V) ∧
      ∀ z xs, 2 * xs.length ≤ 2 ^ (q + (b + k)) → Blocked d q k xs (flatten (b + k + 1) z) →
        Stable d xs (real (flatten (q + (b + k)) (f z))) := by
  have hw : 1 + (b + k + 1) + wd (pack q a) + (s + 1) ≤ V := by
    have h := Nat.mul_le_mul_left (3 + b + k + s) (Nat.one_le_pow q 2 (by decide))
    simp only [wd_tree, wd]
    nlinarith only [hV, h]
  obtain ⟨f, hf, he⟩ := stable_net (packKey_net hd q) hw hT
  let half := tree (b + k) (pack q a)
  have net := ((hf.comp (DNet.fst F half half)).post (scatter_wire q (b + k)))
  refine ⟨_, net.mono ?_, fun z xs hn hz => ?_⟩
  · have h := Nat.mul_le_mul_left (2 ^ (b + k + 1)) hV
    simp only [wd, wd_tree, half, pow_succ] at h ⊢
    ring_nf at h ⊢
    omega
  · rw [scatter_content]
    exact hz.finish (es := flatten (b + k) (f z).2) (he z)
      (by rw [Tagged.length_flatten]; exact capacity hb hn)

theorem one_pass (F : Type) [Field F] (w s q b k U V x y : ℕ)
    (_hs : 1 ≤ s) (hb : s + 2 ≤ b) (he : q + (b + k) = w + 2)
    (hU : 10 * (w + 2) ≤ U) (hV : 10 * (w + 2) * 2 ^ q ≤ V)
    (h1 : Tag F (q + b + 1) U x) (h2 : Tag F (b + k + 1) V y)
    (a : Wire) (ha : wd a ≤ 2 * w + 1) (d : Val a → Val (word s))
    (hd : DNet F a (word s) d (100 * (1 + wd a + s))) :
    ∃ f, DNet F (tree (w + 2) (slot a)) (tree (w + 2) (slot a)) f (passCost q b k U V x y) ∧
      ∀ z, 2 * (real (flatten (w + 2) z)).length ≤ 2 ^ (w + 2) →
        Stable d (real (flatten (w + 2) z)) (real (flatten (w + 2) (f z))) := by
  rw [← he]
  have hu : 6 + q + b + wd a + 2 * s ≤ U := by omega
  have hv : (4 + b + k + s + wd a) * 2 ^ q ≤ V :=
    (Nat.mul_le_mul_right _ (by omega)).trans hV
  obtain ⟨f, hf, ef⟩ := blocks_net k (local_net hd hb hu h1)
  obtain ⟨g, hg, eg⟩ := finish_net hd hv h2 hb
  exact ⟨_, hf.comp hg, fun z hz => eg (f z) _ hz (ef z)⟩

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section
/-! # Cost of verifying an ordinary tagged permutation by radix sorting -/

namespace OAI.LinearAlgebra.MatrixExponent.Radix

theorem tag_exists (F : Type) [Field F] (w : ℕ) : ∃ v, Tag F w w v := by
  obtain ⟨v, hv, _⟩ := Net.dense _ _ (Tagged.tag F w (word w))
  exact ⟨v, hv⟩

theorem budget_net (F : Type) [Field F] (w s q b k U V x y : ℕ)
    (hs : 1 ≤ s) (hb : s + 2 ≤ b) (he : q + (b + k) = w + 2)
    (hU : 10 * (w + 2) ≤ U) (hV : 10 * (w + 2) * 2 ^ q ≤ V)
    (h1 : Tag F (q + b + 1) U x) (h2 : Tag F (b + k + 1) V y) :
    ∃ v ≤ budget w s q b k U V x y, Tag F w w v := by
  have one := one_pass F w s q b k U V x y hs hb he hU hV h1 h2
  let a := word (2 * w + 1)
  have ha : wd a = 2 * w + 1 := wd_word _
  obtain ⟨f, hf, hsort⟩ := radix F a (w + 2) s _ hs (one a ha.le)
    (show 2 * w ≤ wd a by omega) Prod.snd (DNet.snd F .bit (word (2 * w)))
  obtain ⟨v, hv, net⟩ := tag_of_sort hf (fun z hz =>
    hsort z (show 2 * (real (flatten (w + 2) z)).length ≤ 2 ^ (w + 2) by rw [pow_succ]; omega))
  refine ⟨v, hv.trans ?_, net⟩
  rw [ha, budget, pow_add]
  ring_nf
  omega

end OAI.LinearAlgebra.MatrixExponent.Radix
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Radix.Estimate -/
/-!
# From wide records to logarithmic-width tagged permutations

If the wide-record threshold at overhead exponent 1/2 is w^A, set
t = 1/A. Use s = floor(w^t) bits per digit and 2^s records per pack.
Each local call has height 2s+3 and each global call has width at
least 2^s. Both calls cost at most O(w^(t/2)) per payload bit. There
are O(w^(1-t)) passes, yielding the exponent 2-t/2.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Radix
open Filter

private theorem scales {t : ℝ} (ht : 0 < t) (ht' : t < 1) (B : ℕ) :
    ∀ᶠ w : ℕ in atTop, ∃ s : ℕ, 3 ≤ s ∧ 2 * s ≤ w ∧
      (s : ℝ) ≤ (w : ℝ) ^ t ∧ (w : ℝ) ^ t ≤ 2 * s ∧ w ^ B ≤ 2 ^ s := by
  have hn : Tendsto (fun w : ℕ => (w : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr := (tendsto_rpow_atTop ht).comp hn
  have he := isLittleO_rpow_exp_pos_mul_atTop ((B : ℝ) / t)
    (by positivity : 0 < Real.log 2 / 2)
  filter_upwards [eventually_ge_atTop 1, hr.eventually_ge_atTop 4,
    ((tendsto_rpow_atTop (sub_pos.mpr ht')).comp hn).eventually_ge_atTop 2,
    hr.eventually he.eventuallyLE] with w hw hl hu hx
  change 4 ≤ (w : ℝ) ^ t at hl
  change 2 ≤ (w : ℝ) ^ (1 - t) at hu
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
  let s := ⌊(w : ℝ) ^ t⌋₊
  have hs : (s : ℝ) ≤ (w : ℝ) ^ t := Nat.floor_le (by positivity)
  have hh : (w : ℝ) ^ t < (s : ℝ) + 1 := Nat.lt_floor_add_one _
  have htwo : (w : ℝ) ^ t ≤ 2 * s := by linarith
  refine ⟨s, by exact_mod_cast (show 3 ≤ (s : ℝ) by linarith), ?_, hs, htwo, ?_⟩
  · have h : 2 * (s : ℝ) ≤ w := calc
      _ ≤ (w : ℝ) ^ (1 - t) * (w : ℝ) ^ t := mul_le_mul hu hs (by positivity) (by positivity)
      _ = w := by rw [← Real.rpow_add hw', sub_add_cancel, Real.rpow_one]
    exact_mod_cast h
  · have h : (w : ℝ) ^ B ≤ (2 : ℝ) ^ s := calc
      _ = ((w : ℝ) ^ t) ^ ((B : ℝ) / t) := by
        rw [← Real.rpow_mul hw'.le, mul_div_cancel₀ _ ht.ne', Real.rpow_natCast]
      _ ≤ Real.exp (Real.log 2 / 2 * (w : ℝ) ^ t) := by
        simpa only [Function.comp_apply, Real.norm_of_nonneg
          (by positivity : 0 ≤ ((w : ℝ) ^ t) ^ ((B : ℝ) / t)),
          Real.norm_of_nonneg (Real.exp_nonneg _)] using hx
      _ ≤ Real.exp (s * Real.log 2) := Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_left htwo (by positivity : 0 ≤ Real.log 2)])
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    exact_mod_cast h

private theorem local_width {s w A : ℕ} {t : ℝ}
    (ht : t * (A : ℝ) = 1) (hs : 3 ≤ s) (hu : (s : ℝ) ≤ (w : ℝ) ^ t) :
    (s + (s + 2) + 1) ^ A ≤ 3 ^ A * w ∧
      ((s + (s + 2) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ 3 * (w : ℝ) ^ (t / 2) := by
  have hl : ((s + (s + 2) + 1 : ℕ) : ℝ) ≤ 3 * (w : ℝ) ^ t := by
    have : (3 : ℝ) ≤ s := by exact_mod_cast hs
    push_cast
    linarith
  constructor
  · have hh := pow_le_pow_left₀ (by positivity) hl A
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), ht, Real.rpow_one] at hh
    exact_mod_cast hh
  · calc
      _ ≤ (3 * (w : ℝ) ^ t) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hl (by norm_num)
      _ = (3 : ℝ) ^ (1 / 2 : ℝ) * (w : ℝ) ^ (t / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), mul_one_div]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)

private theorem pass_bound {q b k w U x y : ℕ} {L : ℝ} (he : q + (b + k) = w + 2)
    (hL : 1 ≤ L) (hx : (x : ℝ) ≤ L * (2 : ℝ) ^ (q + b + 1) * U)
    (hy : (y : ℝ) ≤ L * (2 : ℝ) ^ (b + k + 1) * ((U : ℝ) * 2 ^ q)) :
    (passCost q b k U (U * 2 ^ q) x y : ℝ) ≤ 20000000000 * L * (2 : ℝ) ^ w * U := by
  have h₁ : (2 : ℝ) ^ k * 2 ^ (q + b + 1) = 8 * 2 ^ w := by
    rw [← pow_add, show k + (q + b + 1) = 3 + w by omega, pow_add]; norm_num
  have h₂ : (2 : ℝ) ^ (b + k + 1) * 2 ^ q = 8 * 2 ^ w := by
    rw [← pow_add, show b + k + 1 + q = 3 + w by omega, pow_add]; norm_num
  unfold passCost
  push_cast
  calc
    _ ≤ (2 : ℝ) ^ k * (4 * (L * 2 ^ (q + b + 1) * U) + 10000000 * 2 ^ (q + b + 1) * U) +
        (4 * (L * 2 ^ (b + k + 1) * (U * 2 ^ q)) + 2000000000 * 2 ^ (b + k + 1) * (U * 2 ^ q)) := by gcongr
    _ = (2 ^ k * 2 ^ (q + b + 1)) * (4 * L + 10000000) * U +
        (2 ^ (b + k + 1) * 2 ^ q) * (4 * L + 2000000000) * U := by ring
    _ = 8 * (8 * L + 2010000000) * (2 : ℝ) ^ w * U := by rw [h₁, h₂]; ring
    _ ≤ _ := by
      have : 8 * (8 * L + 2010000000) ≤ 20000000000 * L := by linarith
      gcongr

private theorem budget_bound {w s q b k U V x y : ℕ} {D t : ℝ}
    (hw : 1 ≤ w) (ht : t < 1) (hs : (w : ℝ) ^ t ≤ 2 * s)
    (hp : (passCost q b k U V x y : ℝ) ≤ D * (2 : ℝ) ^ w * w * (w : ℝ) ^ (t / 2)) :
    (budget w s q b k U V x y : ℝ) ≤ (5 * D + 400000) * (2 : ℝ) ^ w * (w : ℝ) ^ (2 - t / 2) := by
  have hw' : 1 ≤ (w : ℝ) := by exact_mod_cast hw
  have hw0 : 0 < (w : ℝ) := zero_lt_one.trans_le hw'
  have hdiv : ((2 * w / s : ℕ) : ℝ) * s ≤ 2 * w := by exact_mod_cast Nat.div_mul_le_self (2 * w) s
  have hcnt : ((2 * w / s + 1 : ℕ) : ℝ) ≤ 5 * (w : ℝ) ^ (1 - t) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hw0 t)
    rw [mul_assoc, ← Real.rpow_add hw0, sub_add_cancel, Real.rpow_one, Nat.cast_add, Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (2 * w / s)),
      Real.rpow_le_self_of_one_le hw' ht.le]
  have hsum : (w : ℝ) ^ (1 - t) * w * (w : ℝ) ^ (t / 2) = (w : ℝ) ^ (2 - t / 2) := by
    rw [show (2 : ℝ) - t / 2 = (1 - t + 1) + t / 2 by ring, Real.rpow_add hw0, Real.rpow_add hw0, Real.rpow_one]
  have hl : (w : ℝ) + 1 ≤ 2 * (w : ℝ) ^ (2 - t / 2) := by
    have hh := Real.rpow_le_rpow_of_exponent_le hw' (show 1 ≤ 2 - t / 2 by linarith)
    rw [Real.rpow_one] at hh
    linarith
  unfold budget
  rw [Nat.cast_add, Nat.cast_mul]
  calc
    _ ≤ 5 * (w : ℝ) ^ (1 - t) * (D * (2 : ℝ) ^ w * w * (w : ℝ) ^ (t / 2)) +
        200000 * (2 : ℝ) ^ w * (2 * (w : ℝ) ^ (2 - t / 2)) := by
      apply add_le_add (mul_le_mul hcnt hp (by positivity) (by positivity))
      push_cast
      gcongr
    _ = _ := by rw [← hsum]; ring

private theorem extend_bound {F : Type} [Field F] {C p : ℝ} (hp : 0 ≤ p)
    (h : ∀ᶠ w : ℕ in atTop, ∃ v, Tag F w w v ∧ (v : ℝ) ≤ C * (2 : ℝ) ^ w * (w : ℝ) ^ p) :
    Lookup.ShortTag F p := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  choose v hv using tag_exists F
  let D := max C (∑ i ∈ Finset.range N, (v i : ℝ))
  refine ⟨D, fun w hw => ?_⟩
  by_cases h : N ≤ w
  · obtain ⟨m, hm, hm'⟩ := hN w h
    exact ⟨m, hm, hm'.trans (by gcongr; exact le_max_left _ _)⟩
  have hh : (v w : ℝ) ≤ D :=
    (Finset.single_le_sum (f := fun i => (v i : ℝ)) (fun i _ => by positivity)
      (Finset.mem_range.mpr (lt_of_not_ge h))).trans (le_max_right _ _)
  refine ⟨_, hv w, ?_⟩
  have hD : 0 ≤ D := (Nat.cast_nonneg _).trans hh
  calc
    (v w : ℝ) ≤ D * 1 * 1 := by simpa using hh
    _ ≤ D * (2 : ℝ) ^ w * (w : ℝ) ^ p :=
      mul_le_mul (mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) hD)
        (Real.one_le_rpow (by exact_mod_cast hw) hp) (by norm_num) (by positivity)

theorem short_of_wide {F : Type} [Field F]
    (wide : WideTag F) : ∃ p : ℝ, 1 < p ∧ p < 2 ∧ Lookup.ShortTag F p := by
  obtain ⟨A, hA, C, hC⟩ := wide (1 / 2) (by norm_num)
  have hA' : 1 < (A : ℝ) := by exact_mod_cast hA
  let t := 1 / (A : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := (div_lt_one (by linarith)).mpr hA'
  have htA : t * (A : ℝ) = 1 := div_mul_cancel₀ _ (by linarith)
  obtain ⟨B, _, E, hE⟩ := wide (t / 2) (by linarith)
  let D := max 1 (max C E)
  have hD : 1 ≤ D := le_max_left _ _
  have hCD : C ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hED : E ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  let T : ℕ := 30 * 3 ^ A
  let R : ℝ := 20000000000 * 3 * D * T
  refine ⟨2 - t / 2, by linarith, by linarith, ?_⟩
  apply extend_bound (C := 5 * R + 400000) (by linarith)
  filter_upwards [scales ht ht' B] with w h
  obtain ⟨s, hs, hs2, hsu, hsl, hexp⟩ := h
  let b := s + 2
  let k := w - 2 * s
  let U := T * w
  have he : s + (b + k) = w + 2 := by omega
  have hg : b + k + 1 ≤ w := by omega
  have hw : 1 ≤ w := by omega
  have hU : 10 * (w + 2) ≤ U := calc
    _ ≤ 30 * w := by omega
    _ ≤ (30 * 3 ^ A) * w := Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right 30 (by positivity))
  obtain ⟨hwidth, hlocal⟩ := local_width htA hs hsu
  obtain ⟨x, hx, hx'⟩ := hC (s + b + 1) U (by omega)
    (hwidth.trans (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_left _ (by decide))))
  obtain ⟨y, hy, hy'⟩ := hE (b + k + 1) (U * 2 ^ s) (by omega)
    ((Nat.pow_le_pow_left hg B).trans (hexp.trans (Nat.le_mul_of_pos_left _ (by omega))))
  obtain ⟨v, hv, hv'⟩ := budget_net F w s s b k U (U * 2 ^ s) x y (by omega) le_rfl he hU
    (Nat.mul_le_mul_right _ hU) hx hy
  refine ⟨v, hv', (Nat.cast_le.mpr hv).trans (budget_bound hw ht' hsl ?_)⟩
  have hρ : 1 ≤ (w : ℝ) ^ (t / 2) := Real.one_le_rpow (by exact_mod_cast hw) (by linarith)
  have hglobal : ((b + k + 1 : ℕ) : ℝ) ^ (t / 2) ≤ 3 * (w : ℝ) ^ (t / 2) := by
    have hh : ((b + k + 1 : ℕ) : ℝ) ^ (t / 2) ≤ (w : ℝ) ^ (t / 2) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hg) (by linarith)
    linarith
  let L := 3 * D * (w : ℝ) ^ (t / 2)
  have hL : 1 ≤ L := by unfold L; nlinarith
  have hx'' : (x : ℝ) ≤ L * (2 : ℝ) ^ (s + b + 1) * U := calc
    _ ≤ _ := hx'
    _ ≤ D * (2 : ℝ) ^ (s + b + 1) * U * (3 * (w : ℝ) ^ (t / 2)) := by gcongr
    _ = _ := by unfold L; ring
  have hy'' : (y : ℝ) ≤ L * (2 : ℝ) ^ (b + k + 1) * ((U : ℝ) * 2 ^ s) := calc
    _ ≤ _ := hy'
    _ ≤ D * (2 : ℝ) ^ (b + k + 1) * (U * 2 ^ s : ℕ) * (3 * (w : ℝ) ^ (t / 2)) := by gcongr
    _ = _ := by unfold L; push_cast; ring
  refine (pass_bound he hL hx'' hy'').trans_eq ?_
  unfold L U R
  rw [Nat.cast_mul]
  ring

end OAI.LinearAlgebra.MatrixExponent.Radix


