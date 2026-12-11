-- Prove2me | Definitions.hex_96.hex_c0.Def_SQChunk063b
-- name    : SQChunk063b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T03:53:17.081179+00:00
-- url     : https://prove2.me/theorems/96c0e742-f795-51d9-a9b4-da9a90613430
-- title:
--   SQChunk063b
-- statement:
--   SQChunk063b is the next chunk in the square-exponent development, following the published chunk 062b. It continues the square-exponentiation argument, importing only the published 062b predecessor.

import Definitions.hex_65.hex_df.Def_SQChunk062b
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.BatchDescent.Observed -/

/-! # Checking short bin controls while hiding the unique anchor tape -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows

open Classical Coloring Transcript

variable {H v K m d ℓ u : ℕ} {D Z X : Type}

def anchored (e : Fin H ↪ Anchor v K) (src : Fin H → D → Bool)
    (i : Fin K) (p : BinKey v D) : Bool :=
  p.2.elim (decide ((i, p.1) ∈ Set.range e))
    (fun k => Function.extend e (fun j => src j k) (fun _ => false) (i, p.1))

theorem BinData.anchored {code : (D → Bool) → Descriptor m d ℓ} {l : Inventory H m d}
    (hv : 0 < v) (hs : ∀ i, size (l i) u ≤ v) (hk : bins l u v ≤ K)
    {ix : Index l u} {f : Label H m ℓ} {src : Fin H → D → Bool}
    (hlen : ∀ i, (code (src i)).len = l i) (hf : ∀ i, (code (src i)).label = f i)
    (hi : ∀ i j p (k : Fin (l i j p)), (code (src i)).slot j p k.val = (ix i j ⟨p, k⟩).val) :
    BinData code l u v K hv hs hk ix f src (PackRows.anchored (anchor l u v K hv hs hk) src) :=
  ⟨fun _ _ => decide_eq_true_iff,
    fun i k => (anchor l u v K hv hs hk).injective.extend_apply (fun j => src j k) (fun _ => false) i, hlen, hf, hi⟩

variable [Fintype X] [Fintype D] [Fintype Z] {w j h r cap : ℕ}

/-- The public input determines every anchor bit. Summing over that
intermediate tape therefore preserves the scalar weight. -/
theorem bin_service (F : Type) [Field F] (len : (D → Bool) → ℕ)
    (code : (D → Bool) → Descriptor m d ℓ) (user : (D → Bool) → Fin d → Fin (2 ^ r) → Z → Bool)
    (src : B h → D → X ⊕ Bool) (dst : Fin K → BinOut (2 ^ r) u m ℓ Z → X ⊕ Bool)
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hc : 3 ≤ cap) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap)
    (hd : Fintype.card D + (r + 1) < j) (hsize : 2 ^ h + K * 2 ^ r ≤ 2 ^ j)
    (hkey : Fintype.card (BinKey (2 ^ r) D) + Fintype.card (BinOut (2 ^ r) u m ℓ Z) < j) :
    ∃ f : (X → Bool) → F, WideWeight F cap (SortTables F w) f (10 ^ 12 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (l : Inventory (2 ^ h) m d) (hs : ∀ i, size (l i) u ≤ 2 ^ r)
        (hk : bins l u (2 ^ r) ≤ K),
        (∀ i, len (Sum.elim x id ∘ src i) = counts l u i) →
        let t := anchored (anchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk) (fun i => Sum.elim x id ∘ src i)
        f x = if ∀ i, Sum.elim x id ∘ dst i = binFunction u code user (t i) then 1 else 0 := by
  let Y := Fin K × BinKey (2 ^ r) D
  let O := Fin K × BinOut (2 ^ r) u m ℓ Z
  let get (i : Anchor (2 ^ r) K) (k : D) : (X ⊕ Y) ⊕ Bool := .inl (.inr (i.1, i.2, some k))
  let used (i : Anchor (2 ^ r) K) : (X ⊕ Y) ⊕ Bool := .inl (.inr (i.1, i.2, none))
  obtain ⟨t, ht, ht'⟩ := anchor_scatter (m := m) (d := d) (u := u) F len
    (fun i => liftTap ∘ src i) get used hj hj' hc ha hd hsize
  have hK : K ≤ 2 ^ j := (Nat.le_mul_of_pos_right K (Nat.two_pow_pos r)).trans
    ((Nat.le_add_left _ _).trans hsize)
  have hcap : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ cap := le_trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hj')) (by omega)) ha
  let input (i : Fin K) (k : BinKey (2 ^ r) D) : Y ⊕ Bool := .inl (i, k)
  let tap : Y ⊕ O → (X ⊕ Y) ⊕ Bool := Sum.elim (fun y => .inl (.inr y)) (fun o => liftTap (dst o.1 o.2))
  have hnet := binTransform F code user input (Equiv.refl O) hj hj' hc hcap hkey hK
  obtain ⟨f, hf, hout⟩ := hide_unique hc ht (precompute hc ((tap_depends tap).bnet F) hnet)
  refine ⟨f, ?_, fun x l hs hk hl => ?_⟩
  · have hy : Fintype.card Y + Fintype.card O ≤ 2 ^ j * (2 * w) := by
      rw [show Fintype.card Y = K * Fintype.card (BinKey (2 ^ r) D) by
        rw [Fintype.card_prod, Fintype.card_fin],
        show Fintype.card O = K * Fintype.card (BinOut (2 ^ r) u m ℓ Z) by
          rw [Fintype.card_prod, Fintype.card_fin], ← mul_add]
      exact Nat.mul_le_mul hK (hkey.le.trans (by omega))
    intro a i
    obtain ⟨q, hq, hn⟩ := hf a i
    refine ⟨q, hq.trans ?_, hn⟩
    have hh := Nat.mul_le_mul_left (2 ^ j) (show j ≤ 2 * w by omega)
    simp only [Fintype.card_sum, Install.localCost]
    ring_nf at hy hh ⊢
    omega
  let e := anchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk
  let val := anchored e (fun i => Sum.elim x id ∘ src i)
  let y : Y → Bool := Function.uncurry val
  have unique (z : Y → Bool) : t (Sum.elim x z) = if y = z then 1 else 0 := by
    rw [ht' _ l hs hk (by simpa only [read_lift_fun] using hl)]
    simp only [get, used, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, read_lift]
    congr 1
    apply propext
    constructor
    · rintro ⟨on, data⟩
      funext ⟨i, k, q⟩
      cases q with
      | none => exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (on (i, k)).symm)
      | some j => exact (data (i, k) j).symm
    · rintro rfl
      exact ⟨fun _ => decide_eq_true_iff, fun _ _ => rfl⟩
  rw [hout x y unique]
  simp only [Function.comp_apply]
  congr 1
  apply propext
  simp only [funext_iff, applyRows, tap, input,
    Sum.elim_inl, Sum.elim_inr, Function.comp_def, read_lift]
  exact ⟨fun h i k => (h (i, k)).symm, fun h p => (h p.1 p.2).symm⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

/-!
# Joining the two host names to a local header

The physical layout of the identifier is fixed in advance. Each output
bit needs only the activity flag and one bit of the short or long record.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows.Channels
open Classical Coloring Install Transcript

variable {h r n : ℕ}

abbrev Short (r : ℕ) := slots (word (r + 2))
abbrev Long (h : ℕ) := slots (word h) ⊕ slots (word h)

def short : Option (Bool × B r) → Short r → Bool
  | none => fun _ => false
  | some (b, i) => Sum.elim (fun _ => true) (Sum.elim (fun _ => b) ((Format.addr r).code i))

def long (x : B h × B h) : Long h → Bool := (Format.pair (.addr h) (.addr h)).code x

private abbrev Fields (h r : ℕ) := Long h ⊕ slots (word r)

variable (hn : 2 * h + r ≤ n)

private def placeBits : Fields h r ↪ slots (word n) :=
  (Function.Embedding.nonempty_of_card_le (show Fintype.card (Fields h r) ≤ Fintype.card (slots (word n))
    by simpa [Fields, Long, two_mul] using hn)).some

private def takeBit (i : slots (word n)) : Option (Fields h r) :=
  if hit : ∃ j, placeBits hn j = i then some hit.choose else none

private theorem take_place (j : Fields h r) : takeBit hn (placeBits hn j) = some j := by
  have h : ∃ i, placeBits hn i = placeBits hn j := ⟨j, rfl⟩
  rw [takeBit, dif_pos h, (placeBits hn).injective h.choose_spec]

private def write (x : Long h → Bool) (y : slots (word r) → Bool) (j : slots (word n)) :=
  (takeBit hn j).elim false (Sum.elim x y)

def code : (B h × B h × B r) ↪ Val (word n) where
  toFun x := (bits (word n)).symm (write hn (long (x.1, x.2.1)) ((Format.addr r).code x.2.2))
  inj' := by
    rintro ⟨i, j, k⟩ ⟨i', j', k'⟩ eq
    have he := (bits (word n)).symm.injective eq
    have hx : (i, j) = (i', j') := by
      apply (Format.pair (.addr h) (.addr h)).code.injective
      funext t
      simpa only [write, take_place, Option.elim_some, Sum.elim_inl, long] using
        congrFun he (placeBits hn (.inl t))
    have hy : k = k' := by
      apply (Format.addr r).code.injective
      funext t
      simpa only [write, take_place, Option.elim_some, Sum.elim_inr] using
        congrFun he (placeBits hn (.inr t))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    rw [hy]

def merge (x : Long h → Bool) (y : Short r → Bool) : Short n → Bool :=
  if y (.inl ()) then Sum.elim (fun _ => true)
    (Sum.elim (fun _ => y (.inr (.inl ()))) (write hn x (fun i => y (.inr (.inr i)))))
  else bits (word (n + 2)) (false, false, Lookup.zero n)

theorem merge_none (x : Long h → Bool) :
    merge hn x (short none) = bits (word (n + 2)) (false, false, Lookup.zero n) := rfl

theorem merge_eq (x : B h × B h) (y : Option (Bool × B r)) :
    merge hn (long x) (short y) = bits (word (n + 2)) (fill (code hn) x y) := by
  cases y with
  | none => rfl
  | some s =>
    obtain ⟨b, k⟩ := s
    funext t
    rcases t with _|_|i
    · rfl
    · rfl
    · exact congrFun ((bits (word n)).apply_symm_apply (write hn (long x) ((Format.addr r).code k))).symm i

private theorem merge_bit (i : Short n) :
    ∃ j : Long h ⊕ Short r, ∀ a b c d, b (.inl ()) = d (.inl ()) →
      Sum.elim a b j = Sum.elim c d j → merge hn a b i = merge hn c d i := by
  rcases i with _ | _ | k
  · refine ⟨.inr (.inl ()), fun a b c d he _ => ?_⟩
    simp only [merge, he, ite_apply, Sum.elim_inl]
  · refine ⟨.inr (.inr (.inl ())), fun a b c d he hf => ?_⟩
    change b _ = d _ at hf
    simp only [merge, he, ite_apply, Sum.elim_inr, Sum.elim_inl, hf]
  · cases hk : takeBit hn k with
    | none =>
      refine ⟨.inr (.inl ()), fun a b c d he _ => ?_⟩
      simp only [merge, he, ite_apply, Sum.elim_inr, write, hk, Option.elim_none]
    | some j =>
      refine ⟨Sum.map id (fun v => .inr (.inr v)) j, fun a b c d he hf => ?_⟩
      simp only [merge, he, ite_apply, Sum.elim_inr, write, hk, Option.elim_some]
      cases j <;> simp_all

variable {F I X : Type} [Field F] [Fintype I] [Fintype X]
    (lg : I → Long h → X ⊕ Bool) (sm : I → Short r → X ⊕ Bool) (out : I → Short n → X ⊕ Bool)

def written (x : X → Bool) : Prop :=
  ∀ i, Sum.elim x id ∘ out i = merge hn (Sum.elim x id ∘ lg i) (Sum.elim x id ∘ sm i)

theorem merge_net : Weight F (fun x => if written hn lg sm out x then 1 else 0)
    (Fintype.card X + 136 * (Fintype.card I * (n + 2)) + 17) := by
  let bad (x : X → Bool) (p : I × Short n) :=
    decide (Sum.elim x id (out p.1 p.2) ≠ merge hn (Sum.elim x id ∘ lg p.1) (Sum.elim x id ∘ sm p.1) p.2)
  have hb : Depends bad 3 := by
    rintro ⟨i, j⟩
    obtain ⟨k, hk⟩ := merge_bit hn j
    obtain ⟨A, ha, h₁⟩ := tap_depends (sm i) (.inl ())
    obtain ⟨B, hb, h₂⟩ := tap_depends (Sum.elim (lg i) (sm i)) k
    obtain ⟨D, hd, h₃⟩ := tap_depends (out i) j
    refine ⟨(A ∪ B) ∪ D, ?_, fun x y he => ?_⟩
    · have := Finset.card_union_le A B
      have := Finset.card_union_le (A ∪ B) D
      omega
    have h₁ := h₁ x y (fun _ h => he _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    have h₂ := h₂ x y (fun _ h => he _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have h₃ := h₃ x y (fun _ h => he _ (Finset.mem_union_right _ h))
    have eq : merge hn (Sum.elim x id ∘ lg i) (Sum.elim x id ∘ sm i) j =
        merge hn (Sum.elim y id ∘ lg i) (Sum.elim y id ∘ sm i) j :=
      hk _ _ _ _ h₁ (by cases k <;> exact h₂)
    simp only [Function.comp_apply] at h₃
    simp only [bad, eq, h₃]
  have net := ((hb.bnet F).comp (BNet.any F (I × Short n))).weight
    (Weight.dense F Unit (fun x => if x () then 0 else 1))
  convert net using 1
  · funext x
    have eq : (∃ i, bad x i = true) ↔ ¬written hn lg sm out x := by
      simp only [bad, written, Prod.exists, funext_iff, decide_eq_true_eq, not_forall, Function.comp_apply]
    simp only [Function.comp_apply, decide_eq_true_eq, eq, ite_not]
  · simp only [localCost, Fintype.card_prod, Fintype.card_unit, Short]
    rw [card_slots (word (n + 2)), wd_word]
    omega

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows.Channels
end

/-! # Routing and checking normalized internal headers -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
open Classical Transcript Coloring

variable {X Y D L T P : Type} {h r K d u j w m n cap : ℕ}

def readIndex (r : ℕ) : RelayRead (Fin (2 * 2 ^ r) × Fin (2 * 2 ^ r)) r :=
  fun c i => if he : ∃ j, c (i, j) = true then some he.choose else none

theorem readIndex_eq {c : Fin (2 * 2 ^ r) × Fin (2 * 2 ^ r) → Bool} {i j : Fin (2 * 2 ^ r)}
    (hc : ∀ k, c (i, k) = true ↔ k = j) : readIndex r c i = some j := by
  have he : ∃ k, c (i, k) = true := ⟨j, (hc j).mpr rfl⟩
  rw [readIndex, dif_pos he, (hc _).mp he.choose_spec]

theorem delivered_at {Z : Type} (e : B h × Fin d ↪ Address (2 ^ r) K)
    (srcLong : B h × Fin d → Z → X ⊕ Bool) (read : RelayRead L r) (ctrl : Fin K → L → X ⊕ Bool)
    (x : X → Bool) (v : Address (2 ^ r) K) (i : B h × Fin d)
    (hb : v.1 = (e i).1) (hr : read (Sum.elim x id ∘ ctrl v.1) v.2 = some (e i).2) :
    delivered e srcLong read ctrl x v = Sum.elim x id ∘ srcLong i := by
  funext t
  rw [delivered, hr, Option.elim_some, hb, Prod.mk.eta, e.injective.extend_apply]
  rfl

private theorem delivered_lift {Z : Type} (e : B h × Fin d ↪ Address (2 ^ r) K)
    (srcLong : B h × Fin d → Z → X ⊕ Bool) (read : RelayRead L r) (ctrl : Fin K → L → X ⊕ Bool)
    (x : X → Bool) (y : Y → Bool) (v : Address (2 ^ r) K) :
    delivered e (fun i => liftTap ∘ srcLong i) read (fun i => liftTap ∘ ctrl i) (Sum.elim x y) v =
      delivered e srcLong read ctrl x v := by
  funext k
  simp only [delivered, read_lift_fun, Function.comp_apply, read_lift]

namespace Channels

private theorem cost {X Y T N w : ℕ} (hp : 0 < N) (hy : Y ≤ N * (4 * w)) (ht : T ≤ N * (4 * w)) :
    8 * (X + Y) + 9 * (10 ^ 12 * (X + Y + N * (1 + w)) + 4 * (X + Y + 136 * T + 17)) ≤ 10 ^ 15 * (X + N * (1 + w)) := by
  ring_nf at *
  omega

theorem header_net (F : Type) [Field F] [Fintype X] [Fintype D] [Fintype L] [Fintype T] [Fintype P]
    (len : (D → Bool) → ℕ) (src : B h → D → X ⊕ Bool) (srcLong : B h × Fin d → Long h → X ⊕ Bool)
    (read : RelayRead L r) (ctrl : Fin K → L → X ⊕ Bool)
    (sm : Address (2 ^ r) K → Short r → X ⊕ Bool) (out : Address (2 ^ r) K → Short n → X ⊕ Bool)
    (hcode : 2 * h + r ≤ n) (hout : n + 2 ≤ 4 * w) (layout : Long h ↪ T × P)
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hc : 3 ≤ cap) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap)
    (hd : Fintype.card D + (r + 1) < j) (hL : j + 2 * h + 2 ≤ 4 * w)
    (hsize : 2 ^ h * d + K * (2 * 2 ^ r) ≤ 2 ^ j) (hdpos : 0 < d)
    (hz : Fintype.card L + 2 * ((2 * 2 ^ r) * Fintype.card P) < j) (ht : K * Fintype.card T ≤ 2 ^ j) :
    ∃ f : (X → Bool) → F, WideWeight F cap (SortTables F w) f (10 ^ 15 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (l : Inventory (2 ^ h) m d) (hs : ∀ i, size (l i) u ≤ 2 ^ r)
        (hk : bins l u (2 ^ r) ≤ K),
        (∀ i, len (Sum.elim x id ∘ src i) = counts l u i) →
        f x = if ∀ v, Sum.elim x id ∘ out v =
          merge hcode (delivered (portAnchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk) srcLong read ctrl x v)
            (Sum.elim x id ∘ sm v) then 1 else 0 := by
  let A := Address (2 ^ r) K
  let Y := A × Long h
  let get (a : A) (k : Long h) : (X ⊕ Y) ⊕ Bool := .inl (.inr (a, k))
  have hw : Fintype.card (Long h) = 2 * h := by simp [Long, two_mul]
  obtain ⟨t, ht₁, ht₂⟩ := port_relay (m := m) (u := u) F len (fun i => liftTap ∘ src i)
    (fun i => liftTap ∘ srcLong i) read (fun i => liftTap ∘ ctrl i) get layout hj hj' hc ha hd
    (by rwa [hw]) hsize hdpos hz ht
  have hnet := merge_net (F := F) hcode get (fun i => liftTap ∘ sm i) (fun i => liftTap ∘ out i)
  obtain ⟨f, hf, he⟩ := hide_unique hc ht₁ (of_weight hc hnet)
  refine ⟨f, ?_, fun x l hs hk hl => ?_⟩
  · intro a i
    obtain ⟨v, hv, net⟩ := hf a i
    refine ⟨v, hv.trans ?_, net⟩
    have hi : Fintype.card A ≤ 2 ^ j := by simp only [A, Address, Fintype.card_prod, Fintype.card_fin]; omega
    have hh : Fintype.card Y ≤ 2 ^ j * (4 * w) := by
      rw [show Fintype.card Y = Fintype.card A * Fintype.card (Long h) from Fintype.card_prod .., hw]
      exact Nat.mul_le_mul hi (by omega)
    rw [Fintype.card_sum]
    exact cost (Nat.two_pow_pos j) hh (Nat.mul_le_mul hi hout)
  let e := portAnchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk
  let values : Y → Bool := Function.uncurry (delivered e srcLong read ctrl x)
  have unique (y : Y → Bool) : t (Sum.elim x y) = if values = y then 1 else 0 := by
    rw [ht₂ _ l hs hk (by simpa only [read_lift_fun] using hl)]
    simp only [delivered_lift]
    congr 1
    exact propext ⟨fun h => funext fun ⟨i, j⟩ => (congrFun (h i) j).symm, by rintro rfl i; rfl⟩
  rw [he x values unique]
  simp only [written, read_lift_fun]
  rfl

end Channels
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

/-! # Coordinates of a terminal row layout -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Packing PackRows Coloring Assembly

structure Dimensions where
  /-- Logarithm of the original number of stacks. -/
  h : ℕ
  /-- Number of finest bundles per stack. -/
  b : ℕ
  /-- Number of stacks per row. -/
  q : ℕ
  /-- Half the row capacity in finest bundles. -/
  u : ℕ
  /-- Logarithm of the half-bin capacity in rows. -/
  r : ℕ
  /-- Bits per slice of a finest bundle. -/
  p : ℕ
  /-- Bin count. -/
  K : ℕ
  /-- Number of exterior channels per host. -/
  d : ℕ
  /-- Rows reserved per original exterior name. -/
  n : ℕ
  /-- Bit lengths of a paired internal identifier and an exterior name. -/
  a : ℕ
  e : ℕ
  width : q * b = 2 * u
  cover : n * q = 2 * 2 ^ h
  bpos : 0 < b
  qpos : 0 < q
  ppos : 0 < p

namespace Dimensions
variable (D : Dimensions) {F : Type} (S : Scheme F)

abbrev v := 2 ^ D.r
abbrev z := bundleSize D.v D.p
abbrev Addr := PackRows.Address D.v D.K
abbrev PortCount := 2 * 2 ^ S.d + D.d

abbrev StackBits := Fin D.b × Fin D.z
abbrev Label := Fin D.d × Cell D.h × Fin D.b
abbrev Source := Fin D.u → Option D.Label

abbrev ExteriorBits := Unit ⊕ (Fin D.q × Option (Fin D.h))
abbrev User := Channels.Short D.r ⊕ D.ExteriorBits
abbrev Names := Fin D.e
abbrev BinOutput := BinOut D.v D.u (2 ^ S.h) S.ℓ D.User
abbrev Decisions := (Fin D.K × D.BinOutput S) ⊕ (D.Addr × (Channels.Short D.a ⊕ D.Names))
abbrev Originals (x y : Wire) := (Stack.Outer x y × Cell D.h) × D.StackBits

theorem upos : 0 < D.u := by
  have h := D.width
  have := Nat.mul_pos D.qpos D.bpos
  omega

theorem zpos : 0 < D.z := Nat.mul_pos (by positivity) D.ppos

def cellCode : Cell D.h ↪ (Fin D.h → Bool) :=
  (Fintype.equivOfCardEq (by simp [Cell])).toEmbedding

end Dimensions
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-!
# The assignment of endpoint bundles at the terminal stage

Each original stack carries a fixed number of consecutive finest
bundles. Only the local channel and stack key are needed on the
short record. Long exterior names are shared by a host's blocks.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Assembly Coloring PackRows Classical

variable {F : Type} [Field F] {x y : Wire}

abbrev Dimensions.copies (D : Dimensions) := 2 ^ D.h * (D.b * D.z)

structure Assignment (D : Dimensions) (S : Scheme F) (G : Diagram F x y) where
  depth : ℕ
  state : Packing.HostNet F (Stack.fringe (copies x D.copies) (copies y D.copies)) depth D.z
  rows : S.format.obj
  post : S.Posting rows state
  capacity : ℕ
  holders : Stack.Holders G state capacity
  lane : B S.m → Stack.Outer x y → Fin D.d
  separate : ∀ i j a b, holders.core i a = holders.core j b →
    lane (post.host (holders.core i a)) i = lane (post.host (holders.core j b)) j → i = j
  reach : ∀ i, (Finset.univ.image (holders.core i)).card * D.q ≤ 2 ^ D.h
  strips : Strips (Exterior.ports post)

namespace Assignment
variable {D : Dimensions} {S : Scheme F} {G : Diagram F x y} (t : Assignment D S G)

abbrev inner := t.post.channels D.zpos
abbrev loc := t.holders.loc t.post.host t.post.block
abbrev outerCount := Exterior.lengths t.loc t.lane D.b
abbrev inventory := append t.inner.inventory t.outerCount

theorem inject_names (i j a b) (h : (t.loc i a).1 = (t.loc j b).1)
    (e : t.lane (t.loc i a).1 i = t.lane (t.loc j b).1 j) : i = j :=
  t.separate _ _ _ _ (t.post.host.injective h) e

theorem cap (i : Stack.Outer x y) :
    (Finset.univ.image fun s => (t.loc i s).1).card * D.q ≤ Fintype.card (Packing.Cell D.h) := by
  change (Finset.univ.image (t.post.host ∘ t.holders.core i)).card * D.q ≤ _
  rw [← Finset.image_image, Packing.card_cell]
  exact (Nat.mul_le_mul_right _ Finset.card_image_le).trans (t.reach i)

def external := (Exterior.addresses t.post t.holders t.lane D.zpos t.strips).choose

theorem ext_location (j : outer S t.rows D.z) :
    (t.external j).1 = j.val.1 ∧ (t.external j).2.1 = j.val.2.1 :=
  (Exterior.addresses t.post t.holders t.lane D.zpos t.strips).choose_spec.1 j

def pieces : Pieces S t.rows t.inventory D.v D.p :=
  t.post.pieces D.zpos (t.strips.uniform D.zpos) t.external t.ext_location

structure Fits : Prop where
  room : Pieces.Room (l := t.inventory) (u := D.u)
  position : ∀ i, size (t.inventory i) D.u ≤ D.v
  reserve : bins t.inventory D.u D.v ≤ D.K

variable (hw : t.Fits)

abbrev layout := make t.inventory D.u D.v D.K D.upos (by positivity) hw.room hw.position hw.reserve
abbrev index := t.pieces.index hw.room

def endpoint (i : Stack.Outer x y) (s : Packing.Cell D.h) (k : Fin D.b) : Endpoints t.inventory :=
  extendR _ _ (Exterior.point t.loc t.lane D.b ((i, s), k))

def coordinate (q : Endpoints t.inventory) : Fin D.u :=
  t.index hw q.1 q.2.1 q.2.2

def Registered (rows : B S.m → B S.h → D.Source) : Prop :=
  ∀ i j k c s b, rows i j k = some (c, s, b) ↔
    ∃ a : Stack.Outer x y, t.loc a s = (i, j) ∧ t.lane i a = c ∧ t.coordinate hw (t.endpoint a s b) = k

theorem end_bit (i : Stack.Outer x y) (s : Packing.Cell D.h) (k : Fin D.b) (j : Fin D.z) :
    t.pieces.slots (Exterior.ports t.post (((i, s), k), j)).val =
      (t.endpoint i s k, finProdFinEquiv.symm j) := by
  have e := (Exterior.addresses t.post t.holders t.lane D.zpos t.strips).choose_spec.2 ((i, s), k) j
  let u := t.external.symm (Exterior.point t.loc t.lane D.b ((i, s), k))
  change Exterior.ports t.post (((i, s), k), j) = toOuter t.pieces.uniform u j at e
  rw [e]
  unfold toOuter Pieces.slots
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map]
  unfold pieces
  rw [t.post.pieces_outer _ _ _ _ u]
  simp only [u, Equiv.apply_symm_apply, endpoint]

end Assignment
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-!
# Canonical row decisions

Short descriptors stay within their bins. Host names and exterior
names follow the selected port anchors. The three parts of the tape
are functional, including every unused bit.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Dimensions
open PackRows Coloring Assembly Classical

variable {F Z X : Type} (D : Dimensions) (S : Scheme F)

abbrev Description (Z : Type) := (Z → Bool) → Descriptor (2 ^ S.h) (D.PortCount S) S.ℓ
abbrev Extras (Z : Type) := (Z → Bool) → Fin D.d → Fin D.v → D.ExteriorBits → Bool
abbrev Group := B S.m × Fin (D.PortCount S)
abbrev Counts := Inventory (2 ^ S.m) (2 ^ S.h) (D.PortCount S)
abbrev CodeFits := 2 * S.m + D.r ≤ D.a

structure FitsControls (Z : Type) [Fintype Z] (w j cap t p : ℕ) : Prop where
  lower : w ≤ j
  upper : j + 1 ≤ 2 * w
  gates : 3 ≤ cap
  large : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap
  desc : Fintype.card Z + (D.r + 1) < j
  short : Fintype.card (BinKey D.v Z) + Fintype.card (D.BinOutput S) < j
  hosts : j + 2 * S.m + 2 ≤ 4 * w
  names : j + D.e + 2 ≤ 4 * w
  slots : 2 ^ S.m * (D.PortCount S) + D.K * (2 * D.v) ≤ 2 ^ j
  code : D.CodeFits S
  head : D.a + 2 ≤ 4 * w
  hosts_fit : 2 * S.m ≤ t * p
  names_fit : D.e ≤ t * p
  slice : (2 * D.v) ^ 2 + 2 * (2 * D.v * p) < j
  slices : D.K * t ≤ 2 ^ j

def exteriorLane (j : Fin (D.PortCount S)) : Option (Fin D.d) :=
  if h : j.val < 2 * 2 ^ S.d then none else
    some ⟨j.val - 2 * 2 ^ S.d, by have := j.isLt; unfold PortCount at this; omega⟩

def flags (code : D.Description S Z) (user : D.Extras Z)
    (x : Z → Bool) (j : Fin (D.PortCount S)) (k : Fin D.v) : D.User → Bool :=
  Sum.elim (Channels.short (Channels.source (2 ^ S.d) D.d D.u D.v (code x).len j k.val))
    (fun z => (D.exteriorLane S j).elim false (fun p => user x p k z))

def longNames (s : S.format.obj) (p : D.Group S) : Channels.Long S.m → Bool :=
  Channels.long (Channels.names (fun i => (s i).1) p.1 p.2)

def extNames (names : B S.m → Fin D.d → D.Names → Bool) (p : D.Group S) : D.Names → Bool :=
  fun j => (D.exteriorLane S p.2).elim false (fun k => names p.1 k j)

def chooseBits {Y : Type} (f : Fin D.K → D.BinOutput S → Y) (i : Fin D.K)
    (p : Fin (2 * D.v) × Fin (2 * D.v)) : Y := f i (.inr (p.1, .inr (.inl p.2)))

def shortBits {Y : Type} (f : Fin D.K → D.BinOutput S → Y) (r : D.Addr)
    (j : Channels.Short D.r) : Y := f r.1 (.inr (r.2, .inr (.inr (.inl j))))

def fetch {Y : Type} (anc : D.Group S ↪ D.Addr) (b : Fin D.K → D.BinOutput S → Bool)
    (labels : D.Group S → Y → Bool) (i : D.Addr) (k : Y) : Bool :=
  (readIndex D.r (D.chooseBits S b i.1) i.2).elim false fun j =>
    Function.extend anc (fun a => labels a k) (fun _ => false) (i.1, j)

def decideRows (hn : D.CodeFits S) (code : D.Description S Z) (user : D.Extras Z)
    (sd : B S.m → Z → Bool) (r : S.format.obj) (ext : B S.m → Fin D.d → D.Names → Bool)
    (l : D.Counts S) (hs : ∀ i, size (l i) D.u ≤ D.v) (hk : bins l D.u D.v ≤ D.K) :
    D.Decisions S → Bool :=
  let a := anchor l D.u D.v D.K (Nat.two_pow_pos _) hs hk
  let b g := binFunction D.u code (D.flags S code user) (anchored a sd g)
  let e := portAnchor l D.u D.v D.K (Nat.two_pow_pos _) hs hk
  Sum.elim (Function.uncurry b) fun i =>
    Sum.elim (Channels.merge hn (D.fetch S e b (D.longNames S r) i.1) (D.shortBits S b i.1))
      (D.fetch S e b (D.extNames S ext) i.1) i.2

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Dimensions
end

/-! # Checking the terminal decisions from short and long descriptors -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Dimensions
open PackRows Coloring Assembly Classical Transcript

variable {F Z X : Type} (D : Dimensions) (S : Scheme F)

private def hostTap (ts : S.format.pins → X ⊕ Bool) (a : D.Group S) : Channels.Long S.m → X ⊕ Bool :=
  let own := Sum.inr ∘ (Format.addr S.m).code a.1
  if h : a.2.val < 2 * 2 ^ S.d then
    let k := Channels.decodeLane ⟨a.2.val, h⟩
    let other j := ts (a.1, .inl (k.2, j))
    if k.1 then Sum.elim other own else Sum.elim own other
  else Sum.elim own own

private theorem hostTap_eq (ts : S.format.pins → X ⊕ Bool) (x : X → Bool) :
    (fun a => Sum.elim x id ∘ D.hostTap S ts a) =
      D.longNames S (S.format.code.symm (Sum.elim x id ∘ ts)) := by
  let r := S.format.code.symm (Sum.elim x id ∘ ts)
  have he (i : B S.m) (j : B S.d) (t : slots (word S.m)) :
      Sum.elim x id (ts (i, .inl (j, t))) = (Format.addr S.m).code ((r i).1 j) t :=
    (congrFun (S.format.code.apply_symm_apply (Sum.elim x id ∘ ts)) (i, .inl (j, t))).symm
  funext a t
  unfold hostTap longNames Channels.names
  by_cases h : a.2.val < 2 * 2 ^ S.d
  · simp only [dif_pos h]
    cases (Channels.decodeLane ⟨a.2.val, h⟩).1 <;> cases t <;> first | rfl | exact he _ _ _
  · simp only [dif_neg h]
    cases t <;> rfl

private def extTap (ext : B S.m → Fin D.d → D.Names → X ⊕ Bool) (p : D.Group S)
    (j : D.Names) : X ⊕ Bool :=
  (D.exteriorLane S p.2).elim (.inr false) (fun k => ext p.1 k j)

private theorem extTap_eq (ext : B S.m → Fin D.d → D.Names → X ⊕ Bool) (x : X → Bool) :
    (fun p => Sum.elim x id ∘ D.extTap S ext p) = D.extNames S (fun i j => Sum.elim x id ∘ ext i j) := by
  funext p k
  unfold extTap extNames
  simp only [Function.comp_apply]
  cases D.exteriorLane S p.2 <;> rfl

private theorem fetch_eq {Y : Type} (e : D.Group S ↪ D.Addr)
    (b : Fin D.K → D.BinOutput S → X ⊕ Bool) (src : D.Group S → Y → X ⊕ Bool) (x : X → Bool) :
    delivered e src (readIndex D.r) (D.chooseBits S b) x =
      D.fetch S e (fun i => Sum.elim x id ∘ b i) (fun p => Sum.elim x id ∘ src p) := rfl

private theorem tape_ok {A B C Y Z : Type} (b : A → B → Bool)
    (l : (A → B → Bool) → C → Y → Bool) (r : (A → B → Bool) → C → Z → Bool)
    (x : (A × B) ⊕ (C × (Y ⊕ Z)) → Bool) :
    let p i j := x (.inl (i, j))
    (∀ i, p i = b i) ∧ (∀ i, (fun j => x (.inr (i, .inl j))) = l p i) ∧
      (∀ i, (fun j => x (.inr (i, .inr j))) = r p i) ↔
        x = Sum.elim (Function.uncurry b) (fun i => Sum.elim (l b i.1) (r b i.1) i.2) := by
  intro p
  constructor
  · rintro ⟨a, h, k⟩
    rw [funext a] at h k
    funext i
    rcases i with ⟨i, j⟩ | ⟨i, j|j⟩
    · exact congrFun (a i) j
    · exact congrFun (h i) j
    · exact congrFun (k i) j
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

variable [Field F] [Fintype X] [Fintype Z] {w j cap t p : ℕ} (h : D.FitsControls S Z w j cap t p)
    (ts : S.format.pins → X ⊕ Bool) (ext : B S.m → Fin D.d → D.Names → X ⊕ Bool)
    (sd : B S.m → Z → X ⊕ Bool) (dst : D.Decisions S → X ⊕ Bool)
    (code : D.Description S Z) (user : D.Extras Z)

theorem controls_net :
    ∃ f : (X → Bool) → F, WideWeight F cap (SortTables F w) f (10 ^ 16 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (l : D.Counts S) (hs : ∀ i, size (l i) D.u ≤ D.v) (hk : bins l D.u D.v ≤ D.K),
        (∀ i, (code (Sum.elim x id ∘ sd i)).len = l i) →
        f x = if Sum.elim x id ∘ dst = D.decideRows S h.code code user (fun i => Sum.elim x id ∘ sd i)
          (S.format.code.symm (Sum.elim x id ∘ ts)) (fun i j => Sum.elim x id ∘ ext i j) l hs hk
          then 1 else 0 := by
  let len x := size (code x).len D.u
  let b i j := dst (.inl (i, j))
  let head i j := dst (.inr (i, .inl j))
  let name i j := dst (.inr (i, .inr j))
  let read := readIndex D.r
  let ctrl := D.chooseBits S b
  have hp : 0 < D.PortCount S := by unfold PortCount; positivity
  have hsize : 2 ^ S.m + D.K * D.v ≤ 2 ^ j :=
    (Nat.add_le_add (Nat.le_mul_of_pos_right _ hp) (Nat.mul_le_mul_left _ (by omega))).trans h.slots
  have hsli : Fintype.card (Fin (2 * D.v) × Fin (2 * D.v)) + 2 * ((2 * D.v) * Fintype.card (Fin p)) < j := by
    simpa [pow_two] using h.slice
  have ht : D.K * Fintype.card (Fin t) ≤ 2 ^ j := by simpa using h.slices
  obtain ⟨a, ha, ea⟩ := bin_service F len code (D.flags S code user) sd b h.lower h.upper h.gates h.large
    h.desc hsize h.short
  obtain ⟨e₁⟩ : Nonempty (Channels.Long S.m ↪ Fin t × Fin p) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Channels.Long, two_mul] using h.hosts_fit)
  obtain ⟨g, hg, eg⟩ := Channels.header_net (m := 2 ^ S.h) (u := D.u) F len sd (D.hostTap S ts)
    read ctrl (D.shortBits S b) head h.code h.head e₁ h.lower h.upper h.gates h.large
    h.desc h.hosts h.slots hp hsli ht
  obtain ⟨e₂⟩ : Nonempty (D.Names ↪ Fin t × Fin p) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Names] using h.names_fit)
  obtain ⟨k, hk, ek⟩ := port_relay (m := 2 ^ S.h) (u := D.u) F len sd (D.extTap S ext)
    read ctrl name e₂ h.lower h.upper h.gates h.large h.desc (by simpa [Names] using h.names)
    h.slots hp hsli ht
  have net := wide_mul h.gates ha (wide_mul h.gates hg hk)
  refine ⟨fun x => a x * (g x * k x), ?_, fun x l hs hr he => ?_⟩
  · intro a i
    obtain ⟨s, hv, hv'⟩ := net a i
    exact ⟨s, hv.trans (by omega), hv'⟩
  have hl (i) : len (Sum.elim x id ∘ sd i) = counts l D.u i := by unfold len counts; rw [he]
  change a x * (g x * k x) = _
  rw [ea _ l hs hr hl, eg _ l hs hr hl, ek _ l hs hr hl]
  simp only [read, ctrl, D.fetch_eq, D.hostTap_eq, D.extTap_eq, ite_mul, one_mul, zero_mul, ← ite_and]
  let e := portAnchor l D.u D.v D.K (Nat.two_pow_pos _) hs hr
  let left y i := Channels.merge h.code
    (D.fetch S e y (D.longNames S (S.format.code.symm (Sum.elim x id ∘ ts))) i) (D.shortBits S y i)
  let right y := D.fetch S e y (D.extNames S (fun i j => Sum.elim x id ∘ ext i j))
  congr 1
  exact propext (tape_ok _ left right (Sum.elim x id ∘ dst))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Dimensions
end

/-! # Reading the controls at an allocated port row -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows

variable {Z A : Type} {H u K m d ℓ r : ℕ} {code : (Z → Bool) → Descriptor m d ℓ}
    {l : Inventory H m d} {hs : ∀ i, size (l i) u ≤ 2 ^ r} {hk : bins l u (2 ^ r) ≤ K}
    {ix : Index l u} {f : Label H m ℓ} {src : Fin H → Z → Bool}
    {inp : Fin K → BinKey (2 ^ r) Z → Bool} (b : BinData code l u (2 ^ r) K (Nat.two_pow_pos _) hs hk ix f src inp)
    (flags : (Z → Bool) → Fin d → Fin (2 ^ r) → A → Bool)
    (hu : 0 < u) (ha : ∀ i j, arity (l i) j ≤ u)

local notation "arr" => make l u (2 ^ r) K hu (Nat.two_pow_pos r) ha hs hk
local notation "anc" => portAnchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk

include b in
theorem BinData.user_at (p : PortRows l u) (a : A) :
    let i := (arr).portLoc p
    binFunction u code flags (inp i.1) (.inr (i.2, .inr (.inr a))) =
      flags (src p.1) p.2.1 (p.2.2.castLE (ports_le hs ..)) a := by
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [b.user flags hu ha]
  constructor
  · rintro ⟨p', h, k, hk', hw⟩
    have := (arr).portLoc.injective h
    subst p'
    rw [show k = p.2.2.castLE (ports_le hs ..) from Fin.ext hk'] at hw
    exact hw
  · exact fun hh => ⟨p, rfl, _, rfl, hh⟩

include b in
theorem BinData.user_off (i : Address (2 ^ r) K) (hi : i ∉ Set.range (arr).portLoc) (a : A) :
    binFunction u code flags (inp i.1) (.inr (i.2, .inr (.inr a))) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨p, hp, _⟩ := (b.user flags hu ha i a).mp h
  exact hi ⟨p, hp⟩

include b in
theorem BinData.read_port (p : PortRows l u) :
    let i := (arr).portLoc p
    readIndex r (fun y => binFunction u code flags (inp i.1) (.inr (y.1, .inr (.inl y.2)))) i.2 =
      some ((anc) (p.1, p.2.1)).2 := by
  intro i
  refine readIndex_eq (fun k => ?_)
  rw [b.choose flags hu ha]
  exact ⟨fun ⟨q, hq, eq⟩ => (arr).portLoc.injective hq ▸ eq, fun h => ⟨p, rfl, h⟩⟩

include b in
theorem BinData.read_off (i : Address (2 ^ r) K) (hi : i ∉ Set.range (arr).portLoc) :
    readIndex r (fun y => binFunction u code flags (inp i.1) (.inr (y.1, .inr (.inl y.2)))) i.2 = none := by
  apply dif_neg
  rintro ⟨j, hj⟩
  obtain ⟨p, hp, _⟩ := (b.choose flags hu ha i j).mp hj
  exact hi ⟨p, hp⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

/-! # Interpreting the decisions for a registered placement -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly PackRows Coloring Classical

namespace Dimensions

variable {F Z Y : Type} {D : Dimensions} {S : Scheme F}
    {l : D.Counts S} {hs : ∀ i, size (l i) D.u ≤ D.v} {hk : bins l D.u D.v ≤ D.K}
    {code : D.Description S Z} {ix : Index l D.u} {f : PackRows.Label (2 ^ S.m) (2 ^ S.h) S.ℓ}
    {sd : B S.m → Z → Bool} {inp : Fin D.K → BinKey D.v Z → Bool}
    (data : BinData code l D.u D.v D.K (Nat.two_pow_pos _) hs hk ix f sd inp)
    (user : D.Extras Z) (ha : ∀ i j, arity (l i) j ≤ D.u)

local notation "out" => (fun g => binFunction D.u code (D.flags S code user) (inp g))
local notation "arr" => make l D.u D.v D.K D.upos (Nat.two_pow_pos _) ha hs hk
local notation "anc" => portAnchor l D.u D.v D.K (Nat.two_pow_pos _) hs hk

include data in
private theorem fetch_at (y : D.Group S → Y → Bool) (p : PortRows l D.u) :
    D.fetch S anc out y ((arr).portLoc p) = y (p.1, p.2.1) := by
  let i := (arr).portLoc p
  have hb : i.1 = ((anc) (p.1, p.2.1)).1 := rfl
  have hr : readIndex D.r (D.chooseBits S out i.1) i.2 = some ((anc) (p.1, p.2.1)).2 :=
    data.read_port (D.flags S code user) D.upos ha p
  funext k
  change D.fetch S anc out y i k = _
  rw [fetch, hr, Option.elim_some, hb, Prod.mk.eta, (anc).injective.extend_apply]

include data in
private theorem fetch_off (y : D.Group S → Y → Bool) (i : D.Addr) (h : i ∉ Set.range (arr).portLoc) :
    D.fetch S anc out y i = fun _ => false := by
  have hr : readIndex D.r (D.chooseBits S out i.1) i.2 = none :=
    data.read_off (D.flags S code user) D.upos ha i h
  funext k
  rw [fetch, hr, Option.elim_none]

end Dimensions

namespace Assignment

variable {F Z : Type} [Field F] {x y : Wire} {S : Scheme F} {D : Dimensions} {G : Diagram F x y}
    (t : Assignment D S G) (hw : t.Fits) (hc : D.CodeFits S) (user : D.Extras Z) (sd : B S.m → Z → Bool)
    (ext : B S.m → Fin D.d → D.Names → Bool)

structure Observed (v : D.Decisions S → Bool) : Prop where
  moves : ∀ i b, v (.inl (i, .inl b)) = (t.layout hw).moves i b
  format : ∀ i b, v (.inl (i.1, .inr (i.2, .inl b))) = (t.layout hw).format (t.index hw) (labels S t.rows) i b
  head : ∀ i b, v (.inr (i, .inl b)) =
    MatrixExponent.bits (word (D.a + 2)) (t.inner.header (t.layout hw) hw.position (Channels.code hc) i) b
  flags : ∀ (a : PortRows t.inventory D.u) b, let i := (t.layout hw).portLoc a
    v (.inl (i.1, .inr (i.2, .inr (.inr (.inr b))))) =
      (D.exteriorLane S a.2.1).elim false
        (fun k => user (sd a.1) k (a.2.2.castLE (ports_le hw.position ..)) b)
  name : ∀ (a : PortRows t.inventory D.u) b,
    v (.inr ((t.layout hw).portLoc a, .inr b)) = D.extNames S ext (a.1, a.2.1) b
  flags_off : ∀ i ∉ Set.range (t.layout hw).portLoc, ∀ b,
    v (.inl (i.1, .inr (i.2, .inr (.inr (.inr b))))) = false
  name_off : ∀ i ∉ Set.range (t.layout hw).portLoc, ∀ b, v (.inr (i, .inr b)) = false

theorem observed (code : D.Description S Z)
    (hlen : ∀ i, (code (sd i)).len = t.inventory i)
    (hlabel : ∀ i, (code (sd i)).label = labels S t.rows i)
    (hslot : ∀ i j p (k : Fin (t.inventory i j p)),
      (code (sd i)).slot j p k.val = (t.index hw i j ⟨p, k⟩).val) :
    t.Observed hw hc user sd ext
      (D.decideRows S hc code user sd t.rows ext t.inventory hw.position hw.reserve) := by
  let flags := D.flags S code user
  let a := anchor t.inventory D.u D.v D.K (Nat.two_pow_pos _) hw.position hw.reserve
  let e := portAnchor t.inventory D.u D.v D.K (Nat.two_pow_pos _) hw.position hw.reserve
  let b (g) := binFunction D.u code flags (anchored a sd g)
  let L := t.layout hw
  have data := BinData.anchored (Nat.two_pow_pos _) hw.position hw.reserve hlen hlabel hslot
  have atPort (p : PortRows t.inventory D.u) (j : D.User) :
      b (L.portLoc p).1 (.inr ((L.portLoc p).2, .inr (.inr j))) =
        flags (sd p.1) p.2.1 (p.2.2.castLE (ports_le hw.position ..)) j :=
    data.user_at flags D.upos hw.room p j
  have offPort (i : D.Addr) (h : i ∉ Set.range L.portLoc) (j : D.User) :
      b i.1 (.inr (i.2, .inr (.inr j))) = false := data.user_off flags D.upos hw.room i h j
  refine ⟨data.moves flags D.upos hw.room, data.format flags D.upos hw.room,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    change Channels.merge hc (D.fetch S e b (D.longNames S t.rows) i) (D.shortBits S b i) k =
      MatrixExponent.bits (word (D.a + 2)) (t.inner.header L hw.position (Channels.code hc) i) k
    by_cases hi : i ∈ Set.range L.portLoc
    · obtain ⟨p, rfl⟩ := hi
      have hlong : D.fetch S e b (D.longNames S t.rows) (L.portLoc p) =
          Channels.long (Channels.names (fun i => (t.rows i).1) p.1 p.2.1) :=
        Dimensions.fetch_at data user hw.room _ p
      have hshort : D.shortBits S b (L.portLoc p) = Channels.short
          (Channels.source (2 ^ S.d) D.d D.u D.v (t.inventory p.1) p.2.1 p.2.2.val) := by
        funext j
        have he := atPort p (.inl j)
        simpa only [Dimensions.shortBits, flags, Dimensions.flags, Sum.elim_inl, hlen, Fin.val_castLE] using he
      rw [hlong, hshort, Channels.merge_eq]
      obtain ⟨i, j, r⟩ := p
      rw [t.post.header_eq_fill D.zpos L hw.position (Channels.code hc) D.upos]
    · have hshort : D.shortBits S b i = Channels.short none := funext fun j => offPort i hi (.inl j)
      rw [hshort, Channels.merge_none, t.inner.header_absent L hw.position (Channels.code hc) i hi]
  · exact fun p j => atPort p (.inr j)
  · exact fun p j => congrFun (Dimensions.fetch_at data user hw.room (D.extNames S ext) p) j
  · exact fun i hi j => offPort i hi (.inr j)
  · exact fun i hi j => congrFun (Dimensions.fetch_off data user hw.room (D.extNames S ext) i hi) j

end Assignment
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior.Fields -/

/-!
# Summing the port tape

Use an independent service to check the original exterior positions.
The zero pad outside the image of the pin embedding ensures that every
setting of the free interior wires contributes once.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
open Assembly Coloring Transcript Classical

variable {F X : Type} [Field F] {S : Scheme F} {r : S.format.obj}
    {u v K p d a : ℕ} {l : Inventory (2 ^ S.m) (2 ^ S.h) d}

namespace Wires
variable (T : Wires S u v K p a (X ⊕ Tape u v K p))

def correctPacket (A : Pieces S r l v p) (L : PackRows.Layout l u v K)
    (π : PacketPlan (Address v K) a) : Prop :=
  ∀ y : Tape u v K p → Bool, Links.pad (A.inside L) y →
    ((∀ i, (π.head i).1 = true → Function.curry y (π.peer i) = Function.curry y i) ↔
      ∀ i j, S.Joins r i j → y (A.inside L i) = y (A.inside L j))

def correctExterior (A : Pieces S r l v p) (L : PackRows.Layout l u v K) (z : S.exposed r → Bool)
    (g : (X ⊕ Tape u v K p → Bool) → F) (x : X → Bool) : Prop :=
  ∀ y, Links.pad (A.inside L) y →
    g (Sum.elim x y) = if ∀ i, y (A.inside L i.val) = z i then 1 else 0

local instance : DecidableEq (Tape u v K p) := Classical.decEq _

omit [Field F] in
private theorem condition (p q : Prop) [Decidable p] [Decidable q] {d : Decidable (p ∧ q)} (a b : F) :
    @ite F (p ∧ q) d a b = if p then if q then a else b else b := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem sum_tape (x : X → Bool) (A : Pieces S r l v p) (L : PackRows.Layout l u v K)
    (π : PacketPlan (Address v K) a) (z : S.exposed r → Bool)
    (g : (X ⊕ Tape u v K p → Bool) → F)
    (hr : ∀ y, T.read (Sum.elim x y) = y)
    (hp : correctPacket A L π) (he : correctExterior A L z g x) :
    (∑ y, T.test A L π (Sum.elim x y) * g (Sum.elim x y)) = S.eval r z := by
  let e := A.inside L
  have hi : Function.Injective (Links.put e) := by
    intro a b eq
    rw [← Links.read_put e a, eq, Links.read_put]
  symm
  unfold Scheme.eval
  refine Fintype.sum_of_injective (Links.put e) hi _ _ ?_ ?_
  · intro y hy
    have hn : ¬ Links.pad e y := fun h => hy ⟨_, Links.put_read _ h⟩
    simp [test, hr, hn, e]
  · intro y
    have h := Links.padded e y
    have hy := Links.read_put e y
    have hj (i) : Links.put e y (e i) = y i := congrFun hy i
    unfold test
    rw [hr, he _ h]
    simp only [hp _ h, hj, Scheme.Agrees, ← Function.comp_assoc, show A.inside L = e from rfl,
      h, true_and, hy, mul_ite, mul_one, mul_zero]
    exact condition (∀ i : S.exposed r, y i.val = z i) (∀ i j, S.Joins r i j → y i = y j) _ _

theorem evaluator [Fintype X] {w j cap m : ℕ} {U : Set (Table F)}
    (ok : Fits S u v K p a w j cap) (hU : SortTables F w ⊆ U)
    (g : (X ⊕ Tape u v K p → Bool) → F) (hg : WideWeight F cap U g m) :
    ∃ f : (X → Bool) → F, WideWeight F cap U f
        (10000000 * (Fintype.card X + 2 ^ j * (1 + w) + m)) ∧
      ∀ (r : S.format.obj) (d : ℕ) (l : Inventory (2 ^ S.m) (2 ^ S.h) d)
        (A : Pieces S r l v p) (ha : Pieces.Room (l := l) (u := u))
        (L : PackRows.Layout l u v K) (π : PacketPlan (Address v K) a)
        (z : S.exposed r → Bool) (x : X → Bool),
        (∀ y, T.Supplied A ha L π.head (Sum.elim x y)) → (∀ y, T.read (Sum.elim x y) = y) →
        correctPacket A L π → correctExterior A L z g x → f x = S.eval r z := by
  obtain ⟨f, hf, he⟩ := T.service ok
  let Y := Tape u v K p
  let cost := 500000 * (Fintype.card (X ⊕ Y) + 2 ^ j * (1 + w))
  let job (b : Bool) := if b then f else g
  let charge (b : Bool) := if b then cost else m
  have H (b : Bool) : WideWeight F cap U (job b) (charge b) := by
    cases b
    · exact hg
    · intro v i
      obtain ⟨k, hk, h⟩ := hf v i
      exact ⟨k, hk, h.mono le_rfl hU⟩
  have net := wide_sum job (fun _ => id) charge ok.gates H
  have hY : Fintype.card Y ≤ 2 ^ j * w := by
    simp only [Y, Fintype.card_prod, Fintype.card_fin]
    apply Nat.mul_le_mul ok.slots
    have := ok.move
    have := ok.upper
    change 2 * u * bundleSize v p ≤ w
    omega
  refine ⟨fun x => ∑ y : Y → Bool, f (Sum.elim x y) * g (Sum.elim x y), ?_, ?_⟩
  · intro v i
    obtain ⟨k, hk, hn⟩ := net v i
    refine ⟨k, ?_, ?_⟩
    · simp only [Fintype.sum_bool, charge, Bool.false_eq_true, ite_true, ite_false, cost,
        Fintype.card_sum] at hk
      have small : Fintype.card Y ≤ 2 ^ j * (1 + w) := hY.trans (Nat.mul_le_mul_left _ (by omega))
      dsimp only [Y] at small hk; omega
    · simpa [weightedSum, job] using hn
  · intro r d l A ha L π z x hs hr hp hg
    trans ∑ y, T.test A L π (Sum.elim x y) * g (Sum.elim x y)
    · exact Finset.sum_congr rfl (fun y _ => congrArg (· * _) (he _ _ _ _ _ _ _ _ (hs y)))
    · exact T.sum_tape x A L π z g hr hp hg

end Wires
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

/-!
# Computing exterior controls from one host's short labels

Each block lists only channel, stack number and segment. Count distinct
stacks, order them by the fixed stack index, and take prefixes across
blocks. Global exterior names do not enter this computation.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Packing Finset
open scoped Classical

variable (D : Dimensions) {J : Type} {H k : ℕ}

def listed (l : D.Source) (c : Fin D.d) :=
  univ.filter fun s : Cell D.h => ∃ i t, l i = some (c, s, t)

def countAt (l : D.Source) (c : Fin D.d) := (listed D l c).card * D.b

def prior (l : D.Source) (c : Fin D.d) (s : Cell D.h) :=
  ((listed D l c).filter fun t => Fintype.equivFin (Cell D.h) t < Fintype.equivFin _ s).card

def ordinal (l : Fin k → D.Source) (c : Fin D.d) (t : Fin k) (s : Cell D.h) :=
  PackRows.start (fun x => (listed D (l x) c).card) t + prior D (l t) c s

def occupied (l : Fin k → D.Source) (c : Fin D.d) (r : Fin D.v) (i : Fin D.q) (s : Cell D.h) : Prop :=
  ∃ t, s ∈ listed D (l t) c ∧
    ordinal D l c t s / D.q = r.val ∧ ordinal D l c t s % D.q = i.val

def readAddr (l : Fin k → D.Source) (c : Fin D.d) (r : Fin D.v) (i : Fin D.q) : Option (Cell D.h) :=
  if h : ∃ s, occupied D l c r i s then some h.choose else none

def program (rows : Fin k → D.Source) (channel : Fin D.d) (ord : Fin D.v) : D.ExteriorBits → Bool
  | .inl _ => decide (∃ i s, occupied D rows channel ord i s)
  | .inr (i, j) => encode ((readAddr D rows channel ord i).map D.cellCode) j

variable (loc : J → Cell D.h → Fin H × Fin k) (χ : Fin H → J → Fin D.d)
  (rows : Fin H → Fin k → D.Source)

def Accurate : Prop := ∀ i j c s, s ∈ listed D (rows i j) c ↔ ∃ t, loc t s = (i, j) ∧ χ i t = c

def Separate : Prop :=
  ∀ i j a b, (loc i a).1 = (loc j b).1 → χ (loc i a).1 i = χ (loc j b).1 j → i = j

namespace Accurate
variable {D loc χ rows} (a : Accurate D loc χ rows) (sep : Separate D loc χ)
include a sep

theorem listed_eq (i : J) (s : Cell D.h) (t : Fin k) :
    let v := (loc i s).1
    listed D (rows v t) (χ v i) = univ.filter (fun j => loc i j = (v, t)) := by
  intro v
  ext j
  rw [a, mem_filter_univ]
  refine ⟨?_, fun h => ⟨i, h, rfl⟩⟩
  rintro ⟨l, hl, hc⟩
  have hv : (loc l j).1 = (loc i s).1 := by rw [hl]
  have e := sep l i j s hv (by rwa [hv])
  subst l; exact hl

theorem prior_eq (i : J) (s : Cell D.h) :
    prior D (rows (loc i s).1 (loc i s).2) (χ (loc i s).1 i) s =
      (univ.filter fun t => loc i t = loc i s ∧
        Fintype.equivFin (Cell D.h) t < Fintype.equivFin _ s).card := by
  rw [prior, a.listed_eq sep i s, filter_filter]

variable [Fintype J]

theorem counts_eq (v : Fin H) (t : Fin k) (c : Fin D.d) :
    counts loc χ v t c = (listed D (rows v t) c).card := by
  have hf := lengths_eq loc χ 1 v t c
  simp only [lengths, mul_one] at hf
  rw [hf]
  apply card_bij (fun x _ => x.2)
  · intro x hx
    obtain ⟨hl, hc⟩ := (mem_filter.mp hx).2
    exact (a _ _ _ _).mpr ⟨x.1, hl, by simpa only [hl] using hc⟩
  · intro x hx y hy he
    obtain ⟨hl, hc⟩ := (mem_filter.mp hx).2
    obtain ⟨hl', hc'⟩ := (mem_filter.mp hy).2
    exact Prod.ext (sep _ _ _ _ (congrArg Prod.fst (hl.trans hl'.symm)) (hc.trans hc'.symm)) he
  · intro i hi
    obtain ⟨j, hj, hc⟩ := (a _ _ _ _).mp hi
    exact ⟨(j, i), mem_filter.mpr ⟨mem_univ _, hj, by simpa only [hj] using hc⟩, rfl⟩

theorem countAt (v : Fin H) (t : Fin k) (c : Fin D.d) :
    Exterior.countAt D (rows v t) c = lengths loc χ D.b v t c := by
  rw [lengths, Exterior.countAt, a.counts_eq sep]

theorem point_slot (i : J) (s : Cell D.h) (q : Fin D.b) :
    (point loc χ D.b ((i, s), q)).2.2.2.val =
      prior D (rows (loc i s).1 (loc i s).2) (χ (loc i s).1 i) s * D.b + q.val := by
  rw [Exterior.point_slot, stack_slot loc χ sep, a.prior_eq sep]

theorem rank (i : J) (s : Cell D.h) : PackRows.rank _ (stack loc χ (i, s)) =
    ordinal D (rows (loc i s).1) (χ (loc i s).1 i) (loc i s).2 s := by
  unfold PackRows.rank ordinal
  rw [stack_slot loc χ sep, a.prior_eq sep]
  congr 2
  funext t
  exact a.counts_eq sep _ _ _

end Accurate
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end

/-! # Reading the exterior stacks of a registered assignment -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Assignment
open Packing Coloring PackRows Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Dimensions} {S : Scheme F} {G : Diagram F x y}
  (t : Assignment D S G) (hw : t.Fits)

theorem accurate {rows : B S.m → B S.h → D.Source} (h : t.Registered hw rows) :
    Exterior.Accurate D t.loc t.lane rows := by
  intro i j c s
  simp only [Exterior.listed, Finset.mem_filter_univ]
  constructor
  · rintro ⟨k, b, hh⟩
    obtain ⟨a, h₁, h₂, _⟩ := (h _ _ _ _ _ _).mp hh
    exact ⟨a, h₁, h₂⟩
  · rintro ⟨a, h₁, h₂⟩
    let b : Fin D.b := ⟨0, D.bpos⟩
    exact ⟨t.coordinate hw (t.endpoint a s b), b, (h _ _ _ _ _ _).mpr ⟨a, h₁, h₂, rfl⟩⟩

def descriptor : Exterior.Descriptor (Stack.Outer x y) (Cell D.h) D.Addr (Fin D.q) D.n :=
  (Exterior.make_descriptor t.loc t.lane t.inject_names D.bpos D.qpos t.cap
    (by simpa using D.cover) D.width _ (t.layout hw)).choose

theorem placement (i : Stack.Outer x y) (s : Cell D.h) (k : Fin D.b) :
    let slot := (t.layout hw).portSlots (t.endpoint i s k)
    slot.1 = ((t.descriptor hw).place (i, s)).1 ∧
      slot.2.val = ((t.descriptor hw).place (i, s)).2.val * D.b + k.val :=
  (Exterior.make_descriptor t.loc t.lane t.inject_names D.bpos D.qpos t.cap
    (by simpa using D.cover) D.width _ (t.layout hw)).choose_spec i s k

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Assignment
end

/-! # Correct exterior fields at every occupied port -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Assignment
open Packing Coloring PackRows Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Dimensions} {S : Scheme F} {G : Diagram F x y}
  (t : Assignment D S G) (hw : t.Fits)

private theorem portrow_iff {H m d u : ℕ} {l : Inventory H m d} (s : Endpoints l) (r : PortRows l u) :
    portRow l u s = r ↔ s.1 = r.1 ∧ s.2.2.1 = r.2.1 ∧ rank l s / (2 * u) = r.2.2.val := by
  constructor
  · intro h; subst r; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨v, c, k⟩ := r
    rintro ⟨rfl, rfl, he⟩
    exact congrArg (fun z => (⟨s.1, s.2.2.1, z⟩ : PortRows l u)) (Fin.ext he)

/-- Identify a stack at an inside address by its host, channel, and
ordinal in the concatenation of the blocks of that channel. -/
theorem placed_iff (r : PortRows t.inventory D.u) (q : Fin D.q) (i : Stack.Outer x y) (s : Cell D.h) :
    let n := rank _ (Exterior.stack t.loc t.lane (i, s))
    (t.descriptor hw).place (i, s) = ((t.layout hw).portLoc r, q) ↔
      (t.loc i s).1 = r.1 ∧ Fin.natAdd (2 * 2 ^ S.d) (t.lane (t.loc i s).1 i) = r.2.1 ∧
        n / D.q = r.2.2.val ∧ n % D.q = q.val := by
  intro n
  let j : Fin D.b := ⟨0, D.bpos⟩
  have h := t.placement hw i s j
  have eq : rank t.inventory (t.endpoint i s j) = n * D.b := by
    unfold endpoint inventory outerCount
    rw [rank_extendR, Exterior.point_rank]; rfl
  have col : ((t.descriptor hw).place (i, s)).2.val = n % D.q := by
    have hh := h.2
    rw [(t.layout hw).ordinal, eq, ← D.width, Nat.mul_mod_mul_right] at hh
    exact Nat.mul_right_cancel D.bpos hh.symm
  rw [Prod.ext_iff, ← h.1, (t.layout hw).locate, (t.layout hw).portLoc.injective.eq_iff,
    portrow_iff, eq, ← D.width, Nat.mul_div_mul_right _ _ D.bpos]
  simp only [Fin.ext_iff, col, and_assoc]
  rfl

variable {rows : B S.m → B S.h → D.Source} (ok : t.Registered hw rows)
  (r : PortRows t.inventory D.u) (c : Fin D.d) (o : Fin D.v)
  (hc : r.2.1 = Fin.natAdd (2 * 2 ^ S.d) c) (hr : r.2.2.val = o.val)
include ok hc hr

theorem occupied_iff (q : Fin D.q) (s : Cell D.h) :
    Exterior.occupied D (rows r.1) c o q s ↔
      ∃ i, (t.descriptor hw).place (i, s) = ((t.layout hw).portLoc r, q) := by
  have ac := t.accurate hw ok
  constructor
  · rintro ⟨j, hj, h₁, h₂⟩
    obtain ⟨i, hi, he⟩ := (ac _ _ _ _).mp hj
    refine ⟨i, (t.placed_iff hw r q i s).mpr ?_⟩
    simp only [ac.rank t.inject_names, hi, he, hc, hr, h₁, h₂, and_self]
  · rintro ⟨i, h⟩
    obtain ⟨hi, he, h₁, h₂⟩ := (t.placed_iff hw r q i s).mp h
    rw [hc, Fin.natAdd_inj, hi] at he
    rw [ac.rank t.inject_names, hi, he] at h₁ h₂
    exact ⟨(t.loc i s).2, (ac _ _ _ _).mpr ⟨i, Prod.ext hi rfl, he⟩, h₁.trans hr, h₂⟩

theorem program_active :
    Exterior.program D (rows r.1) c o (.inl ()) = ((t.descriptor hw).owner ((t.layout hw).portLoc r)).isSome := by
  apply Bool.eq_iff_iff.mpr
  simp only [Exterior.program, decide_eq_true_eq, Option.isSome_iff_exists]
  constructor
  · rintro ⟨q, s, h⟩
    obtain ⟨i, hi⟩ := (t.occupied_iff hw ok r c o hc hr q s).mp h
    exact ⟨i, ((t.descriptor hw).addr_eq _ _ _ _).mpr hi |>.1⟩
  · rintro ⟨i, hi⟩
    obtain ⟨s, hs⟩ := ((t.descriptor hw).owner_eq _ _).mp hi
    exact ⟨_, s, (t.occupied_iff hw ok r c o hc hr _ s).mpr ⟨i, Prod.ext hs rfl⟩⟩

theorem program_addr (q : Fin D.q) {i : Stack.Outer x y}
    (hi : (t.descriptor hw).owner ((t.layout hw).portLoc r) = some i) :
    (fun j => Exterior.program D (rows r.1) c o (.inr (q, j))) =
      Exterior.encode (((t.descriptor hw).addr ((t.layout hw).portLoc r) q).map D.cellCode) := by
  have eq s : Exterior.occupied D (rows r.1) c o q s ↔
      (t.descriptor hw).addr ((t.layout hw).portLoc r) q = some s := by
    rw [t.occupied_iff hw ok r c o hc hr]
    simp only [← (t.descriptor hw).addr_eq, hi, Option.some.injEq, exists_eq_left']
  have he : Exterior.readAddr D (rows r.1) c o q =
      (t.descriptor hw).addr ((t.layout hw).portLoc r) q := by
    unfold Exterior.readAddr
    split
    · rename_i h
      exact ((eq _).mp h.choose_spec).symm
    · rename_i h
      cases hx : (t.descriptor hw).addr _ q with
      | none => rfl
      | some s => exact (h ⟨s, (eq s).mpr hx⟩).elim
  simp only [Exterior.program, he]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Assignment
end

/-!
# Fixed taps for the two terminal checks

A complete row groups stacks for the exterior test. The same offsets
are read as finest bundles for the table and internal-wire tests.
No payload bits are identified when forming the arrays.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly Coloring PackRows Classical

variable {F X : Type} {x y : Wire} {S : Scheme F} {D : Dimensions}

abbrev Dimensions.Tape (D : Dimensions) := PackRows.Tape D.u D.v D.K D.p

def Dimensions.userBit (D : Dimensions) (S : Scheme F) (i : D.Addr) (k : D.ExteriorBits) :
    D.Decisions S := .inl (i.1, .inr (i.2, .inr (.inr (.inr k))))

def Dimensions.offset (D : Dimensions) (j : Fin D.q) (p : D.StackBits) : Body D.u D.v D.p :=
  ((finProdFinEquiv (j, p.1)).cast D.width, finProdFinEquiv.symm p.2)

structure Screen (D : Dimensions) (S : Scheme F) (x y : Wire) (X : Type) where
  source : D.Originals x y → X
  tape : D.Decisions S → X
  names : Stack.Outer x y ↪ (D.Names → Bool)

namespace Screen
variable (Q : Screen D S x y X)

def int : Wires S D.u D.v D.K D.p D.a (X ⊕ D.Tape) where
  control i k := .inl (.inl (Q.tape (.inl (i, .inl k))))
  format i k := .inl (.inl (Q.tape (.inl (i.1, .inr (i.2, .inl k)))))
  head i k := .inl (.inl (Q.tape (.inr (i, .inl k))))
  body i := .inl (.inr i)

def ext : Exterior.Input (X ⊕ D.Tape) D.Addr (Stack.Outer x y) (Packing.Cell D.h)
    (Fin D.q) D.Names (Fin D.h) D.StackBits where
  names := Q.names
  keys := D.cellCode
  header i
    | none => .inl (.inl (Q.tape (D.userBit S i (.inl ()))))
    | some k => .inl (.inl (Q.tape (.inr (i, .inr k))))
  body i
    | (j, .inl k) => .inl (.inl (Q.tape (D.userBit S i (.inr (j, k)))))
    | (j, .inr p) => .inl (.inr (i, D.offset j p))
  source i s k := .inl (Q.source ((i, s), k))

variable [Field F] {G : Diagram F x y} (t : Assignment D S G) (hw : t.Fits)

def Flags (hn : 2 * S.m + D.r ≤ D.a) (z : X → Bool) : Prop :=
  let L := t.layout hw
  let c := z ∘ Q.tape
  (∀ i b, c (.inl (i, .inl b)) = L.moves i b) ∧
  (∀ i b, c (.inl (i.1, .inr (i.2, .inl b))) = L.format (t.index hw) (labels S t.rows) i b) ∧
  (∀ i b, c (.inr (i, .inl b)) =
    bits (word (D.a + 2)) (t.inner.header L hw.position (Channels.code hn) i) b) ∧
  (∀ i, Exterior.flag (c (D.userBit S i (.inl ()))) (fun b => c (.inr (i, .inr b))) =
    ((t.descriptor hw).owner i).map Q.names) ∧
  ∀ i j, (t.descriptor hw).owner i = some j → ∀ k,
    Exterior.decode (fun b => c (D.userBit S i (.inr (k, b)))) =
      ((t.descriptor hw).addr i k).map D.cellCode

def supplied (z : X → Bool) (i : S.exposed t.rows) : Bool :=
  let a := (Exterior.ports t.post).symm i
  z (Q.source (a.1.1, a.1.2, a.2))

theorem supplied_at (z : X → Bool) (i : Stack.Outer x y) (s : Packing.Cell D.h)
    (j : Fin D.b) (k : Fin D.z) :
    Q.supplied t z (Exterior.ports t.post (((i, s), j), k)) = z (Q.source ((i, s), j, k)) := by
  simp [supplied]

theorem inside_at (i : Stack.Outer x y) (s : Packing.Cell D.h) (j : Fin D.b) (k : Fin D.z) :
    t.pieces.inside (t.layout hw) (Exterior.ports t.post (((i, s), j), k)).val =
      (((t.descriptor hw).place (i, s)).1, D.offset ((t.descriptor hw).place (i, s)).2 (j, k)) := by
  unfold Pieces.inside
  simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, t.end_bit]
  obtain ⟨ha, hb⟩ := t.placement hw i s j
  refine Prod.ext ha (Prod.ext (Fin.ext ?_) rfl)
  change _ = j.val + D.b * ((t.descriptor hw).place (i, s)).2.val
  exact hb.trans (by ring)

theorem correct_ext (z : X → Bool) (v : D.Tape → Bool) :
    Q.ext.Supplied (Sum.elim z v) (t.descriptor hw).owner (t.descriptor hw).addr ↔
      ∀ i, v (t.pieces.inside (t.layout hw) i.val) = Q.supplied t z i := by
  rw [Exterior.Descriptor.supplied]
  constructor
  · intro h i
    obtain ⟨⟨⟨⟨j, s⟩, u⟩, k⟩, rfl⟩ := (Exterior.ports t.post).surjective i
    rw [inside_at, Q.supplied_at]
    exact h j s (u, k)
  · rintro h j s ⟨u, k⟩
    specialize h (Exterior.ports t.post (((j, s), u), k))
    rw [inside_at, Q.supplied_at] at h
    exact h

end Screen
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section
/-! # Capacity bounds for checking the exterior and interior arrays -/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Dimensions
open PackRows

variable {F : Type} (D : Dimensions) (S : Assembly.Scheme F)

/-- A stack has one activity bit, its address and its payload. -/
abbrev recordWidth := D.h + 1 + D.b * D.z

structure FitsScreen (x y : Wire) (w j cap : ℕ) : Prop where
  core : Wires.Fits S D.u D.v D.K D.p D.a w j cap
  code : 2 * S.m + D.r ≤ D.a
  wide : w ≤ D.e + D.q * D.recordWidth + 2
  narrow : D.e + D.q * D.recordWidth + 2 ≤ 4 * w
  small : 2 * (D.q * D.recordWidth + 1) < j
  slots : D.K * (2 * D.v) + (wd x + wd y) * D.n ≤ 2 ^ j
  arity : 2 * 2 ^ (D.h + 2) * (D.recordWidth + 1) ≤ min cap (min (2 ^ ((Nat.clog 2 w) ^ 3)) (2 ^ (w / 2)))

variable {D S} {x y : Wire} {w j cap : ℕ}

theorem FitsScreen.tape (f : D.FitsScreen S x y w j cap) :
    Fintype.card D.Tape ≤ 2 ^ j * w := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  apply Nat.mul_le_mul f.core.slots
  change 2 * D.u * D.z ≤ w
  have hm := f.core.move
  have := f.core.upper
  change (4 * D.v * D.u) ^ 2 + 2 * (2 * D.u * D.z) < j at hm
  omega

theorem FitsScreen.supply (f : D.FitsScreen S x y w j cap) :
    (wd x + wd y) * 2 ^ (D.h + 2) * (D.h + D.b * D.z + 3) ≤ 6 * 2 ^ j * w := by
  have h := f.small
  have := f.core.upper
  have hw : D.q * D.recordWidth ≤ w := by omega
  have hr : D.h + D.b * D.z + 3 ≤ 3 * D.recordWidth := by unfold recordWidth; omega
  have hs : (wd x + wd y) * D.n ≤ 2 ^ j := (Nat.le_add_left ..).trans f.slots
  calc
    _ ≤ (wd x + wd y) * 2 ^ (D.h + 2) * (3 * D.recordWidth) := Nat.mul_le_mul_left _ hr
    _ = 6 * ((wd x + wd y) * D.n) * (D.q * D.recordWidth) := by
      rw [show 2 ^ (D.h + 2) = 2 * (D.n * D.q) by rw [D.cover, pow_add]; ring]
      ring
    _ ≤ 6 * 2 ^ j * w := Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hw

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Dimensions
end

/-!
# A single terminal evaluator for all supported layouts

The same weighted network receives original data and all row decisions.
Its scalar value is the ordered-span contraction named by the decisions.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Screen
open Assembly PackRows Transcript Classical

variable {F X : Type} [Field F] {x y : Wire} {S : Scheme F} {D : Dimensions}
    (Q : Screen D S x y X) {w j cap : ℕ}

private theorem valid {G : Diagram F x y} (t : Assignment D S G) (hw : t.Fits)
    (hn : 2 * S.m + D.r ≤ D.a) (x : X → Bool) (hx : Q.Flags t hw hn x) (y : D.Tape → Bool) :
    Q.ext.Valid D.n (Sum.elim x y) (t.descriptor hw).owner (t.descriptor hw).addr :=
  (t.descriptor hw).valid _ _ hx.2.2.2.1 hx.2.2.2.2

variable [Fintype X]

private theorem exterior (h : D.FitsScreen S x y w j cap) :
    ∃ g : (X ⊕ D.Tape → Bool) → F,
      WideWeight F cap (Allowed F w) g (10000000 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (G : Diagram F x y) (t : Assignment D S G) (hw : t.Fits) b,
        Q.Flags t hw h.code b →
        Wires.correctExterior t.pieces (t.layout hw) (Q.supplied t b) g b := by
  have hc : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ cap := by
    apply le_trans _ h.core.large
    have := h.core.upper
    gcongr <;> omega
  have hcard : Fintype.card (Exterior.Body (Fin D.q) (Fin D.h) D.StackBits) = D.q * D.recordWidth := by
    simp [Dimensions.recordWidth]
  have hsrc : Fintype.card (Stack.Outer x y) = wd x + wd y := by simp
  have room : Fintype.card (Packing.Cell D.h) + D.n * Fintype.card (Fin D.q) ≤ 2 ^ (D.h + 2) := by
    rw [Packing.card_cell, Fintype.card_fin, D.cover, pow_add]
    omega
  obtain ⟨g, hg, he⟩ := Q.ext.supply (F := F) h.core.gates h.core.lower h.core.upper hc
    (by rw [hcard, Fintype.card_fin]; exact h.wide)
    (by rw [hcard, Fintype.card_fin]; exact h.narrow)
    (by rw [hcard]; exact h.small)
    (by rw [hsrc, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact h.slots) room
    (by
      simp only [Fintype.card_fin, Fintype.card_prod]
      have hr := h.arity
      rw [show D.recordWidth + 1 = D.h + D.b * D.z + 2 by unfold Dimensions.recordWidth; omega] at hr
      exact hr)
  refine ⟨g, ?_, fun G t hw b hb y _ => ?_⟩
  · intro a i
    obtain ⟨v, hv, hnet⟩ := hg a i
    refine ⟨v, ?_, hnet⟩
    rw [hsrc, Fintype.card_sum, Fintype.card_fin,
      show Fintype.card D.StackBits = D.b * D.z by simp] at hv
    have ht := h.tape
    have hS := h.supply
    rw [mul_assoc 6] at hS
    have := Nat.mul_le_mul_left (2 ^ j) (Nat.le_add_left w 1)
    omega
  · rw [he _ _ _ (Q.valid t hw h.code b hb y), Q.correct_ext]
    split <;> rfl

theorem run (h : D.FitsScreen S x y w j cap) :
    ∃ g : (X → Bool) → F, WideWeight F cap (Allowed F w) g
        (10 ^ 15 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (G : Diagram F x y) (t : Assignment D S G) (hw : t.Fits) b,
        Q.Flags t hw h.code b → g b = S.eval t.rows (Q.supplied t b) := by
  obtain ⟨f, hf, ef⟩ := Q.exterior h
  obtain ⟨g, hg, eg⟩ := Q.int.evaluator h.core sort_allowed f hf
  refine ⟨g, ?_, fun G t hw b hb => ?_⟩
  · intro a i
    obtain ⟨v, hv, hnet⟩ := hg a i
    exact ⟨v, by omega, hnet⟩
  · obtain ⟨π, hπ, hlinks⟩ := t.post.core_plan D.zpos (t.strips.uniform D.zpos) t.external
      t.ext_location (t.layout hw) hw.position (Channels.code h.code)
    apply eg _ _ _ t.pieces hw.room (t.layout hw) π (Q.supplied t b) b _
      (fun _ => rfl) hlinks (ef _ _ _ _ hb)
    intro y
    rw [hπ]
    exact ⟨fun i => funext (hb.1 i), fun i => funext (hb.2.1 i),
      fun i => funext fun k => (hb.2.2.1 i k).symm⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Screen
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.BatchDescent.Encoded -/

section
/-! # Specialization of a sorting-based descent to exceptional widths -/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Filter

/-- The compiler uses full-length sorting gates on ordinary records and
cheap short tables. Its cost counts every port, including those of sorts. -/
def Compilation (F : Type) [Field F] : Prop :=
  ∃ K : ℕ, ∃ a : ℝ, 0 < a ∧ ∀ κ : ℝ, 0 < κ →
    ∀ᶠ w : ℕ in atTop, ∀ (x y : Wire) (k : Val x → Val y → F) (v M : ℕ),
      Net F x y k v → v + wd x + wd y ≤ M → 2 ^ w ≤ M →
      (M : ℝ) ≤ (2 ^ w : ℕ) ^ (21 / 20 : ℝ) →
      ∃ d u s : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (2 ^ w : ℕ) ^ κ ∧
        Wide F u (Allowed F w) (copies x d) (copies y d) (power k d) s ∧
        (s : ℝ) ≤ K * d * ((M : ℝ) * (w : ℝ) ^ (-a) + (wd x + wd y : ℕ))

-- Ordinary sorting on a polylogarithmic number of address bits is
-- affordable on the same exceptional sequence as the full-length sorts.
private theorem short_cost {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ((2 + (Nat.clog 2 w) ^ 3) ^ 2 : ℕ) ≤ (w : ℝ) ^ ε := by
  let C := 1 + 1 / Real.log 2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < C := by unfold C; positivity
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg := (isLittleO_log_rpow_rpow_atTop 6 he).const_mul_left ((2 + C ^ 3) ^ 2)
  filter_upwards [eventually_gt_atTop 1, hlog.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually hg.eventuallyLE] with w hw hp hh
  change 1 ≤ Real.log (w : ℝ) at hp
  have hs : (Nat.clog 2 w : ℝ) ≤ C * Real.log w := by
    have hn : (2 : ℝ) ^ (Nat.clog 2 w).pred ≤ w := by
      exact_mod_cast (Nat.pow_pred_clog_lt_self (b := 2) (by decide) hw).le
    have hl := Real.log_le_log (by positivity) hn
    rw [Real.log_pow] at hl
    have := (le_div_iff₀ h2).mpr hl
    have heq : (Nat.clog 2 w : ℝ) = (Nat.clog 2 w).pred + 1 := by
      exact_mod_cast (Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) hw)).symm
    rw [heq, show C * Real.log w = Real.log w + Real.log w / Real.log 2 by unfold C; ring]
    linarith
  rw [show (6 : ℝ) = (6 : ℕ) from rfl, Real.rpow_natCast,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hh
  push_cast
  calc
    _ ≤ (2 * (Real.log w) ^ 3 + (C * Real.log w) ^ 3) ^ 2 := by
      have ht : 1 ≤ (Real.log w) ^ 3 := one_le_pow₀ hp
      gcongr; linarith
    _ = (2 + C ^ 3) ^ 2 * (Real.log w) ^ 6 := by ring
    _ ≤ _ := (le_abs_self _).trans hh

private theorem cost {K d M e s v w a : ℝ}
    (hd : 0 ≤ d) (hM : 0 ≤ M) (he : 0 ≤ e) (hw : 1 ≤ w) (ha : 0 < a)
    (hbig : K + 1 ≤ w ^ (a / 16)) (hc : s ≤ K * d * (M * w ^ (-a) + e)) (hv : v ≤ w ^ (a / 16) * s) :
    v + d * e ≤ d * (M * w ^ (-(a / 2)) + e * w ^ (a / 2 / 4)) := by
  have hu : 1 ≤ w ^ (a / 16) := Real.one_le_rpow hw (by linarith)
  have hw' : 0 < w := zero_lt_one.trans_le hw
  let u := w ^ (a / 16)
  let S := d * (M * w ^ (-a) + e)
  have hS : 0 ≤ S := by unfold S; positivity
  have hex : d * e ≤ S := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hd
  have hs : s ≤ K * S := by rwa [mul_assoc] at hc
  have hprod : u * u = w ^ (a / 2 / 4) := by unfold u; rw [← Real.rpow_add hw']; congr 1; ring
  have hpow : w ^ (a / 2 / 4) * w ^ (-a) ≤ w ^ (-(a / 2)) := by
    rw [← Real.rpow_add hw']
    exact Real.rpow_le_rpow_of_exponent_le hw (by linarith)
  calc
    _ ≤ u * (K * S) + u * S := add_le_add (hv.trans (by gcongr)) (hex.trans (le_mul_of_one_le_left hS hu))
    _ = u * (K + 1) * S := by ring
    _ ≤ u * u * S := by gcongr
    _ = d * (M * (w ^ (a / 2 / 4) * w ^ (-a)) + e * w ^ (a / 2 / 4)) := by rw [hprod]; unfold S; ring
    _ ≤ _ := by gcongr

/-- A single compiled graph yields both versions of the descent theorem
at the same length and with the same exponent. -/
theorem descent {F : Type} [Field F] (compile : ¬Tagged.Hard F → Compilation F) :
    Diagonal.Descent F (Processor.Cheap F 50000 2) := by
  intro bad
  obtain ⟨K, a, ha, h⟩ := compile bad
  let C := 4 + 10 ^ 12 * K
  refine ⟨C, by unfold C; omega, a / 2, half_pos ha, fun κ hκ => ?_⟩
  have hp : 0 < a / 16 := by linarith
  have large := ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((C : ℝ) + 1)
  refine ((frequent_tags bad hp).and_eventually ((eventually_ge_atTop 64).and
    (large.and ((short_cost hp).and (h κ hκ))))).mono ?_
  rintro w ⟨⟨m, tag, cheap⟩, hw, hlarge, hshort, g⟩
  dsimp only
  intro x y k v M hv hm hn hM
  obtain ⟨d, u, s, hd, hd', network, hs⟩ := g x y k v M hv hm hn hM
  let e := wd x + wd y
  have hw' : 1 ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
  have hC : 1 ≤ (w : ℝ) ^ (a / 16) := Real.one_le_rpow hw' hp.le
  obtain ⟨⟨r, ht, hr⟩, s', hs', hsnet⟩ := expand hw hC tag cheap hshort network
  have hb : (10 ^ 12 * s : ℕ) ≤ (C : ℝ) * d * ((M : ℝ) * (w : ℝ) ^ (-a) + e) := by
    have hl : (10 : ℝ) ^ 12 * K ≤ C := by unfold C; push_cast; linarith
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ ≤ 10 ^ 12 * ((K : ℝ) * d * ((M : ℝ) * (w : ℝ) ^ (-a) + e)) := by gcongr
      _ = (10 ^ 12 * (K : ℝ)) * d * ((M : ℝ) * (w : ℝ) ^ (-a) + e) := by ring
      _ ≤ _ := by gcongr
  constructor
  · refine ⟨d, r + d * e, hd, hd', ⟨r, ht, rfl⟩, ?_⟩
    rw [Nat.cast_add, Nat.cast_mul]
    exact cost (by positivity) (by positivity) (by positivity) hw' ha hlarge hb hr
  · refine ⟨d, 2 ^ (w / 2), s', hd, hd', arity_cap w, hsnet, ?_⟩
    refine ((Nat.cast_le.mpr hs').trans hb).trans ?_
    gcongr; linarith

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-! # Recovering the lane and ordinal of each bundle from its short record -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly PackRows Coloring Classical

variable {F : Type} {x y : Wire} {S : Scheme F}

def Dimensions.position (D : Dimensions) (A : Pattern F S.d S.k S.e) (src : D.Source)
    (h : Fintype.card (Parts.Unit A D.z) ≤ D.u) (q : Parts.Unit A D.z) :
    Option (Fin (D.PortCount S) × ℕ) :=
  match src (Parts.number _ _ h q) with
  | some (c, s, j) => some (Fin.natAdd _ c, Exterior.prior D src c s * D.b + j.val)
  | none => (A.inner q.1.2).map (fun t => (Fin.castAdd D.d t.1, A.innerPrior t.1 t.2))

namespace Assignment

variable [Field F] {D : Dimensions} {G : Diagram F x y}
    (t : Assignment D S G) (hw : t.Fits)

theorem coordinate_inj {a b : Endpoints t.inventory}
    (h₁ : a.1 = b.1) (h₂ : a.2.1 = b.2.1) (h₃ : t.coordinate hw a = t.coordinate hw b) :
    a = b := by
  rcases a with ⟨i, j, a⟩
  rcases b with ⟨k, l, b⟩
  change i = k at h₁
  change j = l at h₂
  subst k; subst l
  exact congrArg (fun x => (⟨i, j, x⟩ : Endpoints t.inventory)) ((t.index hw i j).injective h₃)

theorem coordinate_equiv (a : units S t.rows D.z) :
    t.coordinate hw (t.pieces.equiv a) =
      Parts.number _ _ (t.pieces.fits hw.room a.1 a.2.1) a.2.2 := by
  obtain ⟨i, j, q⟩ := a
  change Parts.number _ _ (t.pieces.fits hw.room i j) ((t.pieces.locate i j).symm (t.pieces.locate i j q)) = _
  rw [Equiv.symm_apply_apply]

variable {s : B S.m → B S.h → D.Source} (hs : t.Registered hw s)

include hs in
private theorem unmarked (q : Endpoints t.inner.inventory) :
    s q.1 q.2.1 (t.coordinate hw (extendL _ t.outerCount q)) = none := by
  cases he : s q.1 q.2.1 (t.coordinate hw (extendL _ t.outerCount q)) with
  | none => rfl
  | some x =>
    rcases x with ⟨c, b, k⟩
    obtain ⟨i, hl, _, hk⟩ := (hs ..).mp he
    have hpos : extendL _ t.outerCount q = t.endpoint i b k :=
      t.coordinate_inj hw (congrArg Prod.fst hl.symm) (congrArg Prod.snd hl.symm) hk.symm
    exact (channels_disjoint _ _ q _ (congrArg (fun a => a.2.2.1) hpos)).elim

include hs in
theorem position_eq (hc : Exterior.Accurate D t.loc t.lane s) (q : units S t.rows D.z) :
    D.position (S := S) (pattern S t.rows q.1 q.2.1) (s q.1 q.2.1)
      (t.pieces.fits hw.room q.1 q.2.1) q.2.2 =
      some ((t.pieces.equiv q).2.2.1, (t.pieces.equiv q).2.2.2.val) := by
  unfold Dimensions.position
  rw [← t.coordinate_equiv hw q]
  rcases t.post.unit_cases D.zpos q with h | ⟨i, b, rfl⟩
  · let a : outer S t.rows D.z := ⟨q, h⟩
    obtain ⟨⟨⟨i, b⟩, k⟩, he⟩ := (Exterior.point t.loc t.lane D.b).surjective (t.external a)
    have hu : t.pieces.equiv q = t.endpoint i b k :=
      (t.post.pieces_outer _ _ _ _ a).trans (congrArg (extendR _ _) he.symm)
    have hl : t.loc i b = (q.1, q.2.1) := (congrArg (fun j => (j.1, j.2.1)) hu).symm
    have hm := (hs q.1 q.2.1 _ _ b k).mpr ⟨i, hl, rfl, rfl⟩
    rw [hu, hm]
    have ho := hc.point_slot t.inject_names i b k
    rw [hl] at ho
    exact congrArg some (Prod.ext (congrArg (fun a => Fin.natAdd _ (t.lane a i))
      (congrArg Prod.fst hl.symm)) ho.symm)
  · have hu : t.pieces.equiv (t.post.unitOf D.zpos i b) =
        extendL _ _ (t.inner.point (i, b)) := t.post.pieces_inner ..
    rw [hu]
    have hm := t.unmarked hw hs (t.inner.point (i, b))
    change s (t.post.unitOf D.zpos i b).1 (t.post.unitOf D.zpos i b).2.1 _ = none at hm
    rw [hm]
    change ((S.pattern t.rows (t.post.span i b).1).inner (t.post.stub i b)).map _ = _
    rw [t.post.inner_spec D.zpos]
    exact congrArg some (Prod.ext rfl (t.post.channels_prior D.zpos i b).symm)

end Assignment
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-! # A dictionary for the short per-host descriptions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly Coloring PackRows Classical

variable {F : Type} {x y : Wire}

namespace Dimensions
variable (D : Dimensions) (S : Scheme F)

/-- Invert the local ordinal map. Outside a valid record the value
is immaterial; choose zero if no input bundle has this ordinal. -/
def lookupSlot (P : Pattern F S.d S.k S.e) (a : D.Source) (s : Fin (D.PortCount S)) (k : ℕ) : ℕ :=
  if hh : Fintype.card (Parts.Unit P D.z) ≤ D.u then
    if h : ∃ i, D.position (S := S) P a hh i = some (s, k) then
      (Parts.number P D.z hh h.choose).val else 0
  else 0

def describe (label : B S.h → B S.ℓ) (src : B S.h → D.Source) :
    PackRows.Descriptor (2 ^ S.h) (D.PortCount S) S.ℓ where
  len j := Fin.append (S.decode (label j)).innerCount (Exterior.countAt D (src j))
  label j := keys _ (label j)
  slot j := D.lookupSlot S (S.decode (label j)) (src j)

end Dimensions

namespace Assignment
variable [Field F] {D : Dimensions} {S : Scheme F} {G : Diagram F x y}
    (t : Assignment D S G) (hw : t.Fits) {src : B S.m → B S.h → D.Source}
    (hs : t.Registered hw src) (hc : Exterior.Accurate D t.loc t.lane src)

include hc in
theorem describe_len (i : B S.m) :
    (D.describe S (t.rows i).2 (src i)).len = t.inventory i := by
  funext j k
  change Fin.append (S.decode ((t.rows i).2 j)).innerCount (Exterior.countAt D (src i j)) k =
    Fin.append (t.inner.inventory i j) (t.outerCount i j) k
  induction k using Fin.addCases with
  | left k => rw [Fin.append_left, Fin.append_left]; exact (t.post.channels_count D.zpos i j k).symm
  | right k => rw [Fin.append_right, Fin.append_right]; exact hc.countAt t.inject_names i j k

include hs hc in
theorem describe_slot (i : B S.m) (j : B S.h) (s : Fin (D.PortCount S))
    (k : Fin (t.inventory i j s)) :
    (D.describe S (t.rows i).2 (src i)).slot j s k.val = (t.index hw i j ⟨s, k⟩).val := by
  let P := pattern S t.rows i j
  let e := t.pieces.locate i j
  have hh : Fintype.card (Parts.Unit P D.z) ≤ D.u := t.pieces.fits hw.room i j
  have ok (a : Parts.Unit P D.z) :
      D.position (S := S) P (src i j) hh a = some (s, k.val) ↔ e a = ⟨s, k⟩ := by
    have he := t.position_eq hw hs hc ⟨i, j, a⟩
    change D.position P (src i j) hh a = some ((e a).1, (e a).2.val) at he
    rw [he, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact Sigma.ext h₁ ((Fin.heq_ext_iff (congrArg (t.inventory i j) h₁)).mpr h₂)
    · intro h; rw [h]; exact ⟨rfl, rfl⟩
  have found : ∃ a, D.position (S := S) P (src i j) hh a = some (s, k.val) :=
    ⟨e.symm ⟨s, k⟩, (ok _).mpr (e.apply_symm_apply _)⟩
  change D.lookupSlot S P (src i j) s k.val = _
  rw [Dimensions.lookupSlot, dif_pos hh, dif_pos found, e.eq_symm_apply.mpr ((ok _).mp found.choose_spec)]
  rfl

end Assignment
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section
/-! # Dyadic row and bin capacities for a batch recipe -/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Recipe
variable {F : Type} [Field F] (P : Recipe F) (w J z R Q V d T : ℕ)
    (hQ : 0 < Q * J) (hV : 0 < V * J) (hh : Q * J ≤ P.blocks R J + 1)
    (hz : 0 < z) (hv : 2 ^ (V * J) ∣ z)

private theorem two_half (i : ℕ) (hi : 0 < i) : 2 * 2 ^ (i - 1) = 2 ^ i := by
  rw [← pow_succ', Nat.sub_add_cancel hi]

/-- One budget unit is one bit of the total incidence allowance. -/
def dimensions : Dimensions where
  h := P.blocks R J
  b := P.b ^ J
  q := 2 ^ (Q * J)
  u := 2 ^ (Q * J - 1) * P.b ^ J
  r := V * J - 1
  p := z / 2 ^ (V * J)
  K := 512 * T / (2 ^ (V * J - 1) * w) + 1
  d := d
  n := 2 ^ (P.blocks R J + 1 - Q * J)
  a := 3 * w
  e := 2 * w
  width := by rw [← mul_assoc, two_half _ hQ]
  cover := by rw [← pow_add, Nat.sub_add_cancel hh, pow_succ']
  bpos := pow_pos P.b_pos _
  qpos := Nat.two_pow_pos _
  ppos := Nat.div_pos (Nat.le_of_dvd hz hv) (by rw [← two_half _ hV]; positivity)

local notation "D" => dimensions P w J z R Q V d T hQ hV hh hz hv

theorem dimensions_z : (D).z = z := by
  change 2 * 2 ^ (V * J - 1) * (z / 2 ^ (V * J)) = z
  rw [two_half _ hV, Nat.mul_div_cancel' hv]

theorem dimensions_copies : (D).copies = P.batch R J z := by
  unfold Dimensions.copies
  rw [dimensions_z]
  rfl

theorem dimensions_rows : 2 * (D).v = 2 ^ (V * J) := two_half _ hV

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Recipe
end

/-! # Reading the exterior decisions of all bins -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Assignment
open Packing Coloring PackRows Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Dimensions} {S : Scheme F} {G : Diagram F x y}
  (t : Assignment D S G) (hw : t.Fits)

/-- Every active exterior row has an exterior channel and a
representative stack on that channel. -/
theorem owner_location {i : D.Addr} {j : Stack.Outer x y}
    (h : (t.descriptor hw).owner i = some j) :
    ∃ (r : PortRows t.inventory D.u) (s : Cell D.h), (t.layout hw).portLoc r = i ∧
      (t.loc j s).1 = r.1 ∧ r.2.1 = Fin.natAdd (2 * 2 ^ S.d) (t.lane r.1 j) := by
  obtain ⟨s, hs⟩ := ((t.descriptor hw).owner_eq i j).mp h
  let e := t.endpoint j s ⟨0, D.bpos⟩
  let r := portRow t.inventory D.u e
  have he : (t.layout hw).portLoc r = i :=
    ((t.layout hw).locate e).symm.trans ((t.placement hw j s _).1.trans hs)
  exact ⟨r, s, he, rfl, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Assignment

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Packing Coloring PackRows Assembly
open scoped Classical

variable {F X Z : Type} [Field F] {x y : Wire} {D : Dimensions} {S : Scheme F} {G : Diagram F x y}

omit [Field F] in
private theorem lane_eq (j : Fin (D.PortCount S)) (c : Fin D.d) :
    D.exteriorLane S j = some c ↔ j = Fin.natAdd (2 * 2 ^ S.d) c := by
  unfold Dimensions.exteriorLane
  split_ifs <;> simp [Fin.ext_iff] <;> omega

/-- The common bin computation supplies both exterior checks. A long
name is needed only once per channel, regardless of the stack count. -/
theorem Screen.observed (Q : Screen D S x y X) (t : Assignment D S G) (hw : t.Fits) (hc : D.CodeFits S)
    {user : D.Extras Z} {sd : B S.m → Z → Bool} {ext : B S.m → Fin D.d → D.Names → Bool}
    {rows : B S.m → B S.h → D.Source} (registered : t.Registered hw rows)
    (flags : ∀ i, user (sd i) = Exterior.program D (rows i))
    (name : ∀ j s, ext (t.loc j s).1 (t.lane (t.loc j s).1 j) = Q.names j)
    (v : X → Bool) (h : t.Observed hw hc user sd ext (v ∘ Q.tape)) : Q.Flags t hw hc v := by
  let pos := (t.layout hw).portLoc
  let bit i b := (v ∘ Q.tape) (D.userBit S i b)
  let ord (r : PortRows t.inventory D.u) := r.2.2.castLE (ports_le hw.position r.1 r.2.1)
  have get (r : PortRows t.inventory D.u) (c : Fin D.d) (he : r.2.1 = Fin.natAdd (2 * 2 ^ S.d) c) b :
      bit (pos r) b = Exterior.program D (rows r.1) c (ord r) b := by
    unfold bit pos Dimensions.userBit
    rw [h.flags, (lane_eq _ _).mpr he, Option.elim_some, flags]
  refine ⟨h.moves, h.format, h.head, ?_, ?_⟩
  · intro i
    change Exterior.flag (bit i (.inl ())) _ = _
    cases hi : (t.descriptor hw).owner i with
    | none =>
      have inactive : bit i (.inl ()) = false := by
        by_cases hp : i ∈ Set.range pos
        · obtain ⟨r, rfl⟩ := hp
          cases hl : D.exteriorLane S r.2.1 with
          | none =>
            exact (h.flags r _).trans (by rw [hl]; rfl)
          | some c =>
            have he := (lane_eq _ _).mp hl
            rw [get r c he, t.program_active hw registered r c (ord r) he rfl]
            exact congrArg Option.isSome hi
        · exact h.flags_off _ hp _
      rw [inactive]; rfl
    | some j =>
      obtain ⟨r, s, hp, hl, he⟩ := t.owner_location hw hi
      subst i
      have active : bit (pos r) (.inl ()) = true := by
        rw [get r _ he, t.program_active hw registered r _ (ord r) he rfl, hi]; rfl
      rw [active]
      apply congrArg some
      funext b
      rw [h.name, Dimensions.extNames, (lane_eq _ _).mpr he, Option.elim_some]
      simpa only [hl] using congrFun (name j s) b
  · intro i j hi q
    obtain ⟨r, _, rfl, _, he⟩ := t.owner_location hw hi
    change Exterior.decode (fun b => bit (pos r) (.inr (q, b))) = _
    simp_rw [get r _ he]
    rw [t.program_addr hw registered r _ (ord r) he rfl q hi, Exterior.decode_encode]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-!
# Terminal metadata

Apart from the long names, one short descriptor per host determines
all the data used in its bin. Its decoder can be arbitrary. The
controller that produced these bits is accounted for by the stages.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly Coloring Classical

variable {F Z : Type} {x y : Wire} {D : Dimensions} {S : Scheme F} {A : Format}

structure View (D : Dimensions) (S : Scheme F) (x y : Wire) (A : Format) (Z : Type) where
  names : Stack.Outer x y ↪ (D.Names → Bool)
  rows : S.format.pins → A.pins ⊕ Bool
  short : B S.m → Z → A.pins ⊕ Bool
  long : B S.m → Fin D.d → D.Names → A.pins ⊕ Bool
  pattern : (Z → Bool) → B S.h → B S.ℓ
  source : (Z → Bool) → B S.h → D.Source

namespace View
variable (V : View D S x y A Z)

def record (a : A.obj) (i : B S.m) : Z → Bool := Sum.elim (A.code a) id ∘ V.short i
def origins (a : A.obj) (i : B S.m) (b : Fin D.d) := Sum.elim (A.code a) id ∘ V.long i b

def code : D.Description S Z := fun t => D.describe S (V.pattern t) (V.source t)
def user : D.Extras Z := fun t => Exterior.program D (V.source t)

variable [Field F] {G : Diagram F x y}

structure Valid (t : Assignment D S G) (hw : t.Fits) (a : A.obj) : Prop where
  rows : S.format.code t.rows = Sum.elim (A.code a) id ∘ V.rows
  label : ∀ i, V.pattern (V.record a i) = (t.rows i).2
  source : t.Registered hw (V.source ∘ V.record a)
  name : ∀ j s, V.origins a (t.loc j s).1 (t.lane (t.loc j s).1 j) = V.names j

end View
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section
/-!
# Quantitative interface for encoded beat sequences

Keep the exponent charged to long global names independent of the
terminal block reserve. The exponent charged to short records may
depend on the reserve. No payload passes through the control stages.
-/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly Filter

variable {F : Type} [Field F] {x y : Wire}

def Dimensions.shortBudget (D : Dimensions) (M e J : ℕ) := M * 2 ^ D.h * 2 ^ (e * J)
def Dimensions.longBudget (D : Dimensions) (M c R J w : ℕ) := M * 2 ^ (D.h - R * J) * 2 ^ (c * J) * w

structure Transfer (G : Diagram F x y) (D : Dimensions) (M C c e R J w : ℕ) where
  start : Snapshot.{1} F (copies x D.copies) (copies y D.copies)
  stop : Snapshot.{1} F (copies x D.copies) (copies y D.copies)
  scale : ℕ
  size : ℕ
  labels : Finset (Table F)
  few : labels.card ≤ 2 ^ (w / 4)
  small : ∀ a ∈ labels, Processor.arity a ≤ w / 4
  transfer : Transforms F scale (Allowed F w ∪ (labels : Set (Table F))) start stop size
  first : start.state
  code : start.port.obj
  encoded : ∀ a b, start.encode first a b = code
  power : start.eval first = MatrixExponent.power G.eval D.copies
  cost : size + start.port.width + stop.port.width ≤
    D.shortBudget M e J + D.longBudget M c R J w
  scheme : Scheme F
  hosts : 2 ^ scheme.m * 2 ^ (R * J) ≤ M * 2 ^ D.h * 2 ^ (c * J)
  blocks : scheme.h ≤ (R + c) * J
  lanes : scheme.d ≤ c * J
  tag : scheme.ℓ ≤ 2 ^ (e * J)
  Z : Type
  [finite : Fintype Z]
  bits : Fintype.card Z ≤ 2 ^ (e * J)
  view : View D scheme x y stop.port Z
  correct : ∀ i a b, ∃ t : Assignment D scheme G,
    (t.state.X : ℝ) ≤ C * (D.copies : ℝ) * ((1 / 2 : ℝ) ^ J * M + (wd x + wd y : ℕ)) ∧
    (∀ u v, t.state.load u v ≤ (2 ^ (c * J) * D.b * D.z : ℕ)) ∧
    stop.eval i a b = t.state.diagram.eval a b ∧ ∀ hw, view.Valid t hw (stop.encode i a b)

attribute [instance] Transfer.finite

/-- Uniform controls for logarithmically many beats. -/
def Encoded (F : Type) [Field F] : Prop :=
  ∃ (P : Recipe F) (C c d : ℕ), d ≤ c ∧
    ∀ Q R V : ℕ, c + 2 ≤ Q → Q + 2 * c + 10 ≤ R → R + c + 5 ≤ V →
      ∃ e : ℕ, ∀ B : ℕ, 100 * (1 + P.b + V + e) ≤ B →
        ∀ᶠ J : ℕ in atTop,
          ∀ (w z T : ℕ) (hQ : 0 < Q * J) (hV : 0 < V * J) (hh : Q * J ≤ P.blocks (R + J) J + 1)
            (hz : 0 < z) (hv : 2 ^ (V * J) ∣ z),
          2 ^ (B * J) ≤ w → w ≤ 2 ^ (2 * B * J) →
          16 * (2 ^ (Q * J) * P.b ^ J) * z ≤ w → w ≤ 32 * (2 ^ (Q * J) * P.b ^ J) * z →
          ∀ (x y : Wire) (G : Diagram F x y) (M : ℕ), Nonempty G.V → G.Trivalent →
            Fintype.card G.V + wd x + wd y ≤ M → 2 ^ w ≤ M →
            (M : ℝ) ≤ (2 ^ w : ℕ) ^ (21 / 20 : ℝ) →
            let D := P.dimensions w J z (R + J) Q V (2 ^ (d * J)) T hQ hV hh hz hv
            Nonempty (Transfer G D M C c e R J w)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-! # Interpreting the short and long fields of terminal metadata -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.View

open Assembly Coloring PackRows Classical

variable {F Z : Type} [Field F] {x y : Wire} {D : Dimensions} {S : Scheme F} {A : Format}
    (V : View D S x y A Z) {G : Diagram F x y} (t : Assignment D S G) (hw : t.Fits)

abbrev form (A : Format) (D : Dimensions) (x y : Wire) :=
  A.pair (.wire (.pair (copies x D.copies) (copies y D.copies)))

def screen : Screen D S x y ((form A D x y).pins ⊕ D.Decisions S) where
  source i := .inl (.inr (Stack.strips D.h D.b D.z x y ((i.1, i.2.1), i.2.2)))
  tape := Sum.inr
  names := V.names

def display (hn : D.CodeFits S) (a : A.obj) :=
  D.decideRows S hn V.code V.user (V.record a) t.rows (V.origins a)
    t.inventory hw.position hw.reserve

theorem lengths {a : A.obj} (he : V.Valid t hw a) (i : B S.m) :
    (V.code (V.record a i)).len = t.inventory i := by
  rw [code, he.label]
  exact t.describe_len (t.accurate hw he.source) i

theorem flags (hn : D.CodeFits S) (a : (form A D x y).obj) (he : V.Valid t hw a.1) :
    V.screen.Flags t hw hn (Sum.elim ((form A D x y).code a) (V.display t hw hn a.1)) := by
  have hl (i) : (V.code (V.record a.1 i)).label = labels S t.rows i := by
    rw [code, he.label]
    rfl
  have hx i j u (k : Fin (t.inventory i j u)) :
      (V.code (V.record a.1 i)).slot j u k.val = (t.index hw i j ⟨u, k⟩).val := by
    rw [code, he.label]
    exact t.describe_slot hw he.source (t.accurate hw he.source) i j u k
  have ok := t.observed hw hn V.user (V.record a.1) (V.origins a.1) V.code
    (V.lengths t hw he) hl hx
  exact V.screen.observed t hw hn he.source (fun _ => rfl) he.name _ ok

theorem supplied (a : (form A D x y).obj) (b : D.Decisions S → Bool) :
    V.screen.supplied t (Sum.elim ((form A D x y).code a) b) =
      t.post.toPresentation.exterior a.2.1 a.2.2 := by
  funext i
  obtain ⟨⟨⟨⟨j, r⟩, k⟩, s⟩, rfl⟩ := (Exterior.ports t.post).surjective i
  rw [V.screen.supplied_at]
  exact (t.post.toPresentation.exterior_boundary a.2.1 a.2.2
    (Stack.strips D.h D.b D.z x y (((j, r), k), s))).symm

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.View
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail.TraceNet -/

/-!
# Initial names of exterior stacks

The trivalent input gives at most three exterior channels per host.
The first bit of a nonempty stack identifies its span injectively.
All names can therefore be installed as fixed initial data.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring Packing Classical

variable {F : Type} {x y : Wire} {a u d e m : ℕ}

private theorem channel_names (G : Diagram F x y) (hG : G.Trivalent) (host : G.V ↪ B m) (hd : 3 ≤ d) :
    ∃ f : Stack.Outer x y ↪ B m × Fin d, ∀ i, (f i).1 = host (portEnd G i) := by
  have pick (v : G.V) : Nonempty (G.Port v ↪ Fin d) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [Diagram.Port, Diagram.arity] using (hG v).trans hd
  let code (v) := (pick v).some
  let f : (Σ v, G.Port v) ↪ B m × Fin d :=
    { toFun i := (host i.1, code i.1 i.2)
      inj' := by
        rintro ⟨i, s⟩ ⟨j, t⟩ h
        obtain ⟨h, h'⟩ := Prod.mk.inj h
        have he : i = j := host.injective h
        subst j
        exact congrArg (Sigma.mk i) ((code i).injective h') }
  refine ⟨(boundaryEnd G).trans (G.portEquiv.symm.toEmbedding.trans f), fun i => ?_⟩
  change host (G.portEquiv.symm (boundaryEnd G i)).1 = _
  rw [← G.station_port, Equiv.apply_symm_apply, station_boundary]

variable [Field F] {S : Scheme F} {r : S.format.obj}
    {H : Diagram F (copies x (2 ^ a * u)) (copies y (2 ^ a * u))}

theorem initial (G : Diagram F x y) (hG : G.Trivalent) (p : S.Presentation r H)
    (host : G.V ↪ B S.m) (hu : 0 < u) (hd : 3 ≤ d)
    (name : Stack.Outer x y ↪ (Fin e → Bool))
    (h : ∀ (i : Stack.Outer x y) (s : Cell a), ∃ w : S.Span,
      S.width r w = u ∧ w.1.1 = host (portEnd G i) ∧ ∀ t,
        let v := (p.boundary (Stack.bit a u x y ((s, t), i))).val
        v.1 = w ∧ v.2.val = t.val) :
    ∃ data : Record S a d e, Tracks p name data := by
  obtain ⟨f, hf⟩ := channel_names G hG host hd
  choose w hw hg hp using h
  let w' (q : Stack.Outer x y × Cell a) := w q.1 q.2
  have hinj : Function.Injective w' := by
    rintro ⟨i, s⟩ ⟨j, t⟩ he
    let l : Fin u := ⟨0, hu⟩
    have e₁ := (hp i s l).1.trans (he.trans (hp j t l).1.symm)
    have e₂ := (hp i s l).2.trans (hp j t l).2.symm
    have eq : ((s, l), i) = ((t, l), j) := by
      apply (Stack.bit a u x y).injective
      apply p.boundary.injective
      exact Subtype.ext (Sigma.ext e₁ ((Fin.heq_ext_iff (congrArg (S.width r) e₁)).mpr e₂))
    exact Prod.ext (congrArg Prod.snd eq) (congrArg (·.1.1) eq)
  let data : Record S a d e :=
    { short := Function.extend w' (fun q => tag (f q.1).2 q.2) (fun _ _ => false)
      long := Function.curry (Function.extend f name (fun _ _ => false)) }
  refine ⟨data, fun _ i => (f i).2, fun i s => ⟨w i s, hw i s, ?_, ?_, hp i s⟩⟩
  · exact hinj.extend_apply (fun q => tag (f q.1).2 q.2) (fun _ _ => false) (i, s)
  · rw [hg, ← hf]
    exact f.injective.extend_apply name (fun _ _ => false) i

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

/-!
# Local return pointers in a subround

Use the lower half of an address bank for neighbors and the upper
half for the parent itself. An internal or absent span has no pointer.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing History BatchDescent
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
    (u : State S P a h z Δ D k B') {hle : Δ ≤ D} {Z : Scheme F}

private def encodePointer (t : Option (B S.d) × B S.h × B S.e) : B (S.d + 1) × Trail.Stub S :=
  (Trail.hop S.d t.1, t.2.1, 0, t.2.2)

def facePointer : u.Faces → Option (B (S.d + 1) × Trail.Stub S)
  | .inl j => some (encodePointer (u.predecessor j))
  | .inr _ => none

def pointerList (α : u.Assignment hle Z) (w : Site (u.G.V × Cell a) (h - a)) :
    B Z.e → Option (B (S.d + 1) × Trail.Stub S) :=
  Function.extend (α.seat w) (fun i => u.facePointer i.val) (fun _ => none)

def localPointers (α : u.Assignment hle Z) : (Format.vec Z.e (Trail.pointer S (S.d + 1))).obj :=
  Trail.point S ∘ u.pointerList α u.v

variable {u} {v : State S P a h z Δ D k B'} {n : ℕ}
  {m' d' a' e' ℓ n' l s : ℕ} {Y : Format} {M : Menu F l s ℓ}
  {unpack : Y.obj → (History.code n' e' l s ℓ).obj}

private theorem pointer_same {i : u.localFaces} {j : v.localFaces}
    (hg : u.v.1.2 = v.v.1.2) (hk : u.p.block = v.p.block)
    (he : u.faceName i.val = v.faceName j.val) : u.facePointer i.val = v.facePointer j.val := by
  rcases i with ⟨i|i, hi⟩ <;> rcases j with ⟨j|j, hj⟩
  · exact congrArg (fun t => some (encodePointer t)) (predecessor_eq hi hj he hg hk)
  · cases he
  · cases he
  · rfl

theorem Same.localPointers (same : u.Same v n) (hn : 8 ≤ n)
    (α : u.Assignment hle (Post.scheme m' d' a' e' Y M unpack))
    (β : v.Assignment hle (Post.scheme m' d' a' e' Y M unpack))
    (ha : u.Ranked α) (hb : v.Ranked β) (hg : u.v.1.2 = v.v.1.2) (hk : u.p.block = v.p.block) :
    u.localPointers α = v.localPointers β := by
  unfold State.localPointers
  apply congrArg (Trail.point S ∘ ·)
  funext r
  unfold pointerList
  by_cases hr : r ∈ Set.range (α.seat u.v)
  · obtain ⟨i, rfl⟩ := hr
    obtain ⟨j, hj, he⟩ := match_seat same hn α β ha hb i
    rw [(α.seat u.v).injective.extend_apply, he]
    refine (pointer_same hg hk hj).trans ?_
    exact ((β.seat v.v).injective.extend_apply (fun t => v.facePointer t.val) (fun _ => none) j).symm
  · have hr' : r ∉ Set.range (β.seat v.v) := by
      rintro ⟨j, hj⟩
      obtain ⟨i, _, he⟩ := match_seat same.symm hn β α hb ha j
      exact hr ⟨i, he.symm.trans hj⟩
    rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr']

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

/-! # Preserving exterior labels through an emitted subround -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State

open Coloring Packing History History.Subround BatchDescent
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
    (u : State S P a h z Δ D k B') {hle : Δ ≤ D} {Z : Scheme F}
    (α : u.Assignment hle Z) (parent : B Z.m → B S.m)

def subround : Trail.Move S Z (S.d + 1) where
  nav := Trail.subroundNav (U := Z) parent u.r
  read x := Function.extend α.vertex (u.pointerList α) (fun _ _ => none) x.1 x.2

theorem subround_at (w : Site (u.G.V × Cell a) (h - a)) :
    let v := α.vertex w
    (u.subround α parent).commands v.1 v.2.1 v.2.2 = (u.recenter w).localPointers α := by
  funext i
  change Trail.point S (Function.extend α.vertex (u.pointerList α) (fun _ _ => none) (α.vertex w) i) = _
  erw [α.vertex.injective.extend_apply]
  have he : u.facePointer = (u.recenter w).facePointer := by funext j; cases j <;> rfl
  unfold pointerList
  erw [he]
  rfl

theorem subround_vacant (v : Z.Vtx) (hv : v ∉ Set.range α.vertex) :
    (u.subround α parent).commands v.1 v.2.1 v.2.2 = fun _ => Trail.point S none := by
  funext i
  change Trail.point S (Function.extend α.vertex (u.pointerList α) (fun _ _ => none) v i) = _
  erw [Function.extend_apply' _ _ _ hv]

private theorem read_span (j : u.Faces) :
    (u.subround α parent).read (α.span j) = u.facePointer j := by
  let w := whereAt u.g u.m P u.H.units u.i u.p.toPresentation j
  change Function.extend α.vertex (u.pointerList α) (fun _ _ => none) (α.vertex w) (α.seat w ⟨j, rfl⟩) = _
  erw [α.vertex.injective.extend_apply, pointerList, (α.seat w).injective.extend_apply]

private theorem read_live {t : Z.Span} (ht : ((u.subround α parent).read t).isSome) :
    ∃ j : u.p.toPresentation.BorderSpan, α.span (.inl j) = t := by
  obtain ⟨v, r⟩ := t
  change (Function.extend α.vertex (u.pointerList α) (fun _ _ => none) v r).isSome = true at ht
  by_cases hv : v ∈ Set.range α.vertex
  swap
  · erw [Function.extend_apply' _ _ _ hv] at ht
    cases ht
  obtain ⟨w, rfl⟩ := hv
  erw [α.vertex.injective.extend_apply, pointerList] at ht
  by_cases hr : r ∈ Set.range (α.seat w)
  swap
  · erw [Function.extend_apply' _ _ _ hr] at ht
    cases ht
  obtain ⟨j, rfl⟩ := hr
  erw [(α.seat w).injective.extend_apply] at ht
  obtain ⟨j|j, hj⟩ := j
  · exact ⟨j, Prod.ext (congrArg α.vertex hj) (α.slot_eq w ⟨.inl j, hj⟩)⟩
  · cases ht

private theorem recover_host (w : u.G.V × Cell a) (b : Cell (h - a)) :
    let v := (u.g.route u.m u.col w b).1
    (u.q.reverse v w).elim (u.p.host v.1) (u.r (u.p.host v.1)).1 = u.p.host w.1 := by
  intro v
  have he : u.q.recover v (u.q.reverse v w) = w := u.q.recover_reverse u.g u.m u.col w b
  by_cases hv : v = w
  · have hh : u.q.reverse v w = none := if_pos hv
    rw [hh, Option.elim_none, hv]
  · have hh : u.q.reverse v w = some (u.q.slot v w) := if_neg hv
    rw [hh, Option.elim_some]
    rw [hh] at he
    let i := u.q.slot v w
    change (u.p.nav v.1 i, v.2) = w at he
    unfold Scheme.Posting.nav at he
    split at he
    · rename_i ht
      exact ht.choose_spec.symm.trans (congrArg (fun p => u.p.host p.1) he)
    · exact (hv he).elim

private theorem previous_span (hp : ∀ w, parent (α.vertex w).1 = u.p.host w.1.1)
    (j : u.p.toPresentation.BorderSpan) :
    (u.subround α parent).previous (α.span (.inl j)) = some (u.p.vertex j.val.1, j.val.2) := by
  erw [Trail.Move.previous, u.read_span α parent (.inl j)]
  let b := u.H.units.place j.val.1
  let w := u.g.route u.m u.col b.1 b.2
  let old := u.p.vertex j.val.1
  change some ((Trail.subroundNav (U := Z) parent u.r (α.vertex w).1
    (Trail.hop S.d (u.q.reverse w.1 b.1)), old.2.1, 0), j.val.2) = _
  erw [Trail.nav_hop, hp w, u.recover_host b.1 b.2]
  unfold old
  rw [u.p.vertex_eq]
  rfl

private theorem boundary_val {x y : Wire} {G : Diagram F x y} {S : Scheme F}
    {r : S.format.obj} (p : S.Presentation r G) (i : slots x ⊕ slots y) :
    (p.boundary i).val = p.toSeating.ends (boundaryEnd G i) := by cases i <;> rfl

theorem subround_agrees (hp : ∀ w, parent (α.vertex w).1 = u.p.host w.1.1)
    {out : Z.format.obj} (l : α.Lengths out) (ha : α.Agrees l u.hz) :
    (u.subround α parent).Agrees u.p.toPresentation (α.presentation l u.hz ha) := by
  let p := u.p.toPresentation
  have eq (j : p.BorderBit) :
      ((α.presentation l u.hz ha).boundary (p.exteriorBits j)).val =
        ⟨α.span (.inl j.1), j.2.cast (l.used (.inl j.1)).symm⟩ := by
    rw [boundary_val]
    exact α.exposed_pin l u.hz ha j
  constructor
  · intro i
    obtain ⟨j, rfl⟩ := p.exteriorBits.surjective i
    rw [eq, boundary_val, p.border_pin]
    exact ⟨u.previous_span α parent hp _, l.used (.inl j.1), rfl⟩
  · intro w hw
    obtain ⟨j, rfl⟩ := u.read_live α parent hw
    let t : p.BorderBit := ⟨j, ⟨0, j.property.1⟩⟩
    exact ⟨p.exteriorBits t, congrArg Sigma.fst (eq t)⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

/-! # Assigning tracked spans to ordered finest bundles -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring Packing Classical

variable {F : Type} [Field F] {x y : Wire} {D : Dimensions} {S : Scheme F}
  {r : S.format.obj} {a K : ℕ} {G : Diagram F x y}
  {Q : HostNet F (Stack.fringe (copies x D.copies) (copies y D.copies)) a D.z}
  {p : S.Posting r Q} {name : Stack.Outer x y ↪ (Fin D.e → Bool)}
  {rec : Record S D.h D.d D.e} {lane : B S.m → Stack.Outer x y → Fin D.d}

theorem Marked.strips (h : Marked p.toPresentation name rec lane) : Strips (Exterior.ports p) := by
  rintro ⟨⟨i, s⟩, j⟩
  obtain ⟨q, _, _, _, hq⟩ := h i s
  exact ⟨q, j.val, fun t => hq (finProdFinEquiv (j, t))⟩

theorem Marked.long_at (h : Marked p.toPresentation name rec lane)
    (L : Stack.Holders G Q K) (i : Stack.Outer x y) (s : Cell D.h) :
    let H := p.host (L.core i s)
    rec.long H (lane H i) = name i := by
  obtain ⟨q, _, _, he, hq⟩ := h i s
  let j : Fin D.b := ⟨0, D.bpos⟩
  let t : Fin D.z := ⟨0, D.zpos⟩
  have ht : (Exterior.ports p (((i, s), j), t)).val.1 = q := (hq (finProdFinEquiv (j, t))).1
  have hu := Exterior.ports_at p L i s j t
  rw [ht] at hu
  rw [hu] at he
  exact he

theorem Marked.separate (h : Marked p.toPresentation name rec lane)
    (L : Stack.Holders G Q K) (i j : Stack.Outer x y) (s t : Cell D.h)
    (hs : L.core i s = L.core j t)
    (ht : lane (p.host (L.core i s)) i = lane (p.host (L.core j t)) j) : i = j := by
  apply name.injective
  simpa only [ht, hs] using ((h.long_at L i s).symm.trans (by rw [ht, hs]; exact h.long_at L j t))

def Marked.assign (h : Marked p.toPresentation name rec lane)
    (L : Stack.Holders G Q K) (hc : ∀ i, (Finset.univ.image (L.core i)).card * D.q ≤ 2 ^ D.h) :
    Assignment D S G :=
  ⟨a, Q, r, p, K, L, lane, h.separate L, hc, h.strips⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

/-! # Capacity from the bound on distinct origins at a core station -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring Packing Classical Finset

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {r : S.format.obj}
  {h u a z K k : ℕ} {G : Diagram F x y}
  {Q : HostNet F (Stack.fringe (copies x (2 ^ h * u)) (copies y (2 ^ h * u))) a z}
  (p : S.Posting r Q) (L : Stack.Holders G Q K)

theorem owners (i : Stack.Outer x y) (s : Cell h) (t : Fin u) :
    (p.toPresentation.boundary (Stack.bit h u x y ((s, t), i))).val.1.1.1 = p.host (L.core i s) := by
  rw [Exterior.boundary_owner, p.vertex_eq, L.tip]

include L in
/-- Count origins across all blocks of one host, including the empty
hosts reserved by the controller. -/
theorem origins_bound (hu : 0 < u) (hg : G.Trivalent)
    (tk : (Stack.start G h u).Tracks Q k) (v : B S.m) :
    (origins p.toPresentation v).card ≤ 3 * k := by
  by_cases hv : ∃ w, p.host w = v
  · obtain ⟨w, rfl⟩ := hv
    apply le_trans _ (L.origins hg hu tk w)
    apply card_le_card
    intro j hj
    obtain ⟨_, s, t, ht⟩ := mem_filter.mp hj
    rw [owners p L] at ht
    exact mem_filter.mpr ⟨mem_univ _, s, p.host.injective ht⟩
  · suffices origins p.toPresentation v = ∅ by rw [this, card_empty]; omega
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨_, s, t, ht⟩ := mem_filter.mp hj
    rw [owners p L] at ht
    exact hv ⟨_, ht⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

/-! # Reading an exterior stack from the short fields of its host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail

open Assembly Coloring Classical
variable {F : Type} [Field F] {D : Dimensions} {S : Scheme F} {x y : Wire}
  {G : Diagram F x y} (t : Assignment D S G) (hw : t.Fits)

private def unitAt (a : Stack.Outer x y) (s : Packing.Cell D.h) (b : Fin D.b) :=
  t.pieces.equiv.symm (t.endpoint a s b)

private theorem unitAt_pin (a : Stack.Outer x y) (s : Packing.Cell D.h) (b : Fin D.b) (k : Fin D.z) :
    (Exterior.ports t.post (((a, s), b), k)).val = join S t.rows D.z t.pieces.uniform (unitAt t a s b, k) := by
  apply t.pieces.slots.injective
  rw [t.end_bit]
  unfold Pieces.slots
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map, unitAt,
    Equiv.apply_symm_apply]

private theorem unitAt_loc (a : Stack.Outer x y) (s : Packing.Cell D.h) (b : Fin D.b) :
    let j := unitAt t a s b
    (j.1, j.2.1) = t.loc a s := by
  have h := Exterior.ports_at t.post t.holders a s b ⟨0, D.zpos⟩
  rw [unitAt_pin] at h
  exact congrArg (fun k => (k.1, k.2.1)) h

private theorem unitAt_surj (q : units S t.rows D.z) (he : S.peer t.rows (unitSpan q) = none) :
    ∃ j s b, unitAt t j s b = q := by
  obtain ⟨⟨⟨⟨j, s⟩, b⟩, k⟩, h⟩ :=
    (Exterior.ports t.post).surjective (toOuter t.pieces.uniform ⟨q, he⟩ ⟨0, D.zpos⟩)
  have hh := congrArg Subtype.val h
  rw [unitAt_pin] at hh
  exact ⟨j, s, b, congrArg Prod.fst ((join S t.rows D.z t.pieces.uniform).injective hh)⟩

variable (name : Stack.Outer x y ↪ (D.Names → Bool)) (data : Record S D.h D.d D.e)
  (ht : Marked t.post.toPresentation name data t.lane)

include ht in
private theorem unitAt_mark (a : Stack.Outer x y) (s : Packing.Cell D.h) (b : Fin D.b) :
    let q := unitAt t a s b
    S.peer t.rows (unitSpan q) = none ∧
      data.short (unitSpan q) = tag (t.lane q.1 a) s ∧ q.2.2.2.val = b.val ∧
      data.long q.1 (t.lane q.1 a) = name a := by
  intro q
  obtain ⟨v, _, hs, he, hv⟩ := ht a s
  let z : Fin D.z := ⟨0, D.zpos⟩
  let u := Exterior.ports t.post (((a, s), b), z)
  have hp : u.val = join S t.rows D.z t.pieces.uniform (q, z) := unitAt_pin t a s b z
  have hv' : u.val.1 = v ∧ u.val.2.val = z.val + D.z * b.val := hv (finProdFinEquiv (b, z))
  have hu := u.property
  rw [hp] at hv' hu
  change unitSpan q = v ∧ z.val + D.z * q.2.2.2.val = z.val + D.z * b.val at hv'
  rw [← hv'.1] at hs he
  exact ⟨hu, hs, Nat.eq_of_mul_eq_mul_left D.zpos (Nat.add_left_cancel hv'.2), he⟩

variable (D S)

abbrev Meta (S : Scheme F) (h d : ℕ) :=
  (B S.h × slots (word S.ℓ)) ⊕ (Stub S × Short h d)

omit [Field F] in
theorem card_meta (h d : ℕ) :
    Fintype.card (Meta S h d) = 2 ^ S.h * (S.ℓ + 2 ^ (S.k + S.e) * (d + h)) := by
  simp only [Meta, Stub, Short, B, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    card_slots, wd_word, pow_add]
  ring

private def readLabel (z : Meta S D.h D.d → Bool) (j : B S.h) : B S.ℓ :=
  Control.decode _ (fun k => z (.inl (j, k)))

/-- A local number encodes a stack only at an exterior span. -/
private def Found (z : Meta S D.h D.d → Bool) (j : B S.h) (k : Fin D.u) (v : D.Label) : Prop :=
  let P := S.decode (readLabel D S z j)
  ∃ (h : Fintype.card (Parts.Unit P D.z) ≤ D.u) (q : Parts.Unit P D.z),
    Parts.number P D.z h q = k ∧ P.peer q.1.1 q.1.2 = none ∧
      (fun a => z (.inr ((j, q.1), a))) = tag v.1 v.2.1 ∧ q.2.val = v.2.2.val

private def readSource (z : Meta S D.h D.d → Bool) (j : B S.h) : D.Source :=
  fun k => if h : ∃ v, Found D S z j k v then some h.choose else none

omit [Field F] in
private theorem found_iff (z : Meta S D.h D.d → Bool) (j : B S.h) (k : Fin D.u) (v : D.Label) :
    readSource D S z j k = some v ↔ Found D S z j k v := by
  unfold readSource
  split
  · rename_i h
    rw [Option.some.injEq]
    refine ⟨fun hv => hv ▸ h.choose_spec, fun hv => ?_⟩
    obtain ⟨h₁, q, hq, _, ht, he⟩ := h.choose_spec
    obtain ⟨h₂, q', hq', _, ht', he'⟩ := hv
    have := (Parts.number _ _ h₁).injective (hq'.trans hq.symm)
    subst q'
    obtain ⟨hc, hs⟩ := tag_injective (ht.symm.trans ht')
    exact Prod.ext hc (Prod.ext hs (Fin.ext (he.symm.trans he')))
  · rename_i h
    exact iff_of_false (by simp) (fun hv => h ⟨v, hv⟩)

def view (name : Stack.Outer x y ↪ (D.Names → Bool)) :
    View D S x y (S.format.pair (format S D.h D.d D.e)) (Meta S D.h D.d) where
  names := name
  rows := fun j => .inl (.inl j)
  short := fun i => Sum.elim (fun q => .inl (.inl (i, .inr q)))
    (fun q => .inl (.inr (.inl (locate i q.1, q.2))))
  long := fun i c j => .inl (.inr (.inr (i, c, j)))
  pattern := readLabel D S
  source := readSource D S

variable {D S}

private theorem readLabel_eq (i : B S.m) (j : B S.h) :
    readLabel D S ((view D S name).record (t.rows, data) i) j = (t.rows i).2 j :=
  (Control.decode S.ℓ).apply_symm_apply ((t.rows i).2 j)

private theorem found_data (i : B S.m) (j : B S.h) (k : Fin D.u) (v : D.Label) :
    Found D S ((view D S name).record (t.rows, data) i) j k v ↔
      ∃ q : units S t.rows D.z,
        (q.1, q.2.1) = (i, j) ∧ t.coordinate hw (t.pieces.equiv q) = k ∧
        S.peer t.rows (unitSpan q) = none ∧ data.short (unitSpan q) = tag v.1 v.2.1 ∧
        q.2.2.2.val = v.2.2.val := by
  unfold Found
  rw [readLabel_eq t name data]
  constructor
  · rintro ⟨h, q, hk, he, hz, hb⟩
    refine ⟨⟨i, j, q⟩, rfl, (t.coordinate_equiv hw _).trans hk, ?_, hz, hb⟩
    simp only [Scheme.peer, Scheme.pattern, unitSpan, he, Option.map_none]
  · rintro ⟨⟨u, a, q⟩, hl, hk, he, hz, hb⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
    refine ⟨t.pieces.fits hw.room _ _, q, (t.coordinate_equiv hw _).symm.trans hk, ?_, hz, hb⟩
    simpa only [Scheme.peer, Scheme.pattern, unitSpan, Option.map_eq_none_iff] using he

include ht in
theorem view_valid : (view D S name).Valid t hw (t.rows, data) := by
  refine ⟨rfl, fun i => funext (readLabel_eq t name data i), ?_, ?_⟩
  · intro i j k c s b
    change readSource D S _ j k = some (c, s, b) ↔ _
    rw [found_iff, found_data t hw name data]
    constructor
    · rintro ⟨q, hl, hk, hp, hz, hb⟩
      obtain ⟨a, s', b', rfl⟩ := unitAt_surj t q hp
      obtain ⟨_, hz', hb', _⟩ := unitAt_mark t name data ht a s' b'
      obtain ⟨hc, rfl⟩ := tag_injective (hz'.symm.trans hz)
      have := Fin.ext (hb'.symm.trans hb)
      subst b'
      refine ⟨a, (unitAt_loc t a _ _).symm.trans hl, ?_, ?_⟩
      · exact (congrArg (fun q => t.lane q.1 a) hl.symm).trans hc
      · simpa only [unitAt, Equiv.apply_symm_apply] using hk
    · rintro ⟨a, hl, hc, hk⟩
      have he := (unitAt_loc t a s b).trans hl
      obtain ⟨hp, hz, hb, _⟩ := unitAt_mark t name data ht a s b
      refine ⟨unitAt t a s b, he, ?_, hp, ?_, hb⟩
      · simpa only [unitAt, Equiv.apply_symm_apply] using hk
      · exact hz.trans (congrArg (fun c => tag c s) ((congrArg (fun q => t.lane q.1 a) he).trans hc))
  · intro a s
    let b : Fin D.b := ⟨0, D.bpos⟩
    have h := (unitAt_mark t name data ht a s b).2.2.2
    have he := congrArg Prod.fst (unitAt_loc t a s b)
    change data.long (t.loc a s).1 (t.lane (t.loc a s).1 a) = name a
    rw [← he]
    exact h

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

/-! # Exterior predecessor commands on canonical child addresses -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing History State.Board BatchDescent
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a : ℕ)

def parent (x : B (D.size a)) := (Match.rowIndex D.scheme.m (D.scheme.h - a + 1) x).1

abbrev Pointers (e : ℕ) := Format.vec 0 (.vec e (Trail.pointer D.scheme (D.scheme.d + 1)))

namespace Branch
variable {D a} {P : Gadget F} {ha : a ≤ D.scheme.h}
    {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ} {hu : 0 < P.b * z} {hz : 0 < z} {e : ℕ}
    (t : D.Branch P a ha b k cost Δ C z σ hu)
    (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (hc : Δ ≤ C)
    (M : Book D.scheme P z hz) (room : (t.state hb).Room e) (cap : ℕ)

abbrev move := (t.state hb).subround (t.assign hb hc M room cap) (D.parent a)

theorem move_agrees (h : t.Ready hb hc M room cap) :
    (t.move hb hc M room cap).Agrees t.p.post.toPresentation h.posting.toPresentation := by
  refine (t.state hb).subround_agrees _ _ ?_ h.emitted.lengths h.agrees
  intro w
  change D.parent a (Child.host t.p.post.host (D.scheme.h - a) (w.1.1, w.2)) = _
  rw [parent, Child.host_parts]
  rfl

theorem commands_vacant (i : B (D.size a)) (j : B a) (hi : D.childLive a t.r i = false) :
    (t.move hb hc M room cap).commands i j = fun _ _ => Trail.point D.scheme none := by
  funext l
  have hz' : l = 0 := Fin.eq_zero _
  subst l
  have hv := (t.board hb).live_at M room cap hc (t.s.canonical_live hb t.i t.v) i j
  exact (t.state hb).subround_vacant (t.assign hb hc M room cap) (D.parent a) (i, j, 0)
    (fun h => Bool.noConfusion (hi.symm.trans (hv.mpr h)))

variable {t hb hc M cap} {s : D.Branch P a ha b k cost Δ C z σ hu}
    {rs : (s.state hb).Room e} {rt : (t.state hb).Room e}

theorem commands_eq (hs : s.Ready hb hc M rs cap) (ht : t.Ready hb hc M rt cap)
    {v : Site (s.G.V × Cell a) (D.scheme.h - a)} {w : Site (t.G.V × Cell a) (D.scheme.h - a)}
    (he : ((s.board hb).recenter v).look = ((t.board hb).recenter w).look) :
    (s.move hb hc M rs cap).commands (Child.host s.p.post.host _ (v.1.1, v.2)) (cellIndex a v.1.2) =
    (t.move hb hc M rt cap).commands (Child.host t.p.post.host _ (w.1.1, w.2)) (cellIndex a w.1.2) := by
  funext l
  have hz' : l = 0 := Fin.eq_zero _
  subst l
  have block : s.p.post.block = t.p.post.block := by
    ext i : 1
    exact (s.p.block i).trans (t.p.block i).symm
  have h := (agrees he).1.localPointers (le_refl 8) (s.assign hb hc M rs cap)
    (t.assign hb hc M rt cap) hs.ranked ht.ranked (agrees he).2 block
  exact ((s.state hb).subround_at _ (D.parent a) v).trans
    (h.trans ((t.state hb).subround_at _ (D.parent a) w).symm)

end Branch
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! # Simultaneous output of history labels and exterior predecessor commands -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing History Window BatchDescent
open scoped Classical

variable {F : Type} [Field F] (D : Template F) {P : Gadget F} {a : ℕ} {ha : a ≤ D.scheme.h}
    {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ} {hu : 0 < P.b * z} {hz : 0 < z} {e : ℕ}
    (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (hc : Δ ≤ C)
    (M : Book D.scheme P z hz) (cap : ℕ) (K : Meter) {I : Type*}
    (t : I → D.Branch P a ha b k cost Δ C z σ hu)
    (room : ∀ i, ((t i).state hb).Room e)

local notation "Y" => D.after a Δ C M e cap K
local notation "W" => D.Pointers e

theorem trace_net (ready : ∀ i, (t i).Ready hb hc M (room i) cap) :
    ∃ table : Table F, wd table.1 + wd table.2.1 = D.issueWidth a b Δ C M e cap K W ∧
      ∀ {u v N l : ℕ} {L : Set (Table F)},
      3 ≤ u → table ∈ L → D.issueWidth a b Δ C M e cap K W ≤ u →
      Access F u L (D.scheme.m + D.scheme.d) v N → 2 ^ a * (Walks 8 D.scheme.d (D.WithCount a b)).width ≤ v →
      D.size a ≤ l → 2 ^ (Tile.radius D.scheme.d + ((D.scheme.h - a) + 1)) ≤ l → 2 ^ (D.degree a Δ C) ≤ l →
      Computes F u L (D.Headed a b Δ C) ((Y).format.pair (Trail.controls D.scheme (Y).scheme (D.scheme.d + 1)))
        (fun i => (t i).head hb)
        (fun i => ((t i).output hb hc M (room i) cap K, ((t i).move hb hc M (room i) cap).commands))
        (fun _ => 1) (D.issueCost a b Δ C M e cap K W v N l) :=
  D.issue_net hb M cap K W hc t room ready (fun i => ((t i).move hb hc M (room i) cap).commands)
    (fun _ _ => Trail.point D.scheme none)
    (fun i j _ _ he => Branch.commands_eq (ready i) (ready j) he)
    (fun i => (t i).commands_vacant hb hc M (room i) cap)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.BatchDescent.Sweep -/

/-!
# Moving a block prefix into the host coordinate

The table labels stay unchanged. Each neighbor address acquires the
same prefix as the current host, independently of the label data.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Regroup
open Assembly Coloring Packing

variable {F : Type}

abbrev target (S : Scheme F) (k : ℕ) : Scheme F := { S with m := S.m + k, h := S.h - k }

variable {S : Scheme F} (k : ℕ) (hk : k ≤ S.h)

def blocks : B S.h ≃ B k × B (S.h - k) :=
  (cellIndex _).symm.trans ((splitCell k hk).trans ((cellIndex _).prodCongr (cellIndex _)))

def room : S.Vtx ≃ (target S k).Vtx where
  toFun v := ((Match.rowIndex S.m k).symm (v.1, (blocks k hk v.2.1).1),
    (blocks k hk v.2.1).2, v.2.2)
  invFun v := ((Match.rowIndex S.m k v.1).1,
    (blocks k hk).symm ((Match.rowIndex S.m k v.1).2, v.2.1), v.2.2)
  left_inv v := by simp
  right_inv v := by simp

def span : S.Span ≃ (target S k).Span := (room k hk).prodCongr (.refl _)

def rows (r : S.format.obj) : (target S k).format.obj := fun i =>
  let a := Match.rowIndex S.m k i
  (fun j => (Match.rowIndex S.m k).symm ((r a.1).1 j, a.2),
   fun j => (r a.1).2 ((blocks k hk).symm (a.2, j)))

def trail {h d e : ℕ} (data : Trail.Record S h d e) : Trail.Record (target S k) h d e where
  short := data.short ∘ (span k hk).symm
  long := fun i => data.long (Match.rowIndex S.m k i).1

variable (r : S.format.obj)

theorem pattern (v : S.Vtx) :
    (target S k).pattern (rows k hk r) (room k hk v) = S.pattern r v := by
  simp [Scheme.pattern, rows, room, target]

theorem width (q : S.Span) :
    (target S k).width (rows k hk r) (span k hk q) = S.width r q := by
  exact congrArg (fun t => t.width q.1.2.2 q.2) (pattern k hk r q.1)

theorem direction (q : S.Span) :
    (target S k).direction (rows k hk r) (span k hk q) = S.direction r q := by
  exact congrArg (fun t => t.direction q.1.2.2 q.2) (pattern k hk r q.1)

theorem peer (q : S.Span) :
    (target S k).peer (rows k hk r) (span k hk q) = (S.peer r q).map (span k hk) := by
  unfold Scheme.peer
  change (((target S k).pattern (rows k hk r) (room k hk q.1)).peer q.1.2.2 q.2).map _ = _
  rw [pattern, Option.map_map]
  congr 1
  funext x
  simp [span, room, rows]

theorem proper (hp : S.Proper r) : (target S k).Proper (rows k hk r) := by
  intro a b h
  obtain ⟨q, rfl⟩ := (span k hk).surjective a
  obtain ⟨w, rfl⟩ := (span k hk).surjective b
  rw [peer, Option.map_eq_some_iff] at h
  obtain ⟨t, ht, he⟩ := h
  have := (span k hk).injective he
  subst t
  obtain ⟨hw, hl, hd⟩ := hp _ _ ht
  rw [peer, hw, width, width, direction, direction]
  exact ⟨rfl, hl, hd⟩

private abbrev Pins {d l e : ℕ} (P : Pattern F d l e) (j : B l) :=
  Σ t, Fin (P.width j t)

private def pins {d l e : ℕ} {P Q : Pattern F d l e} (he : Q = P) (j : B l) :
    Pins P j ≃ Pins Q j :=
  Equiv.sigmaCongrRight fun t => finCongr (congrArg (fun a => a.width j t) he.symm)

private theorem value {d l e : ℕ} {P Q : Pattern F d l e} (he : Q = P) (j : B l)
    (t : Pins Q j → Bool) :
    Q.value j (fun s i => t ⟨s, i⟩) = P.value j (fun s i => t (pins he j ⟨s, i⟩)) := by
  cases he
  rfl

private def ports (v : S.Vtx) :
    S.LocalPin r v ≃ (target S k).LocalPin (rows k hk r) (room k hk v) :=
  pins (pattern k hk r v) v.2.2

private theorem table (v : S.Vtx)
    (t : (target S k).LocalPin (rows k hk r) (room k hk v) → Bool) :
    (target S k).table (rows k hk r) (room k hk v) t = S.table r v (t ∘ ports k hk r v) :=
  value (pattern k hk r v) v.2.2 t

variable {r} [Field F] {x y : Wire} {G : Diagram F x y}

def seat (p : S.Seating r G) : (target S k).Seating (rows k hk r) G where
  vertex := p.vertex.trans (room k hk).toEmbedding
  pin v := (p.pin v).trans (ports k hk r _)
  cover := by
    rintro ⟨q, i⟩
    obtain ⟨a, rfl⟩ := (span k hk).surjective q
    obtain ⟨v, hv⟩ := p.cover ⟨a, finCongr (width k hk r a) i⟩
    exact ⟨v, congrArg (room k hk) hv⟩
  sample v t := (table k hk r _ t).trans (p.sample v _)
  vacant := by
    intro v hv t
    obtain ⟨z, rfl⟩ := (room k hk).surjective v
    rw [table]
    apply p.vacant
    rintro ⟨i, rfl⟩
    exact hv ⟨i, rfl⟩

theorem seat_ends (p : S.Seating r G) (z : G.End) :
    ((seat k hk p).ends z).1 = span k hk (p.ends z).1 ∧
      ((seat k hk p).ends z).2.val = (p.ends z).2.val := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.portEquiv.surjective z
  rw [Scheme.Seating.ends_at, Scheme.Seating.ends_at]
  exact ⟨rfl, rfl⟩

def presentation (p : S.Presentation r G) : (target S k).Presentation (rows k hk r) G where
  toSeating := seat k hk p.toSeating
  proper := proper k hk r p.proper
  internal i := by
    obtain ⟨h, hi⟩ := p.internal i
    obtain ⟨hl, he⟩ := seat_ends k hk p.toSeating (.inl (.inr i))
    obtain ⟨hr, hf⟩ := seat_ends k hk p.toSeating (.inr (.inr i))
    exact ⟨by rw [hl, hr, peer, h]; rfl, he.trans (hi.trans hf.symm)⟩
  input i := by rw [(seat_ends k hk p.toSeating _).1, peer, p.input]; rfl
  output i := by rw [(seat_ends k hk p.toSeating _).1, peer, p.output]; rfl

theorem outer (p : S.Presentation r G) (z : slots x ⊕ slots y) :
    ((presentation k hk p).boundary z).val.1 = span k hk (p.boundary z).val.1 ∧
      ((presentation k hk p).boundary z).val.2.val = (p.boundary z).val.2.val := by
  cases z with
  | inl i => exact seat_ends k hk p.toSeating (.inl (.inl i))
  | inr i => exact seat_ends k hk p.toSeating (.inr (.inl i))

section
variable {T : Type} {L : Fringe x y T} {u : ℕ} {Q : HostNet F L S.h u}
    (p : S.Posting r Q) (hb : p.block = (cellIndex S.h).toEmbedding)

def host : (Q.regroup k hk).V ↪ B (S.m + k) :=
  (p.host.prodMap (cellIndex k).toEmbedding).trans (Match.rowIndex S.m k).symm.toEmbedding

include hb in
private theorem place (v : Q.V) (c : Cell S.h) :
    room k hk (p.host v, p.block c, 0) =
      (host k hk p (v, ancestor hk c), cellIndex _ (suffix k c), 0) := by
  rw [hb]
  simp [room, blocks, host, splitCell]
  rfl

include hb in
private theorem spanAt (i : Q.E) (t : Bool) :
    (target S k).spanAt (Q.regroup k hk) (host k hk p) (cellIndex _).toEmbedding p.stub i t =
      span k hk (p.span i t) := by
  cases t <;> exact Prod.ext (place k hk p hb _ _).symm rfl

def post : (target S k).Posting (rows k hk r) (Q.regroup k hk) where
  toPresentation := presentation k hk p.toPresentation
  host := host k hk p
  block := (cellIndex _).toEmbedding
  stub := p.stub
  index i j := p.index i.1 j.1
  vertex_eq v := by
    change room k hk (p.vertex v) = _
    rw [p.vertex_eq v]
    exact place k hk p hb _ _
  ordered i t j := by
    obtain ⟨hs, he⟩ := seat_ends k hk p.toSeating (Scheme.endBit Q i t j)
    obtain ⟨hp, hj⟩ := p.ordered i t j
    exact ⟨hs.trans ((congrArg (span k hk) hp).trans (spanAt k hk p hb i t).symm), he.trans hj⟩
  length i t := by rw [spanAt k hk p hb i t, width]; exact p.length i t
  dir i t := by rw [spanAt k hk p hb i t, direction]; exact p.dir i t
  link i t := by
    rw [spanAt k hk p hb i t]
    change ((target S k).pattern (rows k hk r) (room k hk (p.span i t).1)).peer
      (p.span i t).1.2.2 (p.span i t).2 = _
    rw [pattern]
    cases t
    · exact p.link i false
    · exact p.link i true

end

variable {h u d e : ℕ} {T : Type} {L : Fringe (copies x (2 ^ h * u)) (copies y (2 ^ h * u)) T}
    {z : ℕ} {Q : HostNet F L S.h z} (p : S.Posting r Q)
    (hb : p.block = (cellIndex S.h).toEmbedding)
    {name : Stack.Outer x y ↪ (Fin e → Bool)} {data : Trail.Record S h d e}

theorem marked {lane : B S.m → Stack.Outer x y → Fin d}
    (hp : Trail.Marked p.toPresentation name data lane) :
    Trail.Marked (post k hk p hb).toPresentation name (trail k hk data)
      (fun j => lane (Match.rowIndex S.m k j).1) := by
  intro i c
  obtain ⟨a, hw, hs, hl, he⟩ := hp i c
  have host_eq : (Match.rowIndex S.m k (span k hk a).1.1).1 = a.1.1 := by simp [span, room]
  refine ⟨span k hk a, (width k hk r a).trans hw, ?_, ?_, fun t => ?_⟩
  · simpa only [trail, Function.comp_apply, Equiv.symm_apply_apply, host_eq] using hs
  · simpa only [trail, host_eq] using hl
  · obtain ⟨h₁, h₂⟩ := outer k hk p.toPresentation (Stack.bit h u x y ((c, t), i))
    exact ⟨h₁.trans (congrArg (span k hk) (he t).1), h₂.trans (he t).2⟩

theorem tracks (hp : Trail.Tracks p.toPresentation name data) :
    Trail.Tracks (post k hk p hb).toPresentation name (trail k hk data) :=
  ⟨_, marked k hk p hb hp.choose_spec⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Regroup
end

/-! # The cost of transferring labels when blocks are regrouped -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Regroup
open Assembly Coloring Packing

variable {F : Type} {S : Scheme F} (k : ℕ) (hk : k ≤ S.h) (h d e : ℕ)

abbrev tape (S : Scheme F) (h d e : ℕ) := S.format.pair (Trail.format S h d e)

def repack (x : (tape S h d e).obj) : (tape (target S k) h d e).obj :=
  (rows k hk x.1, trail k hk x.2)

local notation "A" => tape S h d e
local notation "D" => tape (target S k) h d e

private theorem wiring (q : (D).pins) :
    (∃ p : (A).pins, ∀ x, (D).code (repack k hk h d e x) q = (A).code x p) ∨
    (∃ b, ∀ x, (D).code (repack k hk h d e x) q = b) := by
  rcases q with ⟨i, ⟨j, l⟩ | ⟨j, l⟩⟩ | (⟨v, t⟩ | ⟨i, j, t⟩)
  · obtain ⟨s | s, hs⟩ := Match.append_pin S.m k l
    · left
      exact ⟨.inl ((Match.rowIndex S.m k i).1, .inl (j, s)), fun x => hs _ _⟩
    · right
      exact ⟨(Format.addr k).code (Match.rowIndex S.m k i).2 s, fun x => hs _ _⟩
  · left
    let a := Match.rowIndex S.m k i
    exact ⟨.inl (a.1, .inr ((blocks k hk).symm (a.2, j), l)), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inl ((span k hk).symm v, t)), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr ((Match.rowIndex S.m k i).1, j, t)), fun _ => rfl⟩

theorem circuit [Field F] : Circuit F A D (repack k hk h d e) ((A).width + 34 * (D).width) := by
  classical
  have hd : Install.Depends ((D).code ∘ repack k hk h d e ∘ (A).code.symm) 1 := by
    intro q
    rcases wiring k hk h d e q with ⟨p, hp⟩ | ⟨b, hb⟩
    · refine ⟨{p}, by simp, fun x y he => ?_⟩
      simpa only [Function.comp_apply, hp, Equiv.apply_symm_apply] using he p (by simp)
    · exact ⟨∅, by simp, fun _ _ _ => (hb _).trans (hb _).symm⟩
  exact hd.bnet F

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Regroup

namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {h u : ℕ}
  (G : HostNet F L h u) (k : ℕ) (hk : k ≤ h)

theorem regroup_preserves : G.Preserves (G.regroup k hk) := by
  let f : Cell h →ₗ[ZMod 2] Cell (h - k) :=
    { toFun := suffix k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have onto : Function.Surjective f := by
    intro j
    obtain ⟨i, hi⟩ := (splitCell k hk).surjective (0, j)
    exact ⟨i, congrArg Prod.snd hi⟩
  exact ⟨splitAddr G.V k hk, rfl, fun _ => rfl, ⟨f, onto, fun _ => rfl⟩,
    Cell k, inferInstance, Equiv.refl _, fun _ => rfl⟩

theorem regroup_tracks : G.Tracks (G.regroup k hk) 1 := by
  classical
  apply tracks_of_slots (H := 1) (K := 1) (Q := G.regroup k hk) (A := Cell k)
    (Equiv.refl _) (fun v => {v})
  · simp [eq_comm]
  · simp
  · decide
  · change Fintype.card (G.V × Cell k) ≤ _
    rw [Fintype.card_prod, card_cell, one_mul, show h - (h - k) = k by omega, mul_comm]
  · exact fun _ => Finset.mem_singleton_self _

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
end

/-!
# Space for the two row orders

Occurrence arities use the width of a finest bundle as their unit.
The incidence budget counts each core bundle twice and each exterior
bundle once.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Assignment
open Coloring Assembly PackRows Classical

variable {F : Type} [Field F] {D : Dimensions} {S : Scheme F} {x y : Wire} {G : Diagram F x y}
    (t : Assignment D S G)

theorem inventory_total :
    (∑ i, total (t.inventory i)) * D.z = 2 * t.state.X + (wd x + wd y) * D.copies := by
  have he := Fintype.card_congr (Exterior.point t.loc t.lane D.b)
  simp only [Fintype.card_prod, Fintype.card_fin, Packing.card_cell, Fintype.card_sum,
    card_slots] at he
  unfold Endpoints Slots Blocks at he
  simp_rw [Fintype.card_sigma, Fintype.card_fin] at he
  have hc := t.inner.total_eq
  change (wd x + wd y) * 2 ^ D.h * D.b = ∑ i, total (t.outerCount i) at he
  have sum (i) : total (t.inventory i) = total (t.inner.inventory i) + total (t.outerCount i) := by
    simp [inventory, PackRows.total, Finset.sum_add_distrib]
  simp_rw [sum]
  rw [Finset.sum_add_distrib, hc, ← he]
  unfold Packing.HostNet.X Dimensions.copies
  ring

theorem room (hl : ∀ i j, t.state.load i j ≤ (D.u * D.z : ℕ)) :
    Pieces.Room (l := t.inventory) (u := D.u) := by
  intro i j
  rw [inventory, arity_append]
  by_cases h : ∃ a b, t.post.host a = i ∧ t.post.block b = j
  · obtain ⟨a, b, rfl, rfl⟩ := h
    rw [t.post.channels_arity]
    have hc := t.state.core_le_load a b
    have he := t.holders.load_eq t.post.host t.post.block t.lane rfl a b
    have hb := hl a b
    apply Nat.le_of_mul_le_mul_right _ D.zpos
    exact_mod_cast (show ((Packing.degree t.state.pair (a, b) : ℝ) +
      arity (t.outerCount (t.post.host a)) (t.post.block b)) * D.z ≤ (D.u * D.z : ℕ) by
        rw [add_mul, he, add_comm]
        exact hc.trans hb)
  · have hc (e : t.state.E) (d : Bool) : ¬(t.inner.host d e = i ∧ t.inner.block e = j) :=
      fun he => h ⟨_, _, he⟩
    have he (a : Stack.Outer x y × Packing.Cell D.h) : t.loc a.1 a.2 ≠ (i, j) :=
      fun he => h ⟨_, _, Prod.mk.inj he⟩
    rw [Channels.arity_eq, Exterior.arity]
    simp [hc, he]

theorem fits (hl : ∀ i j, t.state.load i j ≤ (D.u * D.z : ℕ))
    (hv : D.PortCount S + 2 + 2 * 2 ^ S.h ≤ D.v)
    (hr : 2 ^ S.m * ((D.PortCount S + 2) * D.u) * D.z + 2 * (2 * t.state.X + (wd x + wd y) * D.copies)
          + D.v * D.u * D.z ≤ D.K * D.v * D.u * D.z) : t.Fits := by
  have hm := t.room hl
  refine ⟨hm, fun i => ?_, ?_⟩
  · have ht : total (t.inventory i) ≤ 2 ^ S.h * D.u := by
      unfold PackRows.total
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hm i j)
    apply Nat.le_of_mul_le_mul_right _ D.upos
    calc
      _ ≤ (D.PortCount S + 2) * D.u + 2 * total (t.inventory i) := size_cost _ _
      _ ≤ (D.PortCount S + 2 + 2 * 2 ^ S.h) * D.u := by grw [ht]; exact le_of_eq (by ring)
      _ ≤ _ := Nat.mul_le_mul_right _ hv
  · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < D.v)
    apply Nat.le_of_mul_le_mul_right _ D.upos
    apply Nat.le_of_mul_le_mul_right _ D.zpos
    refine (Nat.mul_le_mul_right _ (bins_cost t.inventory D.u D.v)).trans ?_
    rw [add_mul, add_mul, mul_assoc 2, t.inventory_total]
    exact hr

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Assignment
end

/-! # Fixed data and varying controls of a batch descent -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Assembly Coloring Packing
open scoped Classical

structure Setup (F : Type) (x y : Wire) where
  G : Diagram F x y
  h : ℕ
  U : ℕ
  z : ℕ
  d : ℕ
  e : ℕ
  name : Stack.Outer x y ↪ (Fin e → Bool)
  cap : ℕ
  discount : ℕ

namespace Setup
variable {F : Type} {x y : Wire} (S : Setup F x y)

abbrev count := 2 ^ S.h * S.U
abbrev input := copies x S.count
abbrev output := copies y S.count
abbrev fringe := { Stack.fringe S.input S.output with cap := S.cap, discount := S.discount }
abbrev first [Field F] := (Stack.start S.G S.h S.U).reserve S.cap S.discount
abbrev format (T : Template F) := T.format.pair (Trail.format T.scheme S.h S.d S.e)
end Setup

namespace Snapshot
variable {F : Type} [Field F] {x y : Wire} (S : Setup F x y) (T : Template F) (u : ℕ)

structure Data where
  G : HostNet F S.fringe T.scheme.h u
  rows : T.format.obj
  trail : Trail.Record T.scheme S.h S.d S.e
  encodes : T.Encodes rows G
  tracks : Trail.Tracks encodes.post.toPresentation S.name trail
  preserved : S.first.Preserves G

variable {S T u}

def Data.code (x : Data S T u) : (S.format T).obj := (x.rows, x.trail)

def Data.Neutral (x : Data S T u) : Prop :=
  ∀ v, x.G.diagram.arity v = 0 → ∀ t, Transcript.sample (x.G.diagram.table v) t = 1

def Data.Tagged (x : Data S T u) (cost : ℕ) : Prop :=
  ∀ v b, 0 < x.G.tetherLoad (v, b) + degree x.G.pair (v, b) * u →
    T.tagLength x.rows (x.encodes.post.host v) (x.encodes.post.block b) * S.z ≤
      cost * (x.G.past (v, b) + x.G.tetherLoad (v, b) + degree x.G.pair (v, b) * u)

def restrict (P : Data S T u → Prop) : Assembly.Snapshot.{1} F S.input S.output where
  state := {x // P x}
  eval q := q.val.G.diagram.eval
  port := S.format T
  encode q _ _ := q.val.code

end Snapshot
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section
/-!
# Separating short and long records in the terminal budget

Charge the short record at each block of each host. Charge the neighbor
addresses and long exterior names just once at each host.
-/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Regroup
open Assembly Coloring

variable {F : Type} {x y : Wire} {S : Setup F x y} {T : Template F} {N : Scheme F}
    {A L w : ℕ}

private theorem short_bound {c : ℕ} (hA : 2 ≤ A) (hd : S.d ≤ A) (hh : S.h ≤ A)
    (ht : N.ℓ ≤ A) (he : 2 ^ N.e ≤ A) (hc : c ≤ A) :
    N.ℓ + c + 2 ^ N.e * (S.d + S.h) ≤ 100 * A ^ 3 := by
  calc
    _ ≤ A + A + A * (A + A) := by gcongr
    _ ≤ 100 * A ^ 3 := by nlinarith [Nat.mul_le_mul_right (A ^ 2) hA]

private theorem long_bound (hL : 2 ≤ L) (hw : 1 ≤ w) (hm : N.m ≤ 3 * w) (he : S.e ≤ 3 * w)
    (hf : 2 ^ N.d ≤ L) (hd : S.d ≤ L) :
    2 ^ N.d * (N.m + 2) + 2 + S.d * S.e ≤ 100 * L * w := by
  calc
    _ ≤ L * (3 * w + 2) + 2 + L * (3 * w) := by gcongr
    _ ≤ _ := by nlinarith

theorem format_bound (hL : 2 ≤ L) (ha : L ≤ A) (hw : 1 ≤ w)
    (hk : T.scheme.k = 0) (hm : T.scheme.m ≤ 3 * w) (he : S.e ≤ 3 * w)
    (hf : 2 ^ T.scheme.d ≤ L) (hd : S.d ≤ L) (hh : S.h ≤ A) (ht : T.scheme.ℓ ≤ A)
    (hp : 2 ^ T.scheme.e ≤ A) (hc : T.count ≤ A) :
    (S.format T).width ≤ 100 * A ^ 3 * 2 ^ (T.scheme.m + T.scheme.h) + 100 * L * 2 ^ T.scheme.m * w := by
  have small := short_bound (hL.trans ha) (hd.trans ha) hh ht hp hc
  have large := long_bound hL hw hm he hf hd
  calc
    _ = (T.scheme.ℓ + T.count + 2 ^ T.scheme.e * (S.d + S.h)) * 2 ^ (T.scheme.m + T.scheme.h) +
        (2 ^ T.scheme.d * (T.scheme.m + 2) + 2 + S.d * S.e) * 2 ^ T.scheme.m := by
      rw [Format.width_pair, Template.width, Trail.width_format, Trail.width_row, hk,
        add_zero, pow_add, pow_add]
      ring
    _ ≤ 100 * A ^ 3 * 2 ^ (T.scheme.m + T.scheme.h) + (100 * L * w) * 2 ^ T.scheme.m :=
      Nat.add_le_add (Nat.mul_le_mul_right _ small) (Nat.mul_le_mul_right _ large)
    _ = _ := by ring

theorem tape_bound (hL : 2 ≤ L) (ha : L ≤ A) (hw : 1 ≤ w) (hk : N.k = 0)
    (hm : N.m ≤ 3 * w) (he : S.e ≤ 3 * w) (hf : 2 ^ N.d ≤ L) (hd : S.d ≤ L)
    (hh : S.h ≤ A) (ht : N.ℓ ≤ A) (hp : 2 ^ N.e ≤ A) :
    (tape N S.h S.d S.e).width ≤ 100 * A ^ 3 * 2 ^ (N.m + N.h) + 100 * L * 2 ^ N.m * w := by
  have small := short_bound (hL.trans ha) (hd.trans ha) hh ht hp (Nat.zero_le A)
  have large : 2 ^ N.d * N.m + S.d * S.e ≤ 100 * L * w :=
    le_trans (by rw [mul_add]; omega) (long_bound hL hw hm he hf hd)
  calc
    _ = (N.ℓ + 2 ^ N.e * (S.d + S.h)) * 2 ^ (N.m + N.h) + (2 ^ N.d * N.m + S.d * S.e) * 2 ^ N.m := by
      rw [Format.width_pair, Fmt.width_rows, Format.width_addr, Trail.width_format,
        Trail.width_row, hk, add_zero, pow_add, pow_add]
      ring
    _ ≤ 100 * A ^ 3 * 2 ^ (N.m + N.h) + (100 * L * w) * 2 ^ N.m :=
      Nat.add_le_add (Nat.mul_le_mul_right _ small) (Nat.mul_le_mul_right _ large)
    _ = _ := by ring

theorem meta_bound (hA : 2 ≤ A) (hk : N.k = 0) (hd : S.d ≤ A) (hh : S.h ≤ A)
    (ht : N.ℓ ≤ A) (hp : 2 ^ N.e ≤ A) :
    Fintype.card (Trail.Meta N S.h S.d) ≤ 100 * A ^ 3 * 2 ^ N.h := by
  rw [Trail.card_meta, hk, zero_add, mul_comm]
  exact Nat.mul_le_mul_right _ (short_bound hA hd hh ht hp (Nat.zero_le A))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Regroup
end

/-!
# Withdrawing isolated scalar entries

The same labels and trail markers remain on the tape. Every empty
station's old value becomes a coefficient of the transition.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire}

namespace BatchDescent.Snapshot
variable {S : Setup F x y} {T : Template F} {u : ℕ} (d : Data S T u)

def recode (t : Trail.Record T.scheme S.h S.d S.e) : Trail.Record T.sweep.scheme S.h S.d S.e :=
  ⟨t.short, t.long⟩

def Data.sweep : Data S T.sweep u where
  G := d.G.sweep
  rows := d.rows
  trail := recode d.trail
  encodes := d.encodes.sweep
  tracks := d.tracks
  preserved := d.preserved

theorem Data.sweep_neutral : d.sweep.Neutral := d.G.diagram.sweep_neutral

theorem Data.sweep_tagged (n : ℕ) : d.sweep.Tagged n ↔ d.Tagged n := Iff.rfl

def sweepTable (T : Template F) := weightTable (A := .addr T.scheme.ℓ) (D := .addr T.scheme.ℓ)
  id T.scheme.scalar

def sweepCost (S : Setup F x y) (T : Template F) :=
  updateCost T.scheme.m T.scheme.d T.scheme.h (.addr T.scheme.ℓ) (.addr T.scheme.ℓ) +
  4 * (Format.vec T.scheme.m T.header).width + 4 * (Trail.format T.scheme S.h S.d S.e).width

theorem sweep {P : Data S T u → Prop} {Q : Data S T.sweep u → Prop}
    (h : ∀ d, P d → Q d.sweep) {cap : ℕ} {L : Set (Table F)} (hu : 3 ≤ cap)
    (ha : 2 * T.scheme.ℓ ≤ cap) (hl : sweepTable T ∈ L) :
    Transforms F cap L (restrict P) (restrict Q) (sweepCost S T) := by
  let A := Format.addr T.scheme.ℓ
  have update := Assembly.update (m := T.scheme.m) (d := T.scheme.d) (h := T.scheme.h)
    (A := A) (D := A) id T.scheme.scalar hu (by simpa [A, two_mul] using ha) hl
  have header := Map.circuit (L := L) hu (Circuit.id F (.vec T.scheme.m T.header))
  let left := Trail.format T.scheme S.h S.d S.e
  let right := Trail.format T.sweep.scheme S.h S.d S.e
  have trail : Circuit F left right (recode (S := S) (T := T)) left.width := by
    unfold Circuit
    convert Install.BNet.id F left.pins using 1
    funext k i
    rcases i with i | i <;> rfl
  have k := (update.par (Action.of_map header)).par (Action.of_map (Map.circuit (L := L) hu trail))
  simp only [mul_one] at k
  refine Transforms.of_action (X := restrict P) (Y := restrict Q)
    (fun i => ⟨i.val.sweep, h i.val i.property⟩)
    (fun i => Fmt.weight T.scheme.scalar i.val.rows.1) _ _ k ?_ ?_ ?_
  · exact fun i a b => i.val.encodes.post.toPresentation.sweep_eval a b
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl

end BatchDescent.Snapshot
end OAI.LinearAlgebra.MatrixExponent
end

section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Snapshot.Data
open Assembly
variable {F : Type} [Field F] {x y : Wire} {S : Setup F x y} {T : Template F} {u : ℕ}
    (q : Data S T u)

/-- Every positive exterior span carries a whole original stack. -/
theorem exterior_width (p : T.scheme.Span) (he : T.scheme.peer q.rows.1 p = none)
    (hw : 0 < T.scheme.width q.rows.1 p) : T.scheme.width q.rows.1 p = S.U := by
  let a : T.scheme.exposed q.rows.1 := ⟨⟨p, ⟨0, hw⟩⟩, he⟩
  obtain ⟨i, hi⟩ := q.encodes.post.toPresentation.boundary.surjective a
  obtain ⟨⟨⟨s, t⟩, b⟩, rfl⟩ := (Stack.bit S.h S.U x y).surjective i
  obtain ⟨_, hl⟩ := q.tracks
  obtain ⟨w, hz, _, _, hs⟩ := hl b s
  have h : w = p := (hs t).1.symm.trans (congrArg (fun j => j.val.1) hi)
  rwa [← h]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Snapshot.Data
end

section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

/-- Initialize the descent from the width and replication parameters
used in the terminal packing. -/
abbrev Dimensions.setup {F : Type} {x y : Wire} (D : Dimensions) (G : Diagram F x y)
    (name : Stack.Outer x y ↪ (Fin D.e → Bool)) (cap discount : ℕ) : Setup F x y :=
  ⟨G, D.h, D.b * D.z, D.z, D.d, D.e, name, cap, discount⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-! # The history allowance leaves exterior origins unchanged -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly Coloring Packing Classical

variable {F : Type} [Field F] {x y : Wire}

def Regroup.unreserve {A : Type} {f : Fringe x y A} {h z : ℕ} {Q : HostNet F f h z}
    {S : Scheme F} {r : S.format.obj} (p : S.Posting r Q) :
    S.Posting r (Q.reserve 0 0) where
  toPresentation := p.toPresentation
  host := p.host
  block := p.block
  stub := p.stub
  index := p.index
  vertex_eq := p.vertex_eq
  ordered := p.ordered
  length := p.length
  dir := p.dir
  link := p.link

theorem Setup.origins (S : Setup F x y) {a u : ℕ} (H : HostNet F S.fringe a u)
    {T : Scheme F} {r : T.format.obj} (p : T.Posting r H) {k : ℕ}
    (hp : S.first.Preserves H) (hk : S.first.Tracks H k) (hu : 0 < S.U) (ht : S.G.Trivalent)
    (v : B T.m) : (Trail.origins p.toPresentation v).card ≤ 3 * k := by
  by_cases hn : Nonempty S.G.V
  · let Q : HostNet F (Stack.fringe S.input S.output) a u := H.reserve 0 0
    let G := Stack.start S.G S.h S.U
    have h : 0 < G.seats := by
      rw [Stack.start_seats]
      have := Fintype.card_pos_iff.mpr hn
      positivity
    obtain ⟨L⟩ := Stack.holders S.G Q hu hp (Nat.le_mul_of_pos_right Q.seats h)
    exact Trail.origins_bound (Regroup.unreserve p) L hu ht hk v
  · have he : Trail.origins p.toPresentation v = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun i _ => hn ⟨portEnd S.G i⟩
    rw [he, Finset.card_empty]
    omega

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-!
# The terminal assignment after the final beat

Drop the incidence-history budget and move spare block bits to the host
coordinate. This step sends the short records and exterior names to the
terminal view. It leaves all diagram entries unchanged.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Regroup
open Assembly Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {x y : Wire}

variable {D : Dimensions} {G : Diagram F x y} {name : Stack.Outer x y ↪ (Fin D.e → Bool)}
    {cap discount K k u : ℕ} {T : Template F}

local notation "s" => D.setup G name cap discount
local notation "U" => target T.scheme k

private theorem assignment (hn : Nonempty G.V) (hk : k ≤ T.scheme.h) (ht : T.scheme.h ≤ D.h)
    (d : Snapshot.Data s T D.z) (hq : K * D.q ≤ 2 ^ (T.scheme.h - k))
    (hc : (s).first.Tracks d.G K) :
    ∃ t : Assignment D U G, t.state.X = d.G.X ∧
      (∀ B : ℝ, (∀ i j, d.G.load i j ≤ B) → ∀ i j, t.state.load i j ≤ B) ∧
      d.G.diagram.eval = t.state.diagram.eval ∧
      ∀ hw, (Trail.view D U name).Valid t hw (rows k hk d.rows.1, trail k hk d.trail) := by
  let R := d.G.regroup k hk
  let Q : HostNet F (Stack.fringe (copies x D.copies) (copies y D.copies)) (T.scheme.h - k) D.z :=
    R.reserve 0 0
  let H := Stack.start G D.h (D.b * D.z)
  have hpre : H.Preserves Q := d.preserved.trans (d.G.regroup_preserves k hk)
  have htracks : H.Tracks Q K := by
    have ht' := hc.trans (d.G.regroup_tracks k hk) ht (Nat.sub_le _ _)
    rw [one_mul] at ht'
    exact ht'
  have hpos : 0 < H.seats := by
    rw [Stack.start_seats]
    have := Fintype.card_pos_iff.mpr hn
    positivity
  have hseats := Nat.le_mul_of_pos_right Q.seats hpos
  have hp := Nat.mul_pos D.bpos D.zpos
  obtain ⟨L⟩ := Stack.holders G Q hp hpre hseats
  have reach (i) : (Finset.univ.image (L.core i)).card * D.q ≤ 2 ^ D.h := calc
    _ ≤ (K * 2 ^ (D.h - (T.scheme.h - k))) * D.q := Nat.mul_le_mul_right _ (L.reach hp htracks i)
    _ = (K * D.q) * 2 ^ (D.h - (T.scheme.h - k)) := by ring
    _ ≤ 2 ^ (T.scheme.h - k) * 2 ^ (D.h - (T.scheme.h - k)) := Nat.mul_le_mul_right _ hq
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hb : d.encodes.post.block = (cellIndex T.scheme.h).toEmbedding :=
    DFunLike.ext _ _ d.encodes.block
  let q : (U).Posting (rows k hk d.rows.1) Q := unreserve (post k hk d.encodes.post hb)
  have marked' : Trail.Tracks q.toPresentation name (trail k hk d.trail) :=
    tracks k hk d.encodes.post hb d.tracks
  obtain ⟨lane, hl⟩ := marked'
  let t := Trail.Marked.assign (D := D) (p := q) hl L reach
  refine ⟨t, rfl, ?_, rfl, fun hw => Trail.view_valid t hw name (trail k hk d.trail) hl⟩
  intro B hB i j
  change Q.V at i
  change Cell (T.scheme.h - k) at j
  have hu : Q.load i j ≤ R.load i j := by
    rw [HostNet.load, HostNet.unpaid _ rfl, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg R.rate_nonneg (Nat.cast_nonneg _))
  obtain ⟨p, he⟩ := (splitAddr d.G.V k hk).surjective (i, j)
  have hh := d.G.regroup_load k hk p
  rw [he] at hh
  exact hu.trans (hh.le.trans (hB ..))

local notation "src" => Setup.format s T
local notation "mid" => tape T.scheme D.h D.d D.e
local notation "dst" => tape U D.h D.d D.e

theorem terminal (hn : Nonempty G.V) (hk : k ≤ T.scheme.h) (ht : T.scheme.h ≤ D.h)
    (P : Snapshot.Data s T D.z → Prop) (hq : K * D.q ≤ 2 ^ (T.scheme.h - k))
    (bounds : ∀ d, P d → (s).first.Tracks d.G K)
    (hu : 3 ≤ u) (L : Set (Table F)) :
    ∃ (Y : Assembly.Snapshot.{1} F (s).input (s).output)
      (V : View D U x y Y.port (Trail.Meta U D.h D.d)),
      Y.port.width = (dst).width ∧
      Transforms F u L (Snapshot.restrict P) Y (1000 * ((src).width + Y.port.width)) ∧
      ∀ i a b, ∃ (d : Snapshot.Data s T D.z) (t : Assignment D U G),
        P d ∧ t.state.X = d.G.X ∧
        (∀ B : ℝ, (∀ i j, d.G.load i j ≤ B) → ∀ i j, t.state.load i j ≤ B) ∧
        Y.eval i a b = t.state.diagram.eval a b ∧ ∀ hw, V.Valid t hw (Y.encode i a b) := by
  let drop : (src).obj → (mid).obj := fun x => (x.1.1, x.2)
  have drop_net : Circuit F src mid drop ((src).width + 2 * (mid).width) :=
    Circuit.project (A := src) (D := mid) (Sum.map Sum.inl id) (by rintro _ (i|i) <;> rfl)
  have small : (mid).width ≤ (src).width := by
    rw [Format.width_pair, Format.width_pair, Format.width_pair]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  let f := repack k hk D.h D.d D.e ∘ drop
  have cost := Map.circuit (L := L) hu (drop_net.comp (circuit k hk D.h D.d D.e))
  have ctrl : Map F u L src dst f (1000 * ((src).width + (dst).width)) := cost.mono (by omega)
  let X := Snapshot.restrict P
  let Y : Assembly.Snapshot.{1} F (s).input (s).output :=
    { X with port := dst, encode := fun i a b => f (X.encode i a b) }
  refine ⟨Y, Trail.view D U name, rfl, Transforms.of_map f id ctrl (fun _ => rfl)
    (fun _ _ _ => rfl), ?_⟩
  rintro ⟨d, hd⟩ a b
  obtain ⟨t, hx, hl, he, hv⟩ := assignment hn hk ht d hq (bounds d hd)
  exact ⟨d, t, hd, hx, hl, congrFun (congrFun he a) b, hv⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Regroup
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Protocol.Focus -/

/-! # Common binary local coordinates for finitely many tensor classes -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Binary

open Spectral Classical

variable {K S : Type} [Field K] [Fintype S] [Nonempty S]

private theorem representAt (R : Raw K S) (d : ℕ)
    (h : ∀ s, Fintype.card (R.leg s) ≤ 2 ^ d) :
    ∃ f : (S → Fin d → Bool) → K, (of f).tensor = Tensor.ofRaw R := by
  by_cases e : ∀ s, Nonempty (R.leg s)
  · let := e
    have hem (s : S) : Nonempty (R.leg s ↪ (Fin d → Bool)) :=
      Function.Embedding.nonempty_of_card_le (by simpa using h s)
    let enc s := Classical.choice (hem s)
    let dec s := Function.invFun (enc s)
    let f (x : S → Fin d → Bool) := R.coeff (fun s => dec s (x s))
    refine ⟨f, Tensor.ofRaw_eq ⟨?_, ?_⟩⟩
    · refine Raw.Restricts.pullback (fun s => enc s) fun x => ?_
      calc
        _ = R.coeff (fun s => dec s (enc s (x s))) :=
          congrArg R.coeff (funext fun s => (Function.leftInverse_invFun (enc s).injective _).symm)
        _ = _ := (raw_coeff (of f) (fun s => enc s (x s))).symm
    · exact Raw.Restricts.pullback dec (raw_coeff (of f))
  · have z : Tensor.ofRaw R = 0 :=
      (Tensor.ofRaw_eq_zero _).mpr fun x => (e (fun s => ⟨x s⟩)).elim
    refine ⟨fun _ => 0, ?_⟩
    rw [z]
    exact (Tensor.ofRaw_eq_zero _).mpr (raw_coeff (of (fun _ : S → Fin d → Bool => (0 : K))))

/-- Choose a single register width accommodating every local coordinate in the family. -/
theorem represent {I : Type} [Fintype I] (T : I → Tensor K S) :
    ∃ d : ℕ, ∃ A : I → (S → Fin d → Bool) → K, ∀ i, (of (A i)).tensor = T i := by
  let R (i : I) : Raw K S := Quotient.out (T i)
  let size (j : I × S) := Fintype.card ((R j.1).leg j.2)
  let d := Finset.univ.sup size
  have each (i : I) : ∃ f : (S → Fin d → Bool) → K, (of f).tensor = T i := by
    have h (s : S) : Fintype.card ((R i).leg s) ≤ 2 ^ d :=
      (Finset.le_sup (f := size) (Finset.mem_univ (i, s))).trans Nat.lt_two_pow_self.le
    obtain ⟨f, hf⟩ := representAt (R i) d h
    exact ⟨f, hf.trans (Quotient.out_eq _)⟩
  choose A hA using each
  exact ⟨d, A, hA⟩

end OAI.LinearAlgebra.MatrixExponent.Protocol.Binary
end

/-! # Composition of restrictions with bounded local implementations -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Binary

open Spectral Install Classical

variable {K S : Type} [Field K] [Fintype S] {D V W : Binary K S}

def compose (k : Action D V) (l : Action V W) : Action D W :=
  fun s x y => ∑ z, k s x z * l s z y

theorem compose_act (k : Action D V) (l : Action V W) (x : D.Assign) :
    act D W (compose k l) x = ∑ z : V.Assign, (∏ s, k s (x s) (z s)) * act V W l z := by
  simp only [act, compose, Fintype.prod_sum, Finset.sum_mul, Finset.prod_mul_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem Cheap.compose {k : Action D V} {l : Action V W} {b c : ℕ}
    (hk : Cheap D V k b) (hl : Cheap V W l c) :
    Cheap D W (compose k l) (12 * (D.size + V.size + W.size) + b + c) := by
  intro s
  let i : D.port s ⊕ V.port s → (D.port s ⊕ W.port s) ⊕ V.port s :=
    Sum.map Sum.inl id
  let j : V.port s ⊕ W.port s → (D.port s ⊕ W.port s) ⊕ V.port s :=
    Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
  have ht := (((hk s).pull i).mul ((hl s).pull j)).sum_out
  refine ht.mono ?_
  simp only [Fintype.card_sum]
  have := D.card_le s
  have := V.card_le s
  have := W.card_le s
  omega

theorem batch_size_le (D : Binary K S) (h : ℕ) : (batch (2 ^ h) D).size ≤ D.size * scale h := by
  have hcard (s : S) : Fintype.card ((batch (2 ^ h) D).port s) = 2 ^ h * Fintype.card (D.port s) :=
    (Fintype.card_prod _ _).trans (by simp)
  simp only [size, hcard, ← Finset.mul_sum]
  rw [mul_comm (2 ^ h)]
  unfold scale
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))

theorem cheap_batch_compose {h b c : ℕ} {k : Action (batch (2 ^ h) D) (batch (2 ^ h) V)}
    {l : Action (batch (2 ^ h) V) (batch (2 ^ h) W)}
    (hk : Cheap _ _ k (b * scale h)) (hl : Cheap _ _ l (c * scale h)) :
    Cheap _ _ (compose k l) ((12 * (D.size + V.size + W.size) + b + c) * scale h) := by
  apply (hk.compose hl).mono
  nlinarith only [batch_size_le D h, batch_size_le V h, batch_size_le W h]

variable [Nonempty S] {A : Type} [Fintype A] {U : A → Binary K S}

theorem Scalable.left (h : Scalable V U) (he : D.tensor ≤ V.tensor) : Scalable D U := by
  obtain ⟨l, hl⟩ := (single_action D V).mp he
  obtain ⟨c, h⟩ := h
  let b := 8 * 2 ^ (D.size + V.size)
  let size := ∑ i, (U i).size
  refine ⟨12 * (D.size + V.size + size) + b + c, fun n => ?_⟩
  obtain ⟨k, hk, he⟩ := h n
  let L := diagonalAction D V l (2 ^ n)
  refine ⟨fun i => compose L (k i), fun i => ?_, fun x => ?_⟩
  · have hs : (U i).size ≤ size :=
      Finset.single_le_sum (f := fun i => (U i).size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    apply (cheap_batch_compose (diagonal_cheap D V l n) (hk i)).mono
    apply Nat.mul_le_mul_right
    unfold b
    omega
  · simp_rw [compose_act]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← he]
    change _ = act _ _ L x
    rw [show act _ _ L x = _ from diagonal_act D V l (2 ^ n) x]
    change (∏ i, D.value (rows D (2 ^ n) x i)) = _
    exact Finset.prod_congr rfl fun i _ => hl (rows D (2 ^ n) x i)

theorem Scalable.right {V : A → Binary K S} (h : Scalable D U)
    (he : ∀ i, (U i).tensor ≤ (V i).tensor) : Scalable D V := by
  choose l hl using fun i => (single_action _ _).mp (he i)
  obtain ⟨b, h⟩ := h
  let c i := 12 * (D.size + (U i).size + (V i).size) + b + 8 * 2 ^ ((U i).size + (V i).size)
  refine ⟨∑ i, c i, fun n => ?_⟩
  obtain ⟨k, hk, he⟩ := h n
  let L i := diagonalAction (U i) (V i) (l i) (2 ^ n)
  refine ⟨fun i => compose (k i) (L i), fun i => ?_, fun x => ?_⟩
  · apply (cheap_batch_compose (hk i) (diagonal_cheap _ _ (l i) n)).mono
    exact Nat.mul_le_mul_right _ (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  · rw [he]
    apply Finset.sum_congr rfl
    intro i _
    rw [compose_act]
    apply Finset.sum_congr rfl
    intro y _
    refine congrArg _ ?_
    rw [show act _ _ (L i) y = _ from diagonal_act _ _ (l i) (2 ^ n) y]
    change (∏ j, (U i).value (rows (U i) (2 ^ n) y j)) = _
    exact Finset.prod_congr rfl fun j _ => hl i (rows (U i) (2 ^ n) y j)

end OAI.LinearAlgebra.MatrixExponent.Protocol.Binary
end

/-! # Tensor classes of flat boards -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Board

open Spectral Routing Classical

variable {K S T I : Type} [Field K] [Fintype S] [Nonempty S]

private def binPorts (A : Binary K S) (s : S) :
    A.port s ≃ (ofBinary A).localPort s where
  toFun i := ⟨⟨s, i⟩, rfl⟩
  invFun i := i.property ▸ i.val.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨t, i⟩, rfl⟩; rfl

theorem tensor_ofBinary (A : Binary K S) : (ofBinary A).tensor = A.tensor :=
  Binary.tensor_relabel (binPorts A) (fun _ => rfl)

private def unionPorts [Fintype I] (A : I → Board K S) (s : S) :
    (Σ i, (A i).localPort s) ≃ (union A).localPort s where
  toFun j := ⟨⟨j.1, j.2.1⟩, j.2.2⟩
  invFun j := ⟨j.val.1, ⟨j.val.2, j.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem tensor_union [Fintype I] (A : I → Board K S) :
    (union A).tensor = ∏ i, (A i).tensor := by
  unfold tensor
  rw [← Binary.tensor_of_product]
  exact Binary.tensor_relabel (unionPorts A) (fun _ => rfl)

theorem tensor_orders [Fintype I] (A : I → Board K S) (z : I → ℕ) :
    (orders A z).tensor = Stock.bundle (fun i => (A i).tensor) z := by
  rw [orders, tensor_union, Fintype.prod_sigma]
  simp [Stock.bundle]

theorem tensor_move [Fintype T] [Nonempty T] [DecidableEq S] [DecidableEq T]
    (D : Board K S) (f : S → T) :
    (D.move f).tensor = Tensor.place f D.tensor := by
  apply Tensor.ofRaw_eq
  constructor
  · refine .pullback (fun t x i => x ⟨D.owner i.val, i.property⟩ ⟨i.val, rfl⟩) fun x => ?_
    erw [Raw.coeff_group, Binary.raw_coeff, Binary.raw_coeff]
    rfl
  · refine .pullback (fun t x s i => x ⟨i.val, (congrArg f i.property).trans s.property⟩)
      fun x => ?_
    erw [Raw.coeff_group, Binary.raw_coeff, Binary.raw_coeff]
    rfl

private def baseLink (K : Type) [Field K] : Board K Bool where
  slot := Bool
  owner := id
  value x := if x false = x true then 1 else 0

private def oneBit (K : Type) [Field K] (s : Bool) :
    ((baseLink K).localPort s → Bool) ≃ Bool where
  toFun x := x ⟨s, rfl⟩
  invFun b _ := b
  left_inv x := by funext ⟨i, h⟩; change i = s at h; subst i; rfl
  right_inv _ := rfl

private theorem tensor_baseLink (K : Type) [Field K] :
    (baseLink K).tensor = Tensor.wire K false true 2 := by
  rw [Tensor.wire, show ({false, true} : Finset Bool) = Finset.univ by decide,
    Tensor.shared_all, ← Fintype.card_bool, ← Tensor.diag_eq_natCast]
  apply Tensor.ofRaw_eq
  refine Raw.equiv_coeff (oneBit K) fun x => ?_
  rw [Binary.raw_coeff]
  let v (s : Bool) := oneBit K s (x s)
  change (if v false = v true then (1 : K) else 0) =
    ∑ j : Bool, ∏ s : Bool, if v s = j then 1 else 0
  simp [mul_ite]
  simp only [eq_comm (a := v true)]

theorem tensor_link [DecidableEq S] (K : Type) [Field K] (a b : S) :
    (link K a b).tensor = Tensor.wire K a b 2 := by
  let f (i : Bool) := if i then b else a
  change ((baseLink K).move f).tensor = _
  rw [tensor_move, tensor_baseLink, Tensor.place_wire]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Protocol.Board
end

/-!
# Repeating a single restriction by independent local maps
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Classical
variable {K S : Type} [Field K] [Fintype S] [Nonempty S]

theorem Binary.single_scalable (D V : Binary K S) (he : D.tensor ≤ V.tensor) :
    D.Scalable (fun _ : Unit => V) := by
  obtain ⟨k, hk⟩ := (Binary.single_action D V).mp he
  refine ⟨8 * 2 ^ (D.size + V.size), fun h =>
    ⟨fun _ => Binary.diagonalAction D V k (2 ^ h), fun _ => D.diagonal_cheap V k h, fun x => ?_⟩⟩
  rw [Fintype.sum_unique, Binary.diagonal_act]
  change (∏ i : Fin (2 ^ h), D.value (D.rows _ x i)) = ∏ i, D.act V k (D.rows _ x i)
  exact Finset.prod_congr rfl fun i _ => hk (D.rows _ x i)

def Board.single (D V : Board K S) (he : D.tensor ≤ V.tensor) :
    D.Expansion (fun _ : Unit => V) :=
  Board.realize D _ (Binary.single_scalable D.binary V.binary he)

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # Local and global bit presentations of the same commodities -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Spectral Routing Classical

variable {K S I : Type} [Field K] [Fintype S] [Nonempty S] {N : ℕ}

def commodity (A : Finset (Tensor K S)) (i : Fin A.card) : Board K S :=
  Board.ofBinary (Binary.of ((Binary.represent (fun j => (A.equivFin.symm j).val)).choose_spec.choose i))

theorem tensor_commodity (A : Finset (Tensor K S)) (i : Fin A.card) :
    (commodity A i).tensor = (A.equivFin.symm i).val := by
  rw [commodity, Board.tensor_ofBinary]
  exact (Binary.represent (fun j => (A.equivFin.symm j).val)).choose_spec.choose_spec i

variable (s : Shape N) (b : Market I N) (A : Finset (Tensor K S))

def localRequest : s.Req A → Board K (Fin s.1.val)
  | none => Board.link K s.2.src s.2.dst
  | some (z, j) => (commodity A j).move z

def localEdge (K : Type) [Field K] (s : Shape N) (e : s.2.edges) : Board K (Fin s.1.val) :=
  Board.link K e.val.1 e.val.2

def goods : s.2.Goods A → Board K (Fin s.1.val) :=
  Sum.elim (localRequest s A) (localEdge K s)

def request : b.Request A → Board K I
  | .inl i => Board.link K i (b.name i (b.shape i).dst)
  | .inr (z, j) => (commodity A j).move z.val

def edge (K : Type) [Field K] (b : Market I N) (e : b.Edge) : Board K I :=
  Board.link K (b.name e.1 e.2.val.1) (b.name e.1 e.2.val.2)

def request_move (i : I) (j : (b.code i).Req A) :
    Board.Rename ((localRequest (b.code i) A j).move (b.name i)) (request b A (b.request A i j)) := by
  cases j with
  | none =>
    refine ⟨Equiv.refl Bool, ?_, fun _ => rfl⟩
    intro x
    cases x
    · exact (b.origin i).symm
    · rfl
  | some z => exact .refl _

def edge_move (K : Type) [Field K] (b : Market I N) (i : I) (e : (b.shape i).edges) :
    Board.Rename ((localEdge K (b.code i) e).move (b.name i)) (edge K b ⟨i, e⟩) :=
  ⟨Equiv.refl Bool, by intro x; cases x <;> rfl, fun _ => rfl⟩

variable [DecidableEq S] [Nonempty (Fin s.1.val)]

theorem tensor_goods (j : s.2.Goods A) : (goods s A j).tensor = s.2.tensor A j := by
  rcases j with (_ | ⟨z, i⟩) | e
  · exact Board.tensor_link K _ _
  · change ((commodity A i).move z).tensor = _
    rw [Board.tensor_move, tensor_commodity]
    rfl
  · exact Board.tensor_link K _ _

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-!
# Terminal kernels for fixed local routes

Choose the implementing restriction on the bounded shape before
placing it at global labels. Placement preserves all port names.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Spectral Routing
open scoped Classical

variable {K I S : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype I] [DecidableEq I] {N t : ℕ} (A : Finset (Tensor K S)) (d M : ℕ)

def localSupply (s : Shape N) (x : s.Req A)
    (h : s.2.Direct K (s.2.tensor A (.inl x)) (s.priceCap A d M x)) :
    (localRequest s A x).Expansion (fun _ : Unit => Board.orders (localEdge K s) (s.route A d M x)) := by
  let _ : Nonempty (Fin s.1.val) := ⟨s.2.src⟩
  apply Board.single
  rw [Board.tensor_orders]
  have he : (fun i => (localEdge K s i).tensor) = s.2.wire K :=
    funext fun i => tensor_goods s A (.inr i)
  rw [he, show (localRequest s A x).tensor = s.2.tensor A (.inl x) from tensor_goods s A (.inl x)]
  exact (s.route_spec A d M x h).2

variable (b : Market I N) (g : b.Ports t) (hr : b.ready A d) (hc : UniformCap N A M)

def fromTally (u : b.Source A) : b.Edge → ℕ :=
  Stock.collect (fun e => ⟨u.1, e⟩) ((b.code u.1).route A d M u.2)

include hr hc in
def supplyFrom (x : b.Request A) (u : b.Source A) (he : b.request A u.1 u.2 = x) :
    (request b A x).Expansion (fun _ : Unit => Board.orders (edge K b) (fromTally A d M b u)) := by
  let z := (b.code u.1).route A d M u.2
  let f (e : (b.shape u.1).edges) : b.Edge := ⟨u.1, e⟩
  have hf : Function.Injective f := fun _ _ e => eq_of_heq (Sigma.mk.inj e).2
  let v := localSupply A d M (b.code u.1) u.2 (b.local_route A d M hr hc _ _)
  let h₁ : Board.Rename ((localRequest (b.code u.1) A u.2).move (b.name u.1)) (request b A x) :=
    he ▸ request_move b A u.1 u.2
  let h₂ : Board.Rename ((Board.orders (localEdge K (b.code u.1)) z).move (b.name u.1))
      (Board.orders (edge K b ∘ f) z) :=
    Board.Rename.union fun p : Σ e, Fin (z e) => edge_move K b u.1 p.1
  exact (v.place (b.name u.1)).rename h₁ fun _ =>
    h₂.trans (Board.orders_collect (edge K b) f hf z).symm

include hr hc in
def supplyAt (x : b.Request A) :
    (request b A x).Expansion (fun _ : Unit => Board.orders (edge K b) (b.tally A d M g x)) :=
  supplyFrom A d M b hr hc x (b.depot A g x) (b.depot_spec A g x).1

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-!
# Supplying a full terminal inventory

Copies using an edge are numbered by the local request at its depot
and the ordinal of the copy. The ordering therefore depends only
on data at that center.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Spectral Routing
open scoped Classical

variable {K I S : Type} [Field K] [Fintype S]

def Board.Expansion.singly [Fintype I] {D V : I → Board K S}
    (r : ∀ i, (D i).Expansion (fun _ : Unit => V i)) :
    (Board.union D).Expansion (fun _ : Unit => Board.union V) := by
  let a := Board.Expansion.parallel r
  exact ⟨fun _ => a.kernel default, fun _ => a.fast default, fun h x => by
    rw [a.identity]
    simp only [Fintype.sum_unique]⟩

variable [DecidableEq S] [Nonempty S] [Fintype I] [DecidableEq I] {N t : ℕ}
  (A : Finset (Tensor K S)) (d M : ℕ) (b : Market I N) (g : b.Ports t)

theorem tally_origin (x : b.Request A) (e : b.Edge) (h : b.tally A d M g x e ≠ 0) :
    (b.depot A g x).1 = e.1 := by
  obtain ⟨j, hj, _⟩ := Stock.collect_nonzero h
  exact congrArg Sigma.fst hj

def supplyIndex (x : b.Source A) := (Fintype.equivFin ((b.code x.1).Req A) x.2).val

omit [Fintype I] [DecidableEq I] [Nonempty S] in
private theorem supplyIndex_inj (x y : b.Source A) (he : x.1 = y.1)
    (h : supplyIndex A b x = supplyIndex A b y) : x = y := by
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  change i = j at he
  subst j
  have e : x = y := (Fintype.equivFin ((b.code i).Req A)).injective (Fin.ext h)
  rw [e]

variable (z : b.Request A → ℕ)
abbrev Units := Σ i, Fin (z i)

def supplyKey (x : Units A b z) :=
  Encodable.encode (supplyIndex A b (b.depot A g x.1), x.2.val)

theorem supplyOrdered (e : b.Edge) :
    Ordered (fun x : Units A b z => b.tally A d M g x.1 e) (supplyKey A b g z) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ hx hy hh
  have h := Encodable.encode_injective hh
  have hs := supplyIndex_inj A b _ _
    ((tally_origin A d M b g x e hx).trans (tally_origin A d M b g y e hy).symm)
    (congrArg Prod.fst h)
  have he : x = y := (b.depot_spec A g x).1.symm.trans
    ((congrArg (b.requestOf A) hs).trans (b.depot_spec A g y).1)
  subst y
  have hij : i = j := Fin.ext (congrArg Prod.snd h)
  rw [hij]

def terminal (hr : b.ready A d) (hc : UniformCap N A M) :
    (Board.orders (request b A) z).Expansion
      (fun _ : Unit => Board.orders (edge K b) (fun e => ∑ i, b.tally A d M g i e * z i)) := by
  let Y (i : Units A b z) := b.tally A d M g i.1
  let r := Board.Expansion.singly (fun j : Units A b z => supplyAt A d M b g hr hc j.1)
  let u := Board.orders_sum (edge K b) Y (fun e => (pack _ _ (supplyOrdered A d M b g z e)).symm)
  have he : (fun e => ∑ j, Y j e) = (fun e => ∑ i, b.tally A d M g i e * z i) := by
    funext e
    simp only [Y, Units, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  exact r.rename (.refl _) fun _ => u.symm.trans (Board.orders_eq (edge K b) he)

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-!
# Compiling an inventory schedule to local maps

Reserve the remaining payload as part of the stock. Core edges of
each step precede the later ones in the final enumeration.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Board Routing

variable {K S I E : Type} [Field K] [Fintype S] [Fintype I] [DecidableEq I] [Fintype E]
  (T : I → Board K S) (V : E → Board K S)
  (L : Finset I) (Q : (I → ℕ) → Intervention I E) (Y : I → E → ℕ)

abbrev Settlement := ∀ z : I → ℕ, Expansion (orders T z)
  (fun _ : Unit => orders V (fun e => ∑ i, Y i e * z i))

variable (close : Settlement T V Y) (run : ∀ z, Executes T V (Q z))

def execute {a : I → ℝ} {budget : ℝ} (k : ℕ) (z : I → ℕ) (v : ℝ)
    (h : Runs L a Q budget k z v) :
    Expansion (orders T (z + Stock.copies L k))
      (fun j : Branch L Q k z => orders V (edges L Q Y k z j)) := by
  cases k with
  | zero =>
    have he : z = z + Stock.copies L 0 := by ext i; simp [Stock.copies]
    exact (close z).rename (orders_eq T he) (fun _ => .refl _)
  | succ k =>
    let q := Q z
    let Z := z + Stock.copies L (k + 1)
    let z' j := q.next z j + Stock.copies L 1
    have hq : q.take ≤ Z := fun i => (h.1 i).trans (Nat.le_add_right _ _)
    have he (j : q.choice) : z' j + Stock.copies L k = q.next Z j := by
      funext i
      have hh : q.take i ≤ z i := h.1 i
      by_cases hi : i ∈ L <;> simp [Intervention.next, Stock.copies, z', Z, hi]
      omega
    let first := (run z).takeStep Z hq
    let rest (j : q.choice) := execute k (z' j) (v + q.cost j) (h.2 j)
    let finish (j : q.choice) : Expansion ((orders T (q.next Z j)).join (orders V (q.core j)))
        (fun i : Branch L Q k (z' j) => orders V (q.core j + edges L Q Y k (z' j) i)) :=
      ((rest j).keep _).rename ((orders_eq T (he j)).join (.refl _)) fun i =>
        (swap _ _).trans (orders_add V _ _).symm
    exact first.comp finish

def execute_start {a : I → ℝ} {budget : ℝ} {k : ℕ} (h : Runs L a Q budget k 0 0) :
    Expansion (orders T (Stock.copies L k))
      (fun j : Branch L Q k 0 => orders V (edges L Q Y k 0 j)) :=
  (execute T V L Q Y close run k 0 0 h).rename (orders_eq T (zero_add _)) (fun _ => .refl _)

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-!
# Scalable local substitutions

The fixed alphabet of rounded histograms serves every scale. The supply
bundle pays separately for the common selector and the goods of each letter.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Spectral Routing Routing.Stock Finset

variable {K S I : Type} [Field K] [Fintype S] [Nonempty S] [Fintype I] [DecidableEq I]
  {T : I → Tensor K S} {H : ℝ}

theorem flex_scalable
    (q : Proposal T H) (u : Finset I)
    (hu : (2 : Tensor K S) ≤ ∏ i ∈ u, T i) (hT : ∀ i, 1 ≤ T i)
    (b : ℕ) (hb : Fintype.card q.move.letter ≤ 2 ^ b) (D : Binary K S)
    (V : ↥(histograms q.move.letter (2 ^ b + Fintype.card q.move.letter)) → Binary K S)
    (hd : D.tensor ≤ bundle T (Stock.copies q.demand (q.move.block * 2 ^ b)))
    (hv : ∀ t, bundle T (q.output u (2 ^ b + Fintype.card q.move.letter) t.val) ≤ (V t).tensor) :
    Binary.Scalable D V := by
  classical
  let : MulLeftMono (Tensor K S) := ⟨fun c a b h => Tensor.mul_le_mul_left _ _ _ h⟩
  have lo (s : Finset I) (n : ℕ) : 1 ≤ (∏ i ∈ s, T i) ^ n := by
    exact one_le_pow_of_one_le' (Finset.one_le_prod' fun i _ => hT i) _
  have hn : Nonempty q.move.letter := by
    by_contra! h
    have h₁ := (lo q.demand q.move.block).trans q.move.covers
    rw [sum_of_isEmpty] at h₁
    exact one_ne_zero (le_antisymm h₁ (Tensor.zero_le _))
  obtain ⟨_, F, hF⟩ := Binary.represent (fun _ : Unit => (∏ i ∈ q.demand, T i) ^ q.move.block)
  obtain ⟨_, G, hG⟩ := Binary.represent (fun j => bundle T (q.orders j))
  have cover : (Binary.of (F ())).tensor ≤ ∑ j, (Binary.of (G j)).tensor := by
    simp only [hF, hG, Proposal.orders, bundle_collect]
    exact q.move.covers
  have goods (j) : 1 ≤ (Binary.of (G j)).tensor := by
    rw [hG]
    exact Finset.one_le_prod' fun i _ => one_le_pow_of_one_le' (hT i) _
  have cost : (Fintype.card q.move.letter : Tensor K S) ≤ (∏ i ∈ u, T i) ^ q.move.bits := by
    refine (Tensor.natCast_le q.move.fits).trans ?_
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_left' hu _
  have h := word_scalable (F ()) G hn.some cover goods b hb
  refine (h.left ?_).right fun t => (offer_bound G _ _).trans (le_trans ?_ (hv t))
  · rw [Binary.tensor_of_batch, hF, ← pow_mul, ← bundle_copies]
    exact hd
  · simp only [hG]
    unfold Proposal.output
    rw [bundle_add, bundle_copies, bundle_sum, pow_mul]
    apply mul_le_mul_left
    exact (pow_le_pow_left' cost _).trans
      (pow_le_pow_right' (lo u q.move.bits) (Nat.le_add_right _ _))

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-!
# Local implementations for the finite menu of shapes

Choose the scalable maps on the canonical shape. Moving to another
market changes only the site and slot names.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Spectral Routing Board Stock Classical

variable {K S I : Type} [Field K] [Fintype S] [Nonempty S] [DecidableEq S]
  {N : ℕ} (s : Shape N) (A : Finset (Tensor K S))

/-- This choice uses only the shape and move, independently of the
location or total number of sites in the ambient market. -/
def localAction (q : s.Move A) (h : ℕ) (ha : 0 ∉ A) (hb : Fintype.card q.move.letter ≤ 2 ^ h) :
    Expansion (orders (goods s A) (Stock.copies q.demand (q.move.block * 2 ^ h)))
      (fun t : ↥(histograms q.move.letter (2 ^ h + Fintype.card q.move.letter)) =>
        orders (goods s A) (q.output (s.2.links A) (2 ^ h + Fintype.card q.move.letter) t.val)) := by
  let _ : Nonempty (Fin s.1.val) := ⟨s.2.src⟩
  apply Board.realize
  have eq (z : s.2.Goods A → ℕ) :
      (orders (goods s A) z).binary.tensor = bundle (s.2.tensor A) z := by
    change (orders (goods s A) z).tensor = _
    rw [tensor_orders, show (fun i => (goods s A i).tensor) = s.2.tensor A from
      funext (tensor_goods s A)]
  exact flex_scalable q _ (s.2.broadcast A) (fun j => Tensor.one_le _ (s.2.nonzero A ha j))
    h hb _ _ (eq _).le (fun t => (eq _).ge)

variable [Fintype I] [DecidableEq I] (b : Market I N) (i : I)

def globalBoard : b.Good A → Board K I := Sum.elim (request b A) (edge K b)

def goods_move (j : (b.shape i).Goods A) :
    Rename ((goods (b.code i) A j).move (b.name i)) (globalBoard A b (b.assign A i j)) :=
  match j with
  | .inl r => request_move b A i r
  | .inr e => edge_move K b i e

local instance : DecidableEq (b.Good A) := @instDecidableEqSum (b.Request A) b.Edge inferInstance inferInstance

def post (z : (b.shape i).Goods A → ℕ) :
    Rename ((orders (goods (b.code i) A) z).move (b.name i))
      ((orders (request b A) (collect (b.assign A i) z ∘ Sum.inl)).join
        (orders (edge K b) (collect (b.assign A i) z ∘ Sum.inr))) :=
  (Rename.union (fun r : Σ j, Fin (z j) => goods_move A b i r.1)).trans <|
    (orders_collect (globalBoard A b) (b.assign A i) (b.assign_injective A i) z).symm.trans
      (orders_split (globalBoard A b) _)

def Board.dropEmpty {E : Type} [Fintype E] (D : Board K I) (V : E → Board K I)
    (z : E → ℕ) (hz : ∀ e, z e = 0) : Rename (D.join (orders V z)) D := by
  letI : IsEmpty (Σ i, Fin (z i)) := ⟨fun p => Fin.elim0 (Fin.cast (hz _) p.2)⟩
  letI : IsEmpty (orders V z).slot := ⟨fun p => isEmptyElim p.1⟩
  refine ⟨Equiv.sumEmpty _ _, ?_, fun x => ?_⟩
  · rintro (j|j)
    · rfl
    · exact isEmptyElim j
  · change D.value x * (∏ r : Σ j, Fin (z j), _) = _
    rw [Finset.prod_of_isEmpty, mul_one]

def applyMove (q : (b.code i).Move A) (h : ℕ) (ha : 0 ∉ A)
    (hb : Fintype.card q.move.letter ≤ 2 ^ h)
    (hd : ∀ j ∈ q.demand, ∃ l, b.assign A i j = .inl l) :
    Executes (request b A) (edge K b) (q.flex (b.assign A i) ((b.shape i).links A) (2 ^ h)) := by
  let r := (localAction (b.code i) A q h ha hb).place (b.name i)
  let d := Stock.copies q.demand (q.move.block * 2 ^ h)
  let e := (post A b i d).trans (Board.dropEmpty _ _ _ (q.take_core (b.assign A i) (2 ^ h) hd))
  exact r.rename e (fun _ => post A b i _)

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # Identifying the initial payload requests with permutation wires -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Spectral Routing Board Classical

variable {F S : Type} [Field F] [Fintype S] [Nonempty S] [DecidableEq S] {h N : ℕ}

local instance : DecidableEq (Transport.Site h) := Classical.decEq _

def demandRename (b : Market (Transport.Site h) N) (A : Finset (Tensor F S))
    (σ : Coloring.B h → Coloring.B h) (W : ℕ)
    (hσ : ∀ i, b.name i (b.shape i).dst = inflate h σ i) :
    Rename (orders (request b A) (Stock.copies (b.payload A) W)) (Demand F σ W) := by
  let m := Stock.copies (b.payload A) W
  have hl : m ∘ Sum.inl = fun _ : Transport.Site h => W := by
    funext i
    simp [m, Stock.copies, Market.payload]
  have hr : ∀ i, (m ∘ Sum.inr) i = 0 := by
    intro i
    simp [m, Stock.copies, Market.payload]
  let first := (orders_split (request b A) m).trans (dropEmpty _ _ _ hr)
  let name (i : Transport.Site h) : Rename (request b A (.inl i)) (Board.link F i (inflate h σ i)) :=
    ⟨Equiv.refl Bool, fun v => by cases v <;> first | rfl | exact (hσ i).symm, fun _ => rfl⟩
  exact (first.trans (orders_eq _ hl)).trans (Rename.union (fun j : Σ _ : Transport.Site h, Fin W =>
    name j.1))

theorem demandRename_apply (b : Market (Transport.Site h) N) (A : Finset (Tensor F S))
    (σ : Coloring.B h → Coloring.B h) (W : ℕ)
    (hσ : ∀ i, b.name i (b.shape i).dst = inflate h σ i)
    (i : Transport.Site h) (u : Fin (Stock.copies (b.payload A) W (.inl i)))
    (j : Fin W) (he : u.val = j.val) (v : Bool) :
    (demandRename b A σ W hσ).eqv ⟨⟨.inl i, u⟩, v⟩ = ⟨⟨i, j⟩, v⟩ := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨j, hj⟩ := j
  change u = j at he
  subst j
  rfl

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # Implementing the protocol at all dyadic widths -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Spectral Routing
open scoped Classical

variable {K I S : Type} [Field K] [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype I] [DecidableEq I] {N M t : ℕ} {ρ : ℝ} (b : Market I N)
  {A : Finset (Tensor K S)} (a : Atlas N A M ρ) (g : b.Ports t)
  (h : ℕ) (ha : 0 ∉ A) (hh : a.Room (2 ^ h))

def perform (p : b.Request A → ℝ) :
    Executes (request b A) (edge K b) (b.policy a p (2 ^ h)) :=
  Executes.parallel (b.allocation a p (2 ^ h) g) fun i =>
    applyMove A b i (b.moveAt a p i) h ha (hh _ _ (b.moving a p i).1).1 (b.demand_slot a p i)

variable (μ d W : ℕ) (hr : b.ready A d) (hc : UniformCap N A M)
  (hw : Runs (b.payload A) (b.cap A d M) (b.decision a μ d (2 ^ h))
    (1203 * Fintype.card I * W) W 0 0)

def program :
    (Board.orders (request b A) (Stock.copies (b.payload A) W)).Expansion
      (fun j : Branch (b.payload A) (b.decision a μ d (2 ^ h)) W 0 =>
        Board.orders (edge K b)
          (edges (b.payload A) (b.decision a μ d (2 ^ h)) (b.tally A d M g) W 0 j)) :=
  execute_start _ _ _ _ _ (fun z => terminal A d M b g z hr hc)
    (fun z => perform b a g h ha hh (fun i => price μ (b.cap A d M i) (z i))) hw

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-!
# Local comparison of two inventory protocols

Only charts meeting the marked site can contribute nontrivial factors
there. Keep their shape and focus, and the identifications of all
incident commodity and core pins.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing Spectral Classical

variable {K S I I' : Type} [Field K] [Fintype S] [Nonempty S] [DecidableEq S]
  {N : ℕ} (A : Finset (Tensor K S))

abbrev Near (b : Market I N) (s : I) := Σ i : I, {u : Fin (b.size i).val // b.name i u = s}

def placeReq {b : Market I N} {s : I} (j : Near b s)
    (l : Pin (localRequest (b.code j.1) A) j.2.1) : Pin (request b A) s :=
  ⟨b.request A j.1 l.1, (request_move b A j.1 l.1).local s
    (Board.movePort _ (b.name j.1) j.2 l.2)⟩

def placeEdge (K : Type) [Field K] {b : Market I N} {s : I} (j : Near b s)
    (l : Pin (localEdge K (b.code j.1)) j.2.1) : Pin (edge K b) s :=
  ⟨⟨j.1, l.1⟩, (edge_move K b j.1 l.1).local s
    (Board.movePort _ (b.name j.1) j.2 l.2)⟩

structure Match (b : Market I N) (c : Market I' N) (s : I) (v : I') where
  req : Pin (request b A) s ≃ Pin (request c A) v
  core : Pin (edge K b) s ≃ Pin (edge K c) v
  near : Near b s ≃ Near c v
  same : ∀ j, b.code j.1 = c.code (near j).1
  focus : ∀ j, j.2.1.val = (near j).2.1.val
  req_eq : ∀ j l l', HEq l l' → req (placeReq A j l) = placeReq A (near j) l'
  core_eq : ∀ j l l', HEq l l' → core (placeEdge K j l) = placeEdge K (near j) l'

variable [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I']
  {A} {b : Market I N} {c : Market I' N} {s : I} {v : I'}
  {t t' : ℕ} (r : Match A b c s v) (g : b.Ports t) (g' : c.Ports t')

def Match.keys : Prop :=
  ∀ (j : Near b s) (x : Pin (request b A) s),
    g.key (b.home A x.1) j.1 = g'.key (c.home A (r.req x).1) (r.near j).1

def Match.depots : Prop :=
  ∀ (j : Near b s) (x : (b.code j.1).Req A) (x' : (c.code (r.near j).1).Req A),
    HEq x x' →
    ((b.depot A g (b.request A j.1 x)).1 = j.1 ↔
      (c.depot A g' (c.request A (r.near j).1 x')).1 = (r.near j).1)

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # Transport of a local kernel and its individual pins -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing Spectral Classical

namespace Board

variable {K S T I : Type} [Field K] [Fintype S] [Fintype T] [Fintype I]
  {D : Board K S} {V : I → Board K S} (r : Expansion D V) (f : S ↪ T) {s : T}

theorem Expansion.placed (j : {i // f i = s}) (t : I) :
    (r.place f).kernel t s = (r.kernel t j.val).pull (movePort D f j) (movePort (V t) f j) := by
  funext h x y
  apply Fintype.prod_eq_single j
  intro i hi
  exact (hi (Subtype.ext (f.injective (i.property.trans j.property.symm)))).elim

theorem Expansion.absent (hj : ∀ i, f i ≠ s) (t : I) :
    (r.place f).kernel t s = (fun _ _ _ => 1) := by
  funext h x y
  exact Finset.prod_eq_one fun i _ => (hj i i.property).elim

omit [Field K] [Fintype S] [Fintype T] in
theorem Rename.find_source {Q : Board K T} (e : Rename (D.move f) Q) (x : Q.localPort s) :
    ∃ (i : {i // f i = s}) (p : D.localPort i.val), e.local s (movePort D f i p) = x := by
  let y := e.symm.local s x
  refine ⟨⟨D.owner y.val, y.property⟩, ⟨y.val, rfl⟩, ?_⟩
  exact Subtype.ext (e.eqv.apply_symm_apply x.val)

end Board

variable {K S I I' : Type} [Field K] [Fintype S] [Nonempty S]
  {N : ℕ} {b : Market I N} {c : Market I' N} {s : I} {v : I'} {A : Finset (Tensor K S)}

abbrev Spot (N : ℕ) := Σ x : Shape N, Fin x.1.val
def spot (j : Near b s) : Spot N := ⟨b.code j.1, j.2.1⟩

theorem Match.spot_eq (r : Match A b c s v) (j : Near b s) :
    spot j = spot (r.near j) :=
  Sigma.ext (r.same j) ((Fin.heq_ext_iff (congrArg (fun x : Shape N => x.1.val) (r.same j))).mpr
    (r.focus j))

def Match.symm (r : Match A b c s v) : Match A c b v s where
  req := r.req.symm
  core := r.core.symm
  near := r.near.symm
  same j := by simpa using (r.same (r.near.symm j)).symm
  focus j := (congrArg (fun v : Near c _ => v.2.1.val) (r.near.apply_symm_apply j)).symm.trans
    (r.focus (r.near.symm j)).symm
  req_eq j x y he := by
    apply r.req.symm_apply_eq.mpr
    have h := r.req_eq (r.near.symm j)
    rw [r.near.apply_symm_apply] at h
    exact (h _ _ he.symm).symm
  core_eq j x y he := by
    apply r.core.symm_apply_eq.mpr
    have h := r.core_eq (r.near.symm j)
    rw [r.near.apply_symm_apply] at h
    exact (h _ _ he.symm).symm

theorem placeReq_surj (x : Pin (request b A) s) (i : I) (j : (b.code i).Req A)
    (h : b.request A i j = x.1) :
    ∃ (u : {u // b.name i u = s}) (p : (localRequest (b.code i) A j).localPort u.val),
      placeReq A (⟨i, u⟩ : Near b s) ⟨j, p⟩ = x := by
  obtain ⟨k, x⟩ := x
  change _ = k at h
  subst k
  obtain ⟨u, p, hp⟩ := Board.Rename.find_source (b.name i) (request_move b A i j) x
  exact ⟨u, p, congrArg (Sigma.mk _) hp⟩

theorem placeEdge_surj (x : Pin (edge K b) s) (i : I) (j : (b.shape i).edges)
    (h : ⟨i, j⟩ = x.1) :
    ∃ (u : {u // b.name i u = s}) (p : (localEdge K (b.code i) j).localPort u.val),
      placeEdge K (⟨i, u⟩ : Near b s) ⟨j, p⟩ = x := by
  obtain ⟨k, x⟩ := x
  change _ = k at h
  subst k
  obtain ⟨u, p, hp⟩ := Board.Rename.find_source (b.name i) (edge_move K b i j) x
  exact ⟨u, p, congrArg (Sigma.mk _) hp⟩

end OAI.LinearAlgebra.MatrixExponent.Protocol
end


