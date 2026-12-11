-- Prove2me | Definitions.hex_07.hex_27.Def_SQChunk059b
-- name    : SQChunk059b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:44:36.570562+00:00
-- url     : https://prove2.me/theorems/0727c273-5e25-54fa-8625-38fd466a34e8
-- title:
--   SQChunk059b
-- statement:
--   SQChunk059b is a continuation chunk in the square-exponent matrix development, following the published chunk 058b. It continues the protocol frame, alignment, wired, packets, keys and retag-store constructions with the same statements and proofs as the staged 059 development, importing the published 058b predecessor.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/059b/chunk_59b.lean (gate run193).

import Definitions.hex_b4.hex_9e.Def_SQChunk058b
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.FieldTheory.Finiteness
import Mathlib.Logic.Equiv.Fintype

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Protocol.Frame -/

/-!
# Binary presentations with named local ports

The tensor semiring forgets local coordinates. A binary presentation
retains them, so the cost of a restriction can be counted.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Spectral

structure Binary (K S : Type) where
  port : S → Type
  [finitePort : ∀ s, Fintype (port s)]
  value : (∀ s, port s → Bool) → K

attribute [instance] Binary.finitePort

namespace Binary

variable {K S : Type} [Field K] [Fintype S] [Nonempty S]
open Classical

abbrev Assign (D : Binary K S) := ∀ s, D.port s → Bool

def raw (D : Binary K S) : Raw K S := Raw.ofTable _ D.value

def tensor (D : Binary K S) : Tensor K S := Tensor.ofRaw D.raw

def batch (n : ℕ) (D : Binary K S) : Binary K S where
  port s := Fin n × D.port s
  value x := ∏ i, D.value (fun s j => x s (i, j))

def product {I : Type} [Fintype I] (D : I → Binary K S) : Binary K S where
  port s := Σ i, (D i).port s
  value x := ∏ i, (D i).value (fun s j => x s ⟨i, j⟩)

abbrev Action (D V : Binary K S) := ∀ s, (D.port s → Bool) → (V.port s → Bool) → K

def act (D V : Binary K S) (k : Action D V) (x : D.Assign) : K :=
  ∑ y : V.Assign, (∏ s, k s (x s) (y s)) * V.value y

theorem applyLocal (D V : Binary K S) (k : Action D V) (x : D.Assign) :
    Raw.applyLocal (B := D.raw) V.raw k x = act D V k x := by
  refine (Raw.expand V.raw (fun s => k s (x s))).trans ?_
  apply Finset.sum_congr rfl
  intro y _
  exact congrArg _ (Raw.coeff_ofTable _ V.value y)

theorem sum_action {I : Type} [Fintype I] (D : Binary K S) (V : I → Binary K S) :
    D.tensor ≤ ∑ i, (V i).tensor ↔
      ∃ k : ∀ i, Action D (V i), ∀ x, D.value x = ∑ i, act D (V i) (k i) x := by
  unfold tensor
  rw [Raw.restriction_sum_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, fun x => (Raw.coeff_ofTable _ D.value x).symm.trans ((hk x).trans ?_)⟩
    exact Finset.sum_congr rfl fun i _ => applyLocal D (V i) (k i) x
  · rintro ⟨k, hk⟩
    refine ⟨k, fun x => (Raw.coeff_ofTable _ D.value x).trans ((hk x).trans ?_)⟩
    exact Finset.sum_congr rfl fun i _ => (applyLocal D (V i) (k i) x).symm

theorem single_action (D V : Binary K S) :
    D.tensor ≤ V.tensor ↔ ∃ k : Action D V, ∀ x, D.value x = act D V k x := by
  have h := sum_action D (fun _ : Unit => V)
  simp only [Fintype.sum_unique] at h
  exact h.trans ⟨fun ⟨k, hk⟩ => ⟨k (), hk⟩, fun ⟨k, hk⟩ => ⟨fun _ => k, hk⟩⟩

end Binary
end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-!
# Implementing restrictions on bit arrays at all dyadic widths

The constant may depend on the two presentations and the finite
branch alphabet. It does not depend on the dyadic width.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Binary

open Spectral Install Classical

variable {K S A : Type} [Field K] [Fintype S] [Nonempty S] [Fintype A]
  (D V : Binary K S)

def rows (n : ℕ) : (batch n D).Assign ≃ (Fin n → D.Assign) where
  toFun x i s j := x s (i, j)
  invFun x s p := x p.1 s p.2
  left_inv _ := rfl
  right_inv _ := rfl

def diagonalAction (k : Action D V) (n : ℕ) : Action (batch n D) (batch n V) :=
  fun s x y => ∏ i, k s (fun j => x (i, j)) (fun j => y (i, j))

omit [Nonempty S] in
theorem diagonal_act (k : Action D V) (n : ℕ) (x : (batch n D).Assign) :
    act _ _ (diagonalAction D V k n) x = ∏ i, act D V k (rows D n x i) := by
  unfold act
  rw [Fintype.prod_sum, ← (rows V n).sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.prod_mul_distrib]
  apply congrArg₂ (· * ·) _ rfl
  unfold diagonalAction
  exact Finset.prod_comm

def Cheap (k : Action D V) (c : ℕ) : Prop :=
  ∀ s, Weight K (fun x : D.port s ⊕ V.port s → Bool => k s (x ∘ Sum.inl) (x ∘ Sum.inr)) c

def scale (h : ℕ) : ℕ := 2 ^ h * (h + 1) ^ 3

def Scalable (D : Binary K S) (V : A → Binary K S) : Prop :=
  ∃ c : ℕ, ∀ h : ℕ, ∃ k : ∀ i, Action (batch (2 ^ h) D) (batch (2 ^ h) (V i)),
    (∀ i, Cheap _ _ (k i) (c * scale h)) ∧
      ∀ x, (batch (2 ^ h) D).value x = ∑ i, act _ _ (k i) x

omit [Fintype S] [Nonempty S] in
theorem Cheap.mono {D V : Binary K S} {k : Action D V} {b c : ℕ} (hk : Cheap D V k b) (hc : b ≤ c) :
    Cheap D V k c := fun s => (hk s).mono hc

def size (D : Binary K S) : ℕ := ∑ s, Fintype.card (D.port s)

omit [Field K] [Nonempty S] in
theorem card_le (s : S) : Fintype.card (D.port s) ≤ size D :=
  Finset.single_le_sum (f := fun s => Fintype.card (D.port s)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

omit [Nonempty S] in
theorem diagonal_cheap (k : Action D V) (h : ℕ) :
    Cheap _ _ (diagonalAction D V k (2 ^ h)) ((8 * 2 ^ (D.size + V.size)) * scale h) := by
  intro s
  let f := fun x : D.port s ⊕ V.port s → Bool => k s (x ∘ Sum.inl) (x ∘ Sum.inr)
  have H := ((Weight.dense K _ f).prod h).rename
    (Equiv.prodSumDistrib (Fin (2 ^ h)) (D.port s) (V.port s))
  refine H.mono ?_
  rw [Fintype.card_sum, mul_comm (2 ^ h)]
  unfold scale
  have hD := D.card_le s
  have hV := V.card_le s
  have hpow : 2 ^ (Fintype.card (D.port s) + Fintype.card (V.port s)) ≤
      2 ^ (D.size + V.size) * (h + 1) ^ 3 := by
    calc 2 ^ (Fintype.card (D.port s) + Fintype.card (V.port s))
        ≤ 2 ^ (D.size + V.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ (D.size + V.size) * (h + 1) ^ 3 :=
          Nat.le_mul_of_pos_right _ (by positivity)
  calc (8 * 2 ^ (Fintype.card (D.port s) + Fintype.card (V.port s))) * (2 ^ h)
      = (8 * 2 ^ (Fintype.card (D.port s) + Fintype.card (V.port s))) * (2 ^ h) := rfl
    _ ≤ (8 * (2 ^ (D.size + V.size) * (h + 1) ^ 3)) * (2 ^ h) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    _ = (8 * 2 ^ (D.size + V.size)) * (2 ^ h * (h + 1) ^ 3) := by ring

end OAI.LinearAlgebra.MatrixExponent.Protocol.Binary
end

/-! # Tensor products on disjoint families of named bit positions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Binary

open Spectral Classical

variable {K S : Type} [Field K] [Fintype S] [Nonempty S]

def of {X : Type} [Fintype X] (f : (S → X → Bool) → K) : Binary K S :=
  ⟨fun _ => X, f⟩

def join (D V : Binary K S) : Binary K S where
  port s := D.port s ⊕ V.port s
  value x := D.value (fun s j => x s (.inl j)) * V.value (fun s j => x s (.inr j))

theorem raw_coeff (D : Binary K S) (x : ∀ s, D.raw.leg s) : D.raw.coeff x = D.value x :=
  Raw.coeff_ofTable _ D.value x

theorem tensor_of_join (D V : Binary K S) : (D.join V).tensor = D.tensor * V.tensor := by
  apply Tensor.ofRaw_eq
  refine Raw.equiv_coeff (fun s => Equiv.sumArrowEquivProdArrow _ _ Bool) fun x => ?_
  rw [Raw.coeff_mul]
  simp only [raw_coeff]
  rfl

theorem tensor_relabel {D V : Binary K S} (e : ∀ s, V.port s ≃ D.port s)
    (h : ∀ x, D.value x = V.value (fun s j => x s (e s j))) : D.tensor = V.tensor := by
  apply Tensor.ofRaw_eq
  refine Raw.equiv_coeff (fun s => (e s).symm.arrowCongr (Equiv.refl Bool)) fun x => ?_
  simp only [raw_coeff]
  exact h x

private def splitPorts {I : Type} (P : Option I → Type) :
    P none ⊕ (Σ i, P (some i)) ≃ Σ i, P i where
  toFun := Sum.elim (fun j => ⟨none, j⟩) (fun z => ⟨some z.1, z.2⟩)
  invFun
    | ⟨none, j⟩ => .inl j
    | ⟨some i, j⟩ => .inr ⟨i, j⟩
  left_inv := by rintro (x | ⟨i, x⟩) <;> rfl
  right_inv := by rintro ⟨_ | i, x⟩ <;> rfl

theorem tensor_of_product {I : Type} [Fintype I] (D : I → Binary K S) :
    (product D).tensor = ∏ i, (D i).tensor := by
  refine Fintype.induction_empty_option
    (P := fun T => ∀ (D : T → Binary K S), (product D).tensor = ∏ i, (D i).tensor)
    ?_ ?_ ?_ I D
  · intro A B _ e ih V
    let := Fintype.ofEquiv B e.symm
    rw [← e.prod_comp (fun i => (V i).tensor), ← ih (fun i => V (e i))]
    refine tensor_relabel (fun s => Equiv.sigmaCongrLeft (β := fun i => (V i).port s) e) ?_
    exact fun x => (e.prod_comp (fun i => (V i).value (fun s j => x s ⟨i, j⟩))).symm
  · intro V
    rw [Finset.prod_of_isEmpty]
    apply Tensor.ofRaw_eq
    refine Raw.equiv_coeff (fun s =>
      Equiv.ofUnique ((Σ i, (V i).port s) → Bool) Unit) fun x => ?_
    rw [raw_coeff]
    change (∏ i, (V i).value (fun s j => x s ⟨i, j⟩)) = ∑ _ : Unit, ∏ _ : S, (1 : K)
    simp
  · intro A _ ih V
    rw [Fintype.prod_option, ← ih (fun i => V (some i)), ← tensor_of_join]
    refine tensor_relabel (fun s => splitPorts (fun i => (V i).port s)) ?_
    exact fun x => Fintype.prod_option (fun i => (V i).value (fun s j => x s ⟨i, j⟩))

theorem tensor_of_batch (D : Binary K S) (n : ℕ) : (D.batch n).tensor = D.tensor ^ n := by
  calc
    _ = (product (fun _ : Fin n => D)).tensor :=
      tensor_relabel (fun s => Equiv.sigmaEquivProd _ _) (fun _ => rfl)
    _ = _ := by rw [tensor_of_product]; simp

end OAI.LinearAlgebra.MatrixExponent.Protocol.Binary
end

/-! # Local operators on bundles of dyadic width -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Classical

abbrev Lines (h : ℕ) (X : Type) := X → Fin (2 ^ h) → Bool

abbrev Frame (K X Y : Type) := ∀ h, Lines h X → Lines h Y → K

namespace Frame

variable {K X Y Z U V I : Type} [Field K]

def weight (f : Frame K X Y) (h : ℕ) (x : (X ⊕ Y) × Fin (2 ^ h) → Bool) : K :=
  f h (fun i k => x (.inl i, k)) (fun j k => x (.inr j, k))

def Fast (f : Frame K X Y) : Prop :=
  ∃ c : ℕ, ∀ h : ℕ, Install.Weight K (weight f h) (c * Binary.scale h)

def pull (f : Frame K X Y) (i : X → U) (j : Y → V) : Frame K U V :=
  fun h x y => f h (x ∘ i) (y ∘ j)

def product [Fintype I] (f : I → Frame K X Y) : Frame K X Y :=
  fun h x y => ∏ i, f i h x y

def compose [Fintype Y] (f : Frame K X Y) (g : Frame K Y Z) : Frame K X Z :=
  fun h x z => ∑ y, f h x y * g h y z

def diagonal (k : (X → Bool) → (Y → Bool) → K) : Frame K X Y :=
  fun _h x y => ∏ i, k (fun j => x j i) (fun j => y j i)

def keep (K X : Type) [Field K] : Frame K X X :=
  fun _ x y => if x = y then 1 else 0

end Frame
end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # Exact branch indices of a scheduled inventory reduction -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Routing

variable {I E : Type} [DecidableEq I] (L : Finset I) (Q : (I → ℕ) → Intervention I E)

abbrev Branch : ℕ → (I → ℕ) → Type
  | 0, _ => Unit
  | k + 1, z => Σ j : (Q z).choice, Branch k ((Q z).next z j + Stock.copies L 1)

instance finiteBranch : (k : ℕ) → (z : I → ℕ) → Fintype (Branch L Q k z)
  | 0, _ => inferInstanceAs (Fintype Unit)
  | k + 1, z =>
    letI : ∀ j, Fintype (Branch L Q k ((Q z).next z j + Stock.copies L 1)) := fun _ => finiteBranch k _
    inferInstanceAs (Fintype (Σ j : (Q z).choice, Branch L Q k ((Q z).next z j + Stock.copies L 1)))

variable [Fintype I] (Y : I → E → ℕ)

/-- Install the current round's core links before the remaining links.
The terminal supplies for each remaining request are paid separately. -/
def edges : (k : ℕ) → (z : I → ℕ) → Branch L Q k z → E → ℕ
  | 0, z, _ => fun e => ∑ i, Y i e * z i
  | k + 1, z, p => (Q z).core p.1 + edges k ((Q z).next z p.1 + Stock.copies L 1) p.2

theorem edges_cost [Fintype E] {a : I → ℝ} (hc : ∀ i, (∑ e, Y i e : ℕ) ≤ a i)
    {B v : ℝ} {k : ℕ} {z : I → ℕ} (h : Runs L a Q B k z v) (p : Branch L Q k z) :
    v + (∑ e, edges L Q Y k z p e : ℕ) ≤ B := by
  induction k generalizing v z with
  | zero =>
    change v + Stock.total a z ≤ B at h
    refine le_trans ?_ h
    simp only [edges, Finset.sum_comm (s := (Finset.univ : Finset E)), ← Finset.sum_mul,
      Nat.cast_sum, Nat.cast_mul, Stock.total]
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro i _
    rw [mul_comm, ← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg _)
  | succ k ih =>
    have hs := ih (h.2 p.1) p.2
    simpa only [edges, Pi.add_apply, Finset.sum_add_distrib, Nat.cast_add, Intervention.cost,
      add_assoc] using hs

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # Addressing the copies of a substitution -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Layout

open Routing.WordSum

variable {S A X Y : Type} {m z n : ℕ}

def row (hn : n = m * z) : Fin z × Fin m ≃ Fin n :=
  finProdFinEquiv.trans (finCongr (by rw [hn, Nat.mul_comm]))

def addresses (t : A → ℕ) (z : ℕ) : Fin z × Address 1 t ≃ Address z t where
  toFun p := ⟨p.2.1, row (by simp) (p.1, p.2.2)⟩
  invFun p :=
    let yz := (row (m := t p.1 * 1) (z := z) (by simp)).symm p.2
    (yz.1, ⟨p.1, yz.2⟩)
  left_inv p := by obtain ⟨k, a, i⟩ := p; simp
  right_inv p := by obtain ⟨a, i⟩ := p; simp

variable (hn : n = m * z) (t : A → ℕ)

abbrev InPorts (X : Type) (m z : ℕ) := Fin z × (Fin m × X)
abbrev OutPorts (Y : Type) (t : A → ℕ) (m z : ℕ) :=
  Fin z × ((Fin m × A) ⊕ (Σ _ : Address 1 t, Y))

def input (x : InPorts X m z → Bool) (i : Fin n) (j : X) :=
  x (((row hn).symm i).1, ((row hn).symm i).2, j)

def code (x : OutPorts Y t m z → Bool) (i : Fin n) (j : A) :=
  x (((row hn).symm i).1, .inl (((row hn).symm i).2, j))

def supply (x : OutPorts Y t m z → Bool) (i : Address z t) (j : Y) :=
  x (((addresses t z).symm i).1, .inr ⟨((addresses t z).symm i).2, j⟩)

def assemble (u : Fin n → S → A → Bool) (v : Address z t → S → Y → Bool)
    (s : S) (p : OutPorts Y t m z) : Bool :=
  Sum.elim (fun k => u (row hn (p.1, k.1)) s k.2)
    (fun k => v (addresses t z (p.1, k.1)) s k.2) p.2

theorem code_assemble (u : Fin n → S → A → Bool) (v : Address z t → S → Y → Bool) (s : S) :
    code hn t (assemble hn t u v s) = fun i => u i s := by
  funext i j
  simp [code, assemble]

theorem supply_assemble (u : Fin n → S → A → Bool) (v : Address z t → S → Y → Bool) (s : S) :
    supply t (assemble hn t u v s) = fun i => v i s := by
  funext i j
  simp [supply, assemble]

def joined :
    (Fin n → S → A → Bool) × (Address z t → S → Y → Bool) ≃ (S → OutPorts Y t m z → Bool) where
  toFun p := assemble hn t p.1 p.2
  invFun f := (fun i s => code hn t (f s) i, fun j s => supply t (f s) j)
  left_inv p := by simp only [code_assemble, supply_assemble]
  right_inv f := by
    funext s ⟨k, p⟩
    rcases p with ⟨i, j⟩ | ⟨i, j⟩ <;> simp [assemble, code, supply]

end OAI.LinearAlgebra.MatrixExponent.Protocol.Layout
end

/-!
# Supplies for a fixed rounded histogram

The selector is encoded by one indicator bit per letter. Its tensor
is still bounded by the size of the alphabet, since only valid words
occur and all sites see the same word.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Spectral Routing.WordSum Classical Finset

variable {K S A X Y : Type} [Field K] [Fintype S] [Nonempty S]
  [Fintype A] [DecidableEq A] [Fintype X] [Fintype Y]

def encode (a b : A) : Bool := decide (a = b)

def decode (a₀ : A) (x : A → Bool) : A :=
  if h : ∃ a, x a = true then h.choose else a₀

@[simp] theorem decode_encode (a₀ a : A) : decode a₀ (encode a) = a := by
  have h : ∃ b, encode a b = true := ⟨a, by simp [encode]⟩
  rw [decode, dif_pos h]
  exact (of_decide_eq_true h.choose_spec).symm

private theorem prod_delta {I Z : Type} [Fintype I] [DecidableEq Z] (x y : I → Z) :
    (∏ i, if x i = y i then (1 : K) else 0) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · simp [h]
  rw [if_neg h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (if_neg hi)

def selector (K S A : Type) [Field K] [Fintype S] [Fintype A] [DecidableEq A] : Binary K S :=
  Binary.of (fun x : S → A → Bool => ∑ a, if x = fun _ => encode a then 1 else 0)

theorem selector_bound : (selector K S A).tensor ≤ (Fintype.card A : Tensor K S) := by
  rw [← Tensor.diag_eq_natCast A]
  change (Raw.diag K S A).Restricts (selector K S A).raw
  refine ⟨fun _ (x : A → Bool) (a : A) => if x = encode a then 1 else 0, fun x => ?_⟩
  change S → A → Bool at x
  refine (Binary.raw_coeff (selector K S A) x).trans ?_
  change (∑ a, if x = fun _ => encode a then (1 : K) else 0) =
    ∑ a : A, ∏ s, ∑ j : A, (if x s = encode j then 1 else 0) * if j = a then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  exact sum_congr rfl fun a _ => (prod_delta x (fun _ => encode a)).symm

def offer (P : A → (S → Y → Bool) → K) (m : ℕ) (t : A → ℕ) : Binary K S :=
  ((selector K S A).batch m).join (Binary.product fun j : Address 1 t => Binary.of (P j.1))

theorem offer_bound (P : A → (S → Y → Bool) → K) (m : ℕ) (t : A → ℕ) :
    (offer P m t).tensor ≤ (Fintype.card A : Tensor K S) ^ m * ∏ a, (Binary.of (P a)).tensor ^ t a := by
  let : MulLeftMono (Tensor K S) := ⟨fun c a b h => Tensor.mul_le_mul_left _ _ _ h⟩
  rw [offer, Binary.tensor_of_join, Binary.tensor_of_batch, Binary.tensor_of_product,
    Fintype.prod_sigma]
  simp only [prod_const, card_univ, Fintype.card_fin, mul_one]
  exact mul_le_mul_left (pow_le_pow_left' selector_bound m) _

variable {m z n : ℕ} (hn : n = m * z)

omit [Nonempty S] [Fintype S] in
theorem demand_value (T : (S → X → Bool) → K) (x : S → Layout.InPorts X m z → Bool) :
    (((Binary.of T).batch m).batch z).value x =
      ∏ i, T (fun s => Layout.input hn (x s) i) := by
  rw [← (Layout.row hn).prod_comp, Fintype.prod_prod_type]
  change (∏ i : Fin z, ∏ j : Fin m, T (fun s k => x s (i, j, k))) = _
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  congr 1
  funext s k
  simp [Layout.input]

omit [Nonempty S] in
theorem offer_value (P : A → (S → Y → Bool) → K) (t : A → ℕ)
    (u : Fin n → S → A → Bool) (v : Address z t → S → Y → Bool) :
    ((offer P m t).batch z).value (Layout.assemble hn t u v) =
      (∑ w : Fin n → A, if u = fun i _ => encode (w i) then (1 : K) else 0) *
      ∏ j, P j.1 (v j) := by
  have h : (∏ i : Fin n, (selector K S A).value (u i)) =
      ∑ w : Fin n → A, if u = fun i _ => encode (w i) then (1 : K) else 0 := by
    change (∏ i : Fin n, ∑ a, if u i = fun _ => encode a then (1 : K) else 0) = _
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun w _ => prod_delta u (fun i _ => encode (w i))
  rw [← h, ← (Layout.row hn).prod_comp, ← (Layout.addresses t z).prod_comp,
    Fintype.prod_prod_type, Fintype.prod_prod_type, ← prod_mul_distrib]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # Local implementation of a word of selectors -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Classical Routing Routing.WordSum

variable {K S A X Y : Type} [Field K] [Fintype S] [Nonempty S]
  [Fintype A] [DecidableEq A] [Fintype X] [Fintype Y] {n m z : ℕ}

variable (T : (S → X → Bool) → K) (P : A → (S → Y → Bool) → K)
  (L : A → S → (X → Bool) → (Y → Bool) → K) (U : A → S → (Y → Bool) → K)
  (a₀ : A) (hn : n = m * z) (t : A → ℕ)

def wordAction : Binary.Action (((Binary.of T).batch m).batch z) ((offer P m t).batch z) :=
  fun s x y =>
    let w := fun i => decode a₀ (Layout.code hn t y i)
    (if profile a₀ m z w = t then 1 else 0) *
      factor L U z w t s (Layout.input hn x) (Layout.supply t y)

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # Coefficient identity for the scaled local maps -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Classical Routing Routing.WordSum Finset

variable {K S A X Y : Type} [Field K] [Fintype S] [Nonempty S]
  [Fintype A] [DecidableEq A] [Fintype X] [Fintype Y] {n m z : ℕ}

private theorem sum_codes {I J W : Type} [Fintype I] [Fintype J] [Fintype W] [DecidableEq I]
    (u : W → I) (f : I → J → K) (g : J → K) :
    (∑ i, ∑ j, f i j * ((∑ w, if i = u w then 1 else 0) * g j)) =
        ∑ w, ∑ j, f (u w) j * g j := by
  rw [sum_comm, sum_comm (s := (univ : Finset W))]
  apply sum_congr rfl
  intro j _
  simp only [sum_mul, mul_sum, ite_mul, mul_ite, one_mul, zero_mul, mul_zero]
  rw [sum_comm]
  simp

variable (T : (S → X → Bool) → K) (P : A → (S → Y → Bool) → K)
  (L : A → S → (X → Bool) → (Y → Bool) → K) (U : A → S → (Y → Bool) → K)
  (a₀ : A) (hn : n = m * z) (t : A → ℕ)

private theorem word_act (x : S → Layout.InPorts X m z → Bool) :
    Binary.act _ _ (wordAction T P L U a₀ hn t) x =
      ∑ w : Fin n → A, if profile a₀ m z w = t then
        ∑ y : Address z t → S → Y → Bool,
          (∏ s, factor L U z w t s (Layout.input hn (x s)) (fun i => y i s)) *
            ∏ i, P i.1 (y i) else 0 := by
  let f (u : Fin n → S → A → Bool) (v : Address z t → S → Y → Bool) :=
    ∏ s, wordAction T P L U a₀ hn t s (x s) (Layout.assemble hn t u v s)
  let g (v : Address z t → S → Y → Bool) := ∏ i, P i.1 (v i)
  let code (w : Fin n → A) : Fin n → S → A → Bool := fun i _ => encode (w i)
  have he : Binary.act _ _ (wordAction T P L U a₀ hn t) x =
      ∑ u, ∑ v, f u v * ((∑ w, if u = code w then 1 else 0) * g v) := by
    let e : _ ≃ ((offer P m t).batch z).Assign := Layout.joined hn t
    unfold Binary.act
    rw [← e.sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    exact congrArg (f u v * ·) (offer_value hn P t u v)
  rw [he, sum_codes]
  apply sum_congr rfl
  intro w _
  have key (v : Address z t → S → Y → Bool) (s : S) :
      wordAction T P L U a₀ hn t s (x s) (Layout.assemble hn t (code w) v s) =
        (if profile a₀ m z w = t then 1 else 0) *
          factor L U z w t s (Layout.input hn (x s)) (fun i => v i s) := by
    simp only [wordAction, Layout.code_assemble, Layout.supply_assemble, code, decode_encode]
  by_cases hh : profile a₀ m z w = t
  · rw [if_pos hh]
    apply sum_congr rfl
    intro v _
    unfold f
    simp only [key, if_pos hh, one_mul, g]
  · rw [if_neg hh]
    apply sum_eq_zero
    intro v _
    have hv : f (code w) v = 0 := by
      apply prod_eq_zero (mem_univ (Classical.arbitrary S))
      rw [key, if_neg hh, zero_mul]
    rw [hv, zero_mul]

theorem word_exact (hz : 0 < z)
    (hT : ∀ x, T x = ∑ a, ∑ y, (∏ s, L a s (x s) (y s)) * P a y)
    (hU : ∀ a, ∑ y, (∏ s, U a s (y s)) * P a y = 1)
    (x : (((Binary.of T).batch m).batch z).Assign) :
    (((Binary.of T).batch m).batch z).value x =
      ∑ t : ↥(histograms A (m + Fintype.card A)),
        Binary.act _ _ (wordAction T P L U a₀ hn t.val) x := by
  change S → Layout.InPorts X m z → Bool at x
  refine (demand_value hn T x).trans ((expand P L U hU T hT a₀ hn hz _).trans ?_)
  exact sum_congr rfl fun t _ => (word_act T P L U a₀ hn t.val x).symm

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # Uniform implementation cost of a scaled word action -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Classical Install Routing Routing.WordSum

variable {K S A X Y : Type}

/-- The word input and the two protocol ports name the same bits. -/
private def ports {k m z : ℕ} (hn : 2 ^ k = m * z) (t : A → ℕ) :
    Input A X Y k z t ≃ Layout.InPorts X m z ⊕ Layout.OutPorts Y t m z where
  toFun
    | .inl (i, .inl a) =>
      let j := (Layout.row hn).symm i
      .inr (j.1, .inl (j.2, a))
    | .inl (i, .inr x) =>
      let j := (Layout.row hn).symm i
      .inl (j.1, j.2, x)
    | .inr (i, y) =>
      let j := (Layout.addresses t z).symm i
      .inr (j.1, .inr ⟨j.2, y⟩)
  invFun
    | .inl (j, i, x) => .inl (Layout.row hn (j, i), .inr x)
    | .inr (j, .inl (i, a)) => .inl (Layout.row hn (j, i), .inl a)
    | .inr (j, .inr ⟨i, y⟩) => .inr (Layout.addresses t z (j, i), y)
  left_inv
    | .inl (i, .inl a) => by simp
    | .inl (i, .inr x) => by simp
    | .inr (i, y) => by simp
  right_inv
    | .inl (j, i, x) => by simp
    | .inr (j, .inl (i, a)) => by simp
    | .inr (j, .inr ⟨i, y⟩) => by simp

private theorem shift_scale (b h : ℕ) : scale (b + h) ≤ scale b * Binary.scale h := by
  unfold scale Binary.scale
  rw [pow_add, mul_mul_mul_comm, ← mul_pow]
  gcongr
  nlinarith

variable [Field K] [Fintype S] [Fintype A] [DecidableEq A] [Fintype X] [Fintype Y]
  (T : (S → X → Bool) → K) (P : A → (S → Y → Bool) → K)
  (L : A → S → (X → Bool) → (Y → Bool) → K) (U : A → S → (Y → Bool) → K) (a₀ : A)

/-- The constants may depend on the block and the alphabets. The same
bound holds for every additional dyadic power and rounded profile. -/
theorem word_cheap (b : ℕ) (hb : Fintype.card A ≤ 2 ^ b) :
    ∃ c : ℕ, ∀ h : ℕ, ∀ t : ↥(histograms A (2 ^ b + Fintype.card A)),
      Binary.Cheap _ _ (wordAction T P L U a₀ (pow_add 2 b h) t.val) (c * Binary.scale h) := by
  obtain ⟨M, hM⟩ := work_size (A := A) (R := A) (B := X) (C := Y)
  obtain ⟨N, hN⟩ := factor_net L U (decode a₀)
  obtain ⟨Q, hQ⟩ := check_net (K := K) a₀ (decode a₀)
  let c := 6 * M + 2 * Fintype.card A + Q + N
  refine ⟨c * scale b, fun h t s => ?_⟩
  let k := b + h
  let z := 2 ^ h
  have hn : 2 ^ k = 2 ^ b * z := pow_add 2 b h
  have ht (a) : t.val a * z ≤ 2 ^ (k + 1) := by
    have hta : t.val a ≤ 2 ^ b + Fintype.card A :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans_eq
        (mem_histograms.mp t.property)
    rw [pow_succ, hn]
    calc
      _ ≤ (2 ^ b + 2 ^ b) * z := Nat.mul_le_mul_right z (hta.trans (Nat.add_le_add_left hb _))
      _ = _ := by ring
  let I := Input A X Y k z t.val
  let e (j : Row k × A) : I := .inl (j.1, .inl j.2)
  have test := (hQ k (2 ^ b) z hn (by positivity) t).pull e
  have net := (test.mul (hN k z t.val ht s)).rename (ports hn t.val)
  refine net.mono (le_trans (b := c * scale k) ?_ ?_)
  · have hi : Fintype.card I ≤ M * scale k :=
      (Fintype.card_le_of_injective Sum.inl Sum.inl_injective).trans (hM k z t.val ht)
    change 5 * Fintype.card I + (Fintype.card I + 2 * Fintype.card (Row k × A) +
      Q * 2 ^ k * (k + 1)) + N * 2 ^ k * (k + 1) ^ 3 ≤ c * scale k
    rw [Fintype.card_prod, Fintype.card_fin]
    unfold c
    unfold scale at hi ⊢
    ring_nf at hi ⊢
    omega
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (shift_scale b h)

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # A rounded substitution has a uniformly fast local implementation -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Spectral Routing Classical Finset

variable {K S A X Y : Type} [Field K] [Fintype S] [Nonempty S]
  [Fintype A] [DecidableEq A] [Fintype X] [Fintype Y]

private theorem scalar (P : (S → Y → Bool) → K) (hP : 1 ≤ (Binary.of P).tensor) :
    ∃ U : S → (Y → Bool) → K, ∑ y, (∏ s, U s (y s)) * P y = 1 := by
  change (Binary.of P).raw.Restricts 1 at hP
  obtain ⟨U, h⟩ := (Raw.restricts_iff _ _).mp hP
  refine ⟨fun s => U s (), ?_⟩
  have he := h (fun _ => ())
  have h1 : (1 : Raw K S).coeff (fun _ => ()) = 1 := by
    change (∑ _ : Unit, ∏ _ : S, (1 : K)) = 1
    simp
  rw [h1] at he
  refine (sum_congr rfl fun y _ => ?_).trans he.symm
  exact congrArg _ (Binary.raw_coeff (Binary.of P) y).symm

theorem word_scalable (T : (S → X → Bool) → K) (P : A → (S → Y → Bool) → K) (a₀ : A)
    (hT : (Binary.of T).tensor ≤ ∑ a, (Binary.of (P a)).tensor)
    (hP : ∀ a, 1 ≤ (Binary.of (P a)).tensor) (b : ℕ) (hb : Fintype.card A ≤ 2 ^ b) :
    Binary.Scalable ((Binary.of T).batch (2 ^ b))
      (fun t : ↥(histograms A (2 ^ b + Fintype.card A)) => offer P (2 ^ b) t.val) := by
  obtain ⟨L, hL⟩ := (Binary.sum_action (Binary.of T) (fun a => Binary.of (P a))).mp hT
  choose U hU using fun a => scalar (P a) (hP a)
  obtain ⟨c, hc⟩ := word_cheap T P L U a₀ b hb
  exact ⟨c, fun h => ⟨fun t => wordAction T P L U a₀ (pow_add 2 b h) t.val,
    hc h, word_exact T P L U a₀ (pow_add 2 b h) (by positivity) hL hU⟩⟩

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Protocol.Alignment -/

/-!
# Named tensor requests

Each slot belongs to one site. Relocating a presentation changes only
the owner map, retaining slot names and the underlying coefficients.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Classical

structure Board (K S : Type) where
  slot : Type
  [finiteSlot : Fintype slot]
  owner : slot → S
  value : (slot → Bool) → K

attribute [instance] Board.finiteSlot

namespace Board

variable {K S T I : Type} (D : Board K S)

abbrev localPort (s : S) := {i : D.slot // D.owner i = s}

def binary : Binary K S where
  port s := D.localPort s
  value x := D.value (fun i => x (D.owner i) ⟨i, rfl⟩)

def move (f : S → T) : Board K T where
  slot := D.slot
  owner := f ∘ D.owner
  value := D.value

def ofBinary [Fintype S] (A : Binary K S) : Board K S where
  slot := Σ s, A.port s
  owner := Sigma.fst
  value x := A.value (fun s i => x ⟨s, i⟩)

variable [Field K]

def tensor [Fintype S] [Nonempty S] : Spectral.Tensor K S := D.binary.tensor

def link (K : Type) [Field K] (a b : S) : Board K S where
  slot := Bool
  owner i := if i then b else a
  value x := if x false = x true then 1 else 0

def union [Fintype I] (A : I → Board K S) : Board K S where
  slot := Σ i, (A i).slot
  owner x := (A x.1).owner x.2
  value x := ∏ i, (A i).value (fun j => x ⟨i, j⟩)

def orders [Fintype I] (A : I → Board K S) (z : I → ℕ) : Board K S :=
  union (fun i : Σ i, Fin (z i) => A i.1)

end Board
end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # Local coordinates of orders indexed by kind and ordinal -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

variable {K S S' I I' : Type}

abbrev Pin (T : I → Board K S) (s : S) := Σ i, (T i).localPort s

namespace Pin

variable {T : I → Board K S} {T' : I' → Board K S'} {s : S} {s' : S'}

def Same (e : Pin T s ≃ Pin T' s') (z : I → ℕ) (z' : I' → ℕ) : Prop :=
  ∀ i, z i.1 = z' (e i).1

variable [Field K] [Fintype I] [Fintype I'] {z : I → ℕ} {z' : I' → ℕ}

def atCopy (i : Pin T s) (j : Fin (z i.1)) : (Board.orders T z).localPort s :=
  ⟨⟨⟨i.1, j⟩, i.2.1⟩, i.2.2⟩

def slots (T : I → Board K S) (s : S) (z : I → ℕ) :
    (Σ i : Pin T s, Fin (z i.1)) ≃ (Board.orders T z).localPort s where
  toFun x := atCopy x.1 x.2
  invFun p := ⟨⟨p.1.1.1, ⟨p.1.2, p.2⟩⟩, p.1.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem exists_atCopy (p : (Board.orders T z).localPort s) :
    ∃ (i : Pin T s) (j : Fin (z i.1)), atCopy i j = p := by
  obtain ⟨⟨i, j⟩, h⟩ := (slots T s z).surjective p
  exact ⟨i, j, h⟩

def lift (e : Pin T s ≃ Pin T' s') (hz : Same e z z') :
    (Board.orders T z).localPort s ≃ (Board.orders T' z').localPort s' :=
  (slots T s z).symm.trans ((Equiv.sigmaCongr e fun i => finCongr (hz i)).trans (slots T' s' z'))

theorem lift_atCopy (e : Pin T s ≃ Pin T' s') (hz : Same e z z')
    (i : Pin T s) (j : Fin (z i.1)) :
    lift e hz (atCopy i j) = atCopy (e i) (Fin.cast (hz i) j) := rfl

end Pin
end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # Fast local maps are stable under wiring, products, and contraction -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Frame

open Classical Install Binary

variable {K X Y Z U V I : Type} [Field K] [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype U] [Fintype V] [Fintype I]

private theorem scale_ge (h : ℕ) : 2 ^ h ≤ scale h :=
  Nat.le_mul_of_pos_right _ (by positivity)

theorem Fast.pull {f : Frame K X Y} (hf : Fast f) (i : X → U) (j : Y → V) :
    Fast (f.pull i j) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨Fintype.card (U ⊕ V) + 2 * Fintype.card (X ⊕ Y) + c, fun h => ?_⟩
  apply ((hc h).pull (Prod.map (Sum.map i j) id)).mono
  simp only [Fintype.card_prod, Fintype.card_fin, add_mul, mul_assoc]
  gcongr <;> exact scale_ge h

theorem Fast.product {f : I → Frame K X Y} (hf : ∀ i, Fast (f i)) :
    Fast (product f) := by
  choose c hc using hf
  let m := Finset.univ.sup c
  refine ⟨Fintype.card (X ⊕ Y) + Fintype.card I * (5 * Fintype.card (X ⊕ Y) + m), fun h => ?_⟩
  have k (i) : Weight K (weight (f i) h) (m * scale h) :=
    (hc i h).mono (Nat.mul_le_mul_right _ (Finset.le_sup (Finset.mem_univ i)))
  apply (Weight.finite_product _ k).mono
  simp only [Fintype.card_prod, Fintype.card_fin, add_mul, mul_assoc]
  gcongr <;> exact scale_ge h

theorem Fast.mul {f g : Frame K X Y} (hf : Fast f) (hg : Fast g) :
    Fast (fun h x y => f h x y * g h x y) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨5 * Fintype.card (X ⊕ Y) + c + d, fun h => ?_⟩
  apply ((hc h).mul (hd h)).mono
  simp only [Fintype.card_prod, Fintype.card_fin, add_mul, mul_assoc]
  gcongr
  exact scale_ge h

theorem Fast.compose {f : Frame K X Y} {g : Frame K Y Z} (hf : Fast f) (hg : Fast g) :
    Fast (f.compose g) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨10 * Fintype.card X + 12 * Fintype.card Y + 10 * Fintype.card Z + c + d, fun h => ?_⟩
  let N := Fin (2 ^ h)
  let i : (X ⊕ Y) × N → (X ⊕ Z) × N ⊕ Y × N
    | (.inl x, k) => .inl (.inl x, k)
    | (.inr y, k) => .inr (y, k)
  let j : (Y ⊕ Z) × N → (X ⊕ Z) × N ⊕ Y × N
    | (.inl y, k) => .inr (y, k)
    | (.inr z, k) => .inl (.inr z, k)
  have H := (((hc h).pull i).mul ((hd h).pull j)).sum_out
  let : DecidableEq (Y × N) := Classical.decEq _
  have e (x : (X ⊕ Z) × N → Bool) :
      (∑ y : Y × N → Bool, weight f h (Sum.elim x y ∘ i) * weight g h (Sum.elim x y ∘ j)) =
        weight (f.compose g) h x :=
    (Equiv.curry Y N Bool).sum_comp (fun y =>
      f h (fun j k => x (.inl j, k)) y * g h y (fun j k => x (.inr j, k)))
  rw [← funext e]
  apply H.mono
  simp only [N, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith only [Nat.mul_le_mul_left (10 * Fintype.card X + 12 * Fintype.card Y + 10 * Fintype.card Z)
    (scale_ge h)]

theorem fast_diagonal (k : (X → Bool) → (Y → Bool) → K) : Fast (diagonal k) := by
  let f (x : X ⊕ Y → Bool) := k (x ∘ Sum.inl) (x ∘ Sum.inr)
  refine ⟨8 * 2 ^ Fintype.card (X ⊕ Y), fun h => ?_⟩
  apply (((Weight.dense K _ f).prod h).rename (Equiv.prodComm _ _)).mono
  rw [mul_comm (2 ^ h)]
  exact Nat.mul_le_mul_left _ (scale_ge h)

theorem fast_keep (K X : Type) [Field K] [Fintype X] : Fast (keep K X) := by
  let k (x y : X → Bool) := if x = y then (1 : K) else 0
  suffices keep K X = diagonal k by rw [this]; exact fast_diagonal k
  funext h x y
  by_cases e : x = y
  · simp [keep, diagonal, k, e]
  rw [keep, if_neg e]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp e
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  symm
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  exact if_neg (fun he => hj (congrFun he i))

end OAI.LinearAlgebra.MatrixExponent.Protocol.Frame
end

/-!
# Exact local expansions of named boards

An expansion exposes every local matrix. Its equation sums first
over the common choice and then over all independent supply slots.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Board

open Classical

variable {K S I : Type} [Field K] [Fintype S]
  (D V : Board K S)

def eval (h : ℕ) (x : Lines h D.slot) : K :=
  ∏ i : Fin (2 ^ h), D.value (fun j => x j i)

def view {h : ℕ} (s : S) (x : Lines h D.slot) : Lines h (D.localPort s) :=
  x ∘ Subtype.val

def fibers (h : ℕ) : Lines h D.slot ≃ ((s : S) → Lines h (D.localPort s)) where
  toFun x s := D.view s x
  invFun x j := x (D.owner j) ⟨j, rfl⟩
  left_inv _ := rfl
  right_inv x := by funext s ⟨j, hj⟩; subst s; rfl

abbrev Kernel := ∀ s, Frame K (D.localPort s) (V.localPort s)

def Kernel.prod (k : Kernel D V) (h : ℕ) (x : Lines h D.slot) (y : Lines h V.slot) :=
  ∏ s, k s h (D.view s x) (V.view s y)

structure Expansion [Fintype I] (V : I → Board K S) where
  kernel : ∀ i, Kernel D (V i)
  fast : ∀ i s, Frame.Fast (kernel i s)
  identity : ∀ h x, D.eval h x = ∑ i, ∑ y, Kernel.prod D (V i) (kernel i) h x y * (V i).eval h y

def binaryLines (h : ℕ) : Lines h D.slot ≃ (D.binary.batch (2 ^ h)).Assign where
  toFun x _ p := x p.2.val p.1
  invFun y j i := y (D.owner j) (i, ⟨j, rfl⟩)
  left_inv _ := rfl
  right_inv y := by funext s ⟨i, j, hj⟩; subst s; rfl

/-- Compile the selected scaler only for a fixed local shape. -/
def realize [Fintype I] (V : I → Board K S)
    (h : Binary.Scalable D.binary (fun i => (V i).binary)) : Expansion D V := by
  let c := h.choose
  let k (d : ℕ) := (h.choose_spec d).choose
  have hk (d : ℕ) := (h.choose_spec d).choose_spec
  let f (i : I) : Kernel D (V i) := fun s d x y =>
    k d i s (fun j => x j.2 j.1) (fun j => y j.2 j.1)
  refine ⟨f, ?_, ?_⟩
  · intro i s
    refine ⟨c, fun d => ?_⟩
    let e := (Equiv.prodSumDistrib (Fin (2 ^ d)) (D.localPort s) ((V i).localPort s)).symm.trans
      (Equiv.prodComm _ _)
    exact ((hk d).1 i s).rename e
  · intro d x
    have he := (hk d).2 (D.binaryLines d x)
    refine he.trans (Finset.sum_congr rfl fun i _ => ?_)
    unfold Binary.act
    rw [← ((V i).binaryLines d).sum_comp]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Protocol.Board
end

/-! # Composing exact board expansions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Board

open Classical Finset

variable {K S I : Type} [Field K] [Fintype S] [Fintype I]

section Sequential

variable {D V W : Board K S}

theorem compose_prod (f : Kernel D V) (g : Kernel V W) (h : ℕ)
    (x : Lines h D.slot) (y : Lines h W.slot) :
    Kernel.prod D W (fun s => Frame.compose (f s) (g s)) h x y =
      ∑ z : Lines h V.slot, Kernel.prod D V f h x z * Kernel.prod V W g h z y := by
  let L (s : S) (v : Lines h (V.localPort s)) := f s h (D.view s x) v * g s h v (W.view s y)
  have eq : Kernel.prod D W (fun s => Frame.compose (f s) (g s)) h x y = ∏ s, ∑ v, L s v := by
    apply prod_congr rfl
    intro s _
    exact sum_congr (by ext; simp) fun _ _ => rfl
  rw [eq, Fintype.prod_sum, ← (V.fibers h).sum_comp]
  unfold Kernel.prod L
  exact sum_congr rfl fun _ _ => prod_mul_distrib

variable {J : I → Type} [∀ i, Fintype (J i)]
  {P : I → Board K S} {Q : ∀ i, J i → Board K S}

def Expansion.comp (a : Expansion D P) (b : ∀ i, Expansion (P i) (Q i)) :
    Expansion D (fun j : Σ i, J i => Q j.1 j.2) where
  kernel j s := Frame.compose (a.kernel j.1 s) ((b j.1).kernel j.2 s)
  fast j s := (a.fast j.1 s).compose ((b j.1).fast j.2 s)
  identity h x := by
    rw [a.identity, Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    simp only [compose_prod, sum_mul, (b i).identity, mul_sum, mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm

end Sequential

section Parallel

variable {A : I → Type} [∀ i, Fintype (A i)]
  (D : I → Board K S)

def component (s : S) (i : I) (j : (D i).localPort s) : (union D).localPort s :=
  ⟨⟨i, j.1⟩, j.2⟩

def parts (h : ℕ) : Lines h (union D).slot ≃ (∀ i, Lines h (D i).slot) where
  toFun x i j := x ⟨i, j⟩
  invFun x j := x j.1 j.2
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype S] in
theorem eval_union (h : ℕ) (x : Lines h (union D).slot) :
    (union D).eval h x = ∏ i, (D i).eval h (parts D h x i) :=
  prod_comm

variable {D} {V : ∀ i, A i → Board K S} (a : ∀ i, Expansion (D i) (V i))

def Expansion.parallel [DecidableEq I] :
    Expansion (union D) (fun c : ∀ i, A i => union fun i => V i (c i)) where
  kernel c s := Frame.product fun i => Frame.pull ((a i).kernel (c i) s)
    (component D s i) (component (fun i => V i (c i)) s i)
  fast c s := Frame.Fast.product (fun i => ((a i).fast (c i) s).pull _ _)
  identity h x := by
    rw [eval_union]
    simp_rw [(a _).identity]
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro c _
    rw [Fintype.prod_sum, ← (parts (fun i => V i (c i)) h).sum_comp]
    apply sum_congr rfl
    intro y _
    rw [prod_mul_distrib, eval_union]
    apply congrArg₂ (· * ·) _ rfl
    unfold Kernel.prod Frame.product
    exact prod_comm

end Parallel
end OAI.LinearAlgebra.MatrixExponent.Protocol.Board
end

/-!
# Port bijections for inventories of boards

These bijections preserve the owner of every bit and the entire tensor
on those bits. They do not introduce local linear maps.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Board

open Routing

variable {K S I J : Type}

/-- Change only the names of the bit positions. -/
structure Rename (D V : Board K S) where
  eqv : D.slot ≃ V.slot
  owner_eq : ∀ i, V.owner (eqv i) = D.owner i
  value_eq : ∀ x, D.value (x ∘ eqv) = V.value x

def join [Field K] (D V : Board K S) : Board K S where
  slot := D.slot ⊕ V.slot
  owner := Sum.elim D.owner V.owner
  value x := D.value (x ∘ Sum.inl) * V.value (x ∘ Sum.inr)

namespace Rename

variable {D V W X : Board K S}

def refl (D : Board K S) : Rename D D := ⟨.refl _, fun _ => rfl, fun _ => rfl⟩

def trans (h : Rename D V) (k : Rename V W) : Rename D W where
  eqv := h.eqv.trans k.eqv
  owner_eq i := (k.owner_eq _).trans (h.owner_eq i)
  value_eq x := (h.value_eq (x ∘ k.eqv)).trans (k.value_eq x)

def symm (h : Rename D V) : Rename V D where
  eqv := h.eqv.symm
  owner_eq i := by rw [← h.owner_eq, Equiv.apply_symm_apply]
  value_eq x := by rw [← h.value_eq]; simp [Function.comp_def]

variable [Field K]

def join (h : Rename D V) (k : Rename W X) : Rename (D.join W) (V.join X) where
  eqv := h.eqv.sumCongr k.eqv
  owner_eq := by rintro (i | j); exact h.owner_eq i; exact k.owner_eq j
  value_eq x := congrArg₂ (· * ·) (h.value_eq (x ∘ Sum.inl)) (k.value_eq (x ∘ Sum.inr))

def union [Fintype I] {D V : I → Board K S} (h : ∀ i, Rename (D i) (V i)) :
    Rename (Board.union D) (Board.union V) where
  eqv := Equiv.sigmaCongrRight (fun i => (h i).eqv)
  owner_eq i := (h i.1).owner_eq i.2
  value_eq x := Finset.prod_congr rfl (fun i _ => (h i).value_eq (fun j => x ⟨i, j⟩))

end Rename

variable [Field K] [Fintype I] [Fintype J]

def union_equiv (D : J → Board K S) (e : I ≃ J) : Rename (union (D ∘ e)) (union D) where
  eqv := Equiv.sigmaCongrLeft (β := fun i => (D i).slot) e
  owner_eq _ := rfl
  value_eq x := e.prod_comp (fun i => (D i).value (fun j => x ⟨i, j⟩))

def union_sigma {P : I → Type} [∀ i, Fintype (P i)] (D : (i : I) → P i → Board K S) :
    Rename (union (fun j : Σ i, P i => D j.1 j.2)) (union (fun i => union (D i))) where
  eqv := Equiv.sigmaAssoc (fun i j => (D i j).slot)
  owner_eq _ := rfl
  value_eq x := Fintype.prod_sigma (fun j : Σ i, P i =>
    (D j.1 j.2).value (fun k => x ⟨j.1, ⟨j.2, k⟩⟩))

def union_split (D : I ⊕ J → Board K S) :
    Rename (union D) ((union (D ∘ Sum.inl)).join (union (D ∘ Sum.inr))) where
  eqv := Equiv.sumSigmaDistrib (fun i => (D i).slot)
  owner_eq := by rintro ⟨i | j, k⟩ <;> rfl
  value_eq x := Fintype.prod_sum_type _

def union_join (D V : I → Board K S) :
    Rename (union (fun i => (D i).join (V i))) ((union D).join (union V)) where
  eqv := Equiv.sigmaSumDistrib (fun i => (D i).slot) (fun i => (V i).slot)
  owner_eq := by rintro ⟨i, j | k⟩ <;> rfl
  value_eq _ := Finset.prod_mul_distrib

def union_swap (D : I → J → Board K S) :
    Rename (union (fun i => union (D i))) (union (fun j => union (fun i => D i j))) where
  eqv := {
    toFun := fun x => ⟨x.2.1, ⟨x.1, x.2.2⟩⟩
    invFun := fun x => ⟨x.2.1, ⟨x.1, x.2.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  owner_eq _ := rfl
  value_eq _ := Finset.prod_comm

def orders_union (T : I → Board K S) (z : I → ℕ) :
    Rename (orders T z) (union (fun i => union (fun _ : Fin (z i) => T i))) :=
  union_sigma (fun i (_ : Fin (z i)) => T i)

def orders_add (T : I → Board K S) (x y : I → ℕ) :
    Rename (orders T (fun i => x i + y i)) ((orders T x).join (orders T y)) := by
  let D (i : I) (_ : Fin (x i) ⊕ Fin (y i)) := T i
  let e i := (union_equiv (D i) finSumFinEquiv.symm).trans (union_split (D i))
  exact (orders_union T _).trans <| (Rename.union e).trans <|
    (union_join _ _).trans ((orders_union T x).symm.join (orders_union T y).symm)

def orders_sum (T : I → Board K S) (z : J → I → ℕ)
    (e : ∀ i, Fin (∑ j, z j i) ≃ Σ j, Fin (z j i)) :
    Rename (orders T (fun i => ∑ j, z j i)) (union (fun j => orders T (z j))) := by
  let r (i : I) := (union_equiv (fun _ => T i) (e i)).trans
    (union_sigma (fun j (_ : Fin (z j i)) => T i))
  exact (orders_union T _).trans <| (Rename.union r).trans <|
    (union_swap _).trans (Rename.union fun j => (orders_union T (z j)).symm)

def orders_split (T : I ⊕ J → Board K S) (z : I ⊕ J → ℕ) :
    Rename (orders T z)
      ((orders (T ∘ Sum.inl) (z ∘ Sum.inl)).join (orders (T ∘ Sum.inr) (z ∘ Sum.inr))) :=
  (orders_union T z).trans <| (union_split _).trans
    ((orders_union _ _).symm.join (orders_union _ _).symm)

private def collectEquiv [DecidableEq I] (g : J → I) (hg : Function.Injective g) (z : J → ℕ) :
    (Σ j, Fin (z j)) ≃ Σ i, Fin (Stock.collect g z i) := by
  let f (p : Σ j, Fin (z j)) : Σ i, Fin (Stock.collect g z i) :=
    ⟨g p.1, Fin.cast (Stock.collect_inj hg z p.1).symm p.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨j, a⟩ ⟨k, b⟩ h
    have hj : j = k := hg (congrArg Sigma.fst h)
    subst k
    have hab : a = b := Fin.ext (congrArg (fun p => p.2.val) h)
    rw [hab]
  · rintro ⟨i, a⟩
    obtain ⟨j, rfl, _⟩ := Stock.collect_nonzero (Nat.ne_of_gt a.pos)
    exact ⟨⟨j, Fin.cast (Stock.collect_inj hg z j) a⟩, rfl⟩

def orders_collect [DecidableEq I] (T : I → Board K S) (g : J → I)
    (hg : Function.Injective g) (z : J → ℕ) :
    Rename (orders T (Stock.collect g z)) (orders (T ∘ g) z) :=
  (union_equiv (fun p : Σ i, Fin (Stock.collect g z i) => T p.1) (collectEquiv g hg z)).symm

end OAI.LinearAlgebra.MatrixExponent.Protocol.Board
end

/-! # Relocation, reindexing, and unchanged slots in local expansions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Board

open Classical

variable {K S T I : Type} {D D' : Board K S} {V V' : I → Board K S}

def Rename.local (e : Rename D D') (s : S) : D.localPort s → D'.localPort s :=
  fun i => ⟨e.eqv i, (e.owner_eq i).trans i.property⟩

variable [Field K]

theorem Rename.eval_eq (e : Rename D D') (n : ℕ) (x : Lines n D'.slot) :
    D.eval n (x ∘ e.eqv) = D'.eval n x :=
  Finset.prod_congr rfl fun i _ => e.value_eq (fun j => x j i)

variable [Fintype S] [Fintype I]

def Expansion.rename (h : Expansion D V) (e : Rename D D') (g : ∀ i, Rename (V i) (V' i)) :
    Expansion D' V' where
  kernel i s := (h.kernel i s).pull (e.local s) ((g i).local s)
  fast i s := (h.fast i s).pull _ _
  identity n x := by
    rw [← e.eval_eq, h.identity]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ((g i).eqv.symm.arrowCongr (Equiv.refl (Fin (2 ^ n) → Bool))).sum_comp]
    exact Finset.sum_congr rfl fun y _ => congrArg _ ((g i).eval_eq n y)

def movePort (D : Board K S) (f : S → T) {t : T} (s : {s // f s = t}) :
    D.localPort s → (D.move f).localPort t :=
  fun i => ⟨i.val, (congrArg f i.property).trans s.property⟩

def Expansion.place [Fintype T] (h : Expansion D V) (f : S → T) :
    Expansion (D.move f) (fun i => (V i).move f) where
  kernel i t := Frame.product fun s : {s // f s = t} =>
    (h.kernel i s).pull (D.movePort f s) ((V i).movePort f s)
  fast i t := Frame.Fast.product fun s => (h.fast i s).pull _ _
  identity n x := by
    refine (h.identity n x).trans (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun y _ => ?_)
    exact congrArg (· * (V i).eval n y)
      (Fintype.prod_fiberwise f (fun s => h.kernel i s n (D.view s x) ((V i).view s y))).symm

def joinLeft (D X : Board K S) (s : S) : D.localPort s → (D.join X).localPort s :=
  fun i => ⟨.inl i.val, i.property⟩

def joinRight (D X : Board K S) (s : S) : X.localPort s → (D.join X).localPort s :=
  fun i => ⟨.inr i.val, i.property⟩

omit [Fintype S] in
theorem eval_join (D X : Board K S) (n : ℕ) (x : Lines n (D.join X).slot) :
    (D.join X).eval n x = D.eval n (x ∘ Sum.inl) * X.eval n (x ∘ Sum.inr) :=
  Finset.prod_mul_distrib

private theorem delta (X : Board K S) (n : ℕ) (x y : Lines n X.slot) :
    (∏ s, Frame.keep K (X.localPort s) n (X.view s x) (X.view s y)) =
      if x = y then 1 else 0 := by
  by_cases e : x = y
  · simp [Frame.keep, e]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp e
  rw [if_neg e]
  apply Finset.prod_eq_zero (Finset.mem_univ (X.owner i))
  exact if_neg (fun h => hi (congrFun h ⟨i, rfl⟩))

def Kernel.keep (k : Kernel D D') (X : Board K S) : Kernel (D.join X) (D'.join X) :=
  fun s n x y => k s n (x ∘ D.joinLeft X s) (y ∘ D'.joinLeft X s) *
    Frame.keep K (X.localPort s) n (x ∘ D.joinRight X s) (y ∘ D'.joinRight X s)

private theorem Kernel.keep_prod (k : Kernel D D') (X : Board K S)
    (n : ℕ) (x : Lines n (D.join X).slot) (y : Lines n D'.slot) (z : Lines n X.slot) :
    Kernel.prod _ _ (k.keep X) n x (Sum.elim y z) =
      Kernel.prod D D' k n (x ∘ Sum.inl) y * (if x ∘ Sum.inr = z then 1 else 0) := by
  rw [← delta X]
  exact Finset.prod_mul_distrib

def Expansion.keep (h : Expansion D V) (X : Board K S) :
    Expansion (D.join X) (fun i => (V i).join X) where
  kernel i := (h.kernel i).keep X
  fast i s := ((h.fast i s).pull (D.joinLeft X s) ((V i).joinLeft X s)).mul
    ((Frame.fast_keep K (X.localPort s)).pull (D.joinRight X s) ((V i).joinRight X s))
  identity n x := by
    rw [eval_join, h.identity, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    let e : Lines n (V i).slot × Lines n X.slot ≃ Lines n ((V i).join X).slot :=
      (Equiv.sumArrowEquivProdArrow _ _ _).symm
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    symm
    calc
      _ = ∑ z : Lines n X.slot,
          (Kernel.prod D (V i) (h.kernel i) n (x ∘ Sum.inl) y *
            (if x ∘ Sum.inr = z then 1 else 0)) * ((V i).eval n y * X.eval n z) :=
        Finset.sum_congr rfl fun z _ => congrArg₂ (· * ·)
          ((h.kernel i).keep_prod X n x y z) (eval_join (V i) X n (Sum.elim y z))
      _ = _ := by simp [mul_ite, ite_mul, mul_assoc]

end OAI.LinearAlgebra.MatrixExponent.Protocol.Board
end

/-! # Local maps in different port coordinates -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Classical

namespace Frame

variable {K X X' Y Y' Z Z' U U' V V' : Type}

def Rel (e : X ≃ X') (g : Y ≃ Y') (f : Frame K X Y) (f' : Frame K X' Y') : Prop :=
  ∀ h x y, f h (x ∘ e) (y ∘ g) = f' h x y

variable {e : X ≃ X'} {g : Y ≃ Y'} {f : Frame K X Y} {f' : Frame K X' Y'}

theorem Rel.refl (f : Frame K X Y) : Rel (.refl X) (.refl Y) f f := fun _ _ _ => rfl

theorem Rel.symm (hf : Rel e g f f') : Rel e.symm g.symm f' f := by
  intro h x y
  rw [← hf]
  simp only [Function.comp_def, Equiv.symm_apply_apply]

theorem Rel.trans {a : X' ≃ U} {b : Y' ≃ V} {l : Frame K U V}
    (hf : Rel e g f f') (hl : Rel a b f' l) : Rel (e.trans a) (g.trans b) f l :=
  fun h x y => (hf h (x ∘ a) (y ∘ b)).trans (hl h x y)

theorem Rel.pull (hf : Rel e g f f') {i : X → U} {j : Y → V} {i' : X' → U'} {j' : Y' → V'}
    {a : U ≃ U'} {b : V ≃ V'} (hi : ∀ x, a (i x) = i' (e x)) (hj : ∀ y, b (j y) = j' (g y)) :
    Rel a b (f.pull i j) (f'.pull i' j') := by
  intro h x y
  unfold Frame.pull
  rw [← hf]
  simp only [Function.comp_def, hi, hj]

variable [Field K]

theorem Rel.mul {k : Frame K X Y} {k' : Frame K X' Y'}
    (hf : Rel e g f f') (hk : Rel e g k k') :
    Rel e g (fun h x y => f h x y * k h x y) (fun h x y => f' h x y * k' h x y) :=
  fun h x y => congrArg₂ (· * ·) (hf h x y) (hk h x y)

theorem Rel.product {I J : Type} [Fintype I] [Fintype J] (i : I ≃ J)
    {k : I → Frame K X Y} {l : J → Frame K X' Y'} (hk : ∀ j, Rel e g (k j) (l (i j))) :
    Rel e g (product k) (product l) := by
  intro h x y
  unfold Frame.product
  rw [← i.prod_comp (fun j => l j h x y)]
  exact Finset.prod_congr rfl fun j _ => hk j h x y

theorem Rel.compose [Fintype Y] [Fintype Y'] {a : Z ≃ Z'} {k : Frame K Y Z} {k' : Frame K Y' Z'}
    (hf : Rel e g f f') (hk : Rel g a k k') : Rel e a (f.compose k) (f'.compose k') := by
  intro h x z
  unfold Frame.compose
  rw [← (g.symm.arrowCongr (Equiv.refl (Fin (2 ^ h) → Bool))).sum_comp]
  exact Finset.sum_congr rfl fun y _ => congrArg₂ (· * ·) (hf h x y) (hk h y z)

theorem keep_rel (e : X ≃ X') : Rel e e (keep K X) (keep K X') := by
  intro h x y
  have he : x ∘ e = y ∘ e ↔ x = y := (e.symm.arrowCongr (Equiv.refl (Fin (2 ^ h) → Bool))).injective.eq_iff
  simp only [keep, he]

end Frame

namespace Board

variable {K S S' : Type} [Field K] {D V W : Board K S} {D' V' W' : Board K S'} {s : S} {s' : S'}

private def splitJoin (D V : Board K S) (s : S) :
    (D.join V).localPort s ≃ D.localPort s ⊕ V.localPort s where
  toFun
    | ⟨.inl i, h⟩ => .inl ⟨i, h⟩
    | ⟨.inr i, h⟩ => .inr ⟨i, h⟩
  invFun := Sum.elim (D.joinLeft V s) (D.joinRight V s)
  left_inv := by rintro ⟨i|i, h⟩ <;> rfl
  right_inv := by rintro (i|i) <;> rfl

def joinPorts (e : D.localPort s ≃ D'.localPort s') (g : V.localPort s ≃ V'.localPort s') :
    (D.join V).localPort s ≃ (D'.join V').localPort s' :=
  (splitJoin D V s).trans ((e.sumCongr g).trans (splitJoin D' V' s').symm)

@[simp] theorem joinPorts_left (e : D.localPort s ≃ D'.localPort s')
    (g : V.localPort s ≃ V'.localPort s') (i : D.localPort s) :
    joinPorts e g (D.joinLeft V s i) = D'.joinLeft V' s' (e i) := rfl

@[simp] theorem joinPorts_right (e : D.localPort s ≃ D'.localPort s')
    (g : V.localPort s ≃ V'.localPort s') (i : V.localPort s) :
    joinPorts e g (D.joinRight V s i) = D'.joinRight V' s' (g i) := rfl

theorem Kernel.keep_rel {k : Kernel D V} {k' : Kernel D' V'}
    {e : D.localPort s ≃ D'.localPort s'} {g : V.localPort s ≃ V'.localPort s'}
    (hk : Frame.Rel e g (k s) (k' s')) (w : W.localPort s ≃ W'.localPort s') :
    Frame.Rel (joinPorts e w) (joinPorts g w) (k.keep W s) (k'.keep W' s') :=
  (hk.pull (joinPorts_left e w) (joinPorts_left g w)).mul
    ((Frame.keep_rel w).pull (joinPorts_right e w) (joinPorts_right g w))

end Board
end OAI.LinearAlgebra.MatrixExponent.Protocol
end

section
/-! # Assigning stock positions to concurrent interventions -/

namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing

/-- The control can choose its own local ordering of the centers. -/
structure Allocation {I E J : Type} [Fintype J] [DecidableEq J] (q : J → Intervention I E) where
  take : ∀ i, Fin ((Intervention.parallel q).take i) ≃ Σ j, Fin ((q j).take i)
  put : ∀ (h : (j : J) → (q j).choice) i,
    Fin ((Intervention.parallel q).put h i) ≃ Σ j, Fin ((q j).put (h j) i)
  core : ∀ (h : (j : J) → (q j).choice) e,
    Fin ((Intervention.parallel q).core h e) ≃ Σ j, Fin ((q j).core (h j) e)

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # Implementing a simultaneous stock intervention by local matrix kernels -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Routing Board

variable {K S I E J : Type} [Field K]

def Board.rotate (D V W : Board K S) : Rename ((D.join V).join W) ((W.join D).join V) where
  eqv := (Equiv.sumComm _ _).trans (Equiv.sumAssoc _ _ _).symm
  owner_eq := by rintro ((x|x)|x) <;> rfl
  value_eq x := by
    change (D.value (fun j => x (.inl (.inr j))) * V.value (fun j => x (.inr j))) *
      W.value (fun j => x (.inl (.inl j))) =
      (W.value (fun j => x (.inl (.inl j))) * D.value (fun j => x (.inl (.inr j)))) *
        V.value (fun j => x (.inr j))
    ac_rfl

def Board.swap (D V : Board K S) : Rename (D.join V) (V.join D) where
  eqv := Equiv.sumComm _ _
  owner_eq := by rintro (x|x) <;> rfl
  value_eq _ := mul_comm _ _

variable [Fintype S] [Fintype I] [Fintype E] (T : I → Board K S) (V : E → Board K S)

abbrev Executes (q : Intervention I E) :=
  Expansion (orders T q.take) (fun u => (orders T (q.put u)).join (orders V (q.core u)))

def Board.orders_eq {x y : I → ℕ} (h : x = y) : Rename (orders T x) (orders T y) :=
  union_equiv (fun j : Σ i, Fin (y i) => T j.1) (Equiv.sigmaCongrRight fun i => finCongr (congrFun h i))

variable {T V}

def Executes.parallel [Fintype J] [DecidableEq J] {q : J → Intervention I E}
    (e : Allocation q) (r : ∀ j, Executes T V (q j)) : Executes T V (Intervention.parallel q) :=
  (Expansion.parallel r).rename (orders_sum T _ e.take).symm fun u =>
    (union_join _ _).trans ((orders_sum T _ (e.put u)).symm.join (orders_sum V _ (e.core u)).symm)

def Executes.takeStep {q : Intervention I E} (r : Executes T V q) (z : I → ℕ) (hz : q.take ≤ z) :
    Expansion (orders T z) (fun j => (orders T (q.next z j)).join (orders V (q.core j))) := by
  let w := fun i => z i - q.take i
  have he : (fun i => q.take i + w i) = z := by
    funext i
    exact Nat.add_sub_of_le (hz i)
  exact (r.keep (orders T w)).rename
    ((orders_add T q.take w).symm.trans (orders_eq T he)) fun j =>
      (rotate _ _ _).trans ((orders_add T w (q.put j)).symm.join (.refl _))

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-!
# Coordinates of the inventory bijections

Slots within each copy are unchanged. For a sum of inventories,
the copy ordinal is determined by the supplied allocation.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Board

variable {K S I J : Type} [Field K] [Fintype I] [Fintype J]

private theorem inverse_slot {X Y Z : Type} (e : X ≃ Y) (j : Y) (s : Z) :
    (Equiv.sigmaCongrLeft (β := fun _ => Z) e).symm ⟨j, s⟩ = ⟨e.symm j, s⟩ := by
  apply (Equiv.sigmaCongrLeft (β := fun _ => Z) e).injective
  rw [Equiv.apply_symm_apply]
  change (⟨j, s⟩ : Σ _ : Y, Z) = ⟨e (e.symm j), s⟩
  rw [Equiv.apply_symm_apply]

private def embedOrdinal (T : I → Board K S) (a : I → ℕ) (i : I)
    (p : Σ _ : Fin (a i), (T i).slot) : (orders T a).slot :=
  ⟨⟨i, p.1⟩, p.2⟩

theorem orders_add_left (T : I → Board K S) (a b : I → ℕ)
    (i : I) (r : Fin (a i)) (s : (T i).slot) :
    (orders_add T a b).symm.eqv (.inl ⟨⟨i, r⟩, s⟩) = ⟨⟨i, Fin.castAdd (b i) r⟩, s⟩ := by
  exact congrArg (embedOrdinal T (fun i => a i + b i) i)
    (inverse_slot (finSumFinEquiv (m := a i) (n := b i)).symm (.inl r) s)

theorem orders_add_right (T : I → Board K S) (a b : I → ℕ)
    (i : I) (r : Fin (b i)) (s : (T i).slot) :
    (orders_add T a b).symm.eqv (.inr ⟨⟨i, r⟩, s⟩) = ⟨⟨i, Fin.natAdd (a i) r⟩, s⟩ := by
  exact congrArg (embedOrdinal T (fun i => a i + b i) i)
    (inverse_slot (finSumFinEquiv (m := a i) (n := b i)).symm (.inr r) s)

theorem orders_sum_slot (T : I → Board K S) (z : J → I → ℕ)
    (e : ∀ i, Fin (∑ j, z j i) ≃ Σ j, Fin (z j i))
    (j : J) (i : I) (r : Fin (z j i)) (s : (T i).slot) :
    (orders_sum T z e).symm.eqv ⟨j, ⟨⟨i, r⟩, s⟩⟩ = ⟨⟨i, (e i).symm ⟨j, r⟩⟩, s⟩ := by
  exact congrArg (embedOrdinal T (fun i => ∑ j, z j i) i) (inverse_slot (e i) ⟨j, r⟩ s)

theorem orders_split_left (T : I ⊕ J → Board K S) (z : I ⊕ J → ℕ)
    (i : I) (r : Fin (z (.inl i))) (s : (T (.inl i)).slot) :
    (orders_split T z).symm.eqv (.inl ⟨⟨i, r⟩, s⟩) = ⟨⟨.inl i, r⟩, s⟩ := rfl

theorem orders_split_right (T : I ⊕ J → Board K S) (z : I ⊕ J → ℕ)
    (j : J) (r : Fin (z (.inr j))) (s : (T (.inr j)).slot) :
    (orders_split T z).symm.eqv (.inr ⟨⟨j, r⟩, s⟩) = ⟨⟨.inr j, r⟩, s⟩ := rfl

theorem orders_collect_slot [DecidableEq I] (T : I → Board K S) (g : J → I)
    (hg : Function.Injective g) (z : J → ℕ) (j : J) (r : Fin (z j)) (s : (T (g j)).slot) :
    (orders_collect T g hg z).symm.eqv ⟨⟨j, r⟩, s⟩ =
      ⟨⟨g j, Fin.cast (Routing.Stock.collect_inj hg z j).symm r⟩, s⟩ := rfl

theorem orders_eq_slot (T : I → Board K S) {a b : I → ℕ} (h : a = b)
    (i : I) (r : Fin (a i)) (s : (T i).slot) :
    (orders_eq T h).eqv ⟨⟨i, r⟩, s⟩ = ⟨⟨i, Fin.cast (congrFun h i) r⟩, s⟩ := rfl

theorem union_join_left (T V : I → Board K S) (i : I) (s : (T i).slot) :
    (union_join T V).eqv ⟨i, .inl s⟩ = .inl ⟨i, s⟩ := rfl

theorem union_join_right (T V : I → Board K S) (i : I) (s : (V i).slot) :
    (union_join T V).eqv ⟨i, .inr s⟩ = .inr ⟨i, s⟩ := rfl

variable (D V W : Board K S)

theorem swap_left (s : D.slot) : (swap D V).eqv (.inl s) = .inr s := rfl
theorem swap_right (s : V.slot) : (swap D V).eqv (.inr s) = .inl s := rfl

theorem rotate_left (s : D.slot) : (rotate D V W).eqv (.inl (.inl s)) = .inl (.inr s) := rfl
theorem rotate_middle (s : V.slot) : (rotate D V W).eqv (.inl (.inr s)) = .inr s := rfl
theorem rotate_right (s : W.slot) : (rotate D V W).eqv (.inr s) = .inl (.inl s) := rfl

end OAI.LinearAlgebra.MatrixExponent.Protocol.Board
end

/-! # Tracking copy ordinals across concurrent expansions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Routing Board Finset

variable {K S S' I I' E J J' : Type} [Field K] [Fintype I] [Fintype I'] [Fintype E]
  [Fintype J] [Fintype J'] {T : I → Board K S} {T' : I' → Board K S'}
  {V : E → Board K S} {s : S} {s' : S'} {u : Finset J} {u' : Finset J'}

/-- A move is invisible at a site if it uses no incident slots and its local scalar is one. -/
structure Silent [Fintype S] (s : S) {q : Intervention I E} (r : Executes T V q)
    (t : q.choice) : Prop where
  take : ∀ i : Pin T s, q.take i.1 = 0
  put : ∀ i : Pin T s, q.put t i.1 = 0
  core : ∀ i : Pin V s, q.core t i.1 = 0
  one : ∀ h x y, r.kernel t s h x y = 1

namespace Pin

abbrev Assignment (z : J → I → ℕ) := ∀ i, Fin (∑ j, z j i) ≃ Σ j, Fin (z j i)

variable {z : J → I → ℕ} {z' : J' → I' → ℕ}

/-- Corresponding copies are assigned the same ordinal in the aggregate stock. -/
def Align (e : Pin T s ≃ Pin T' s') (g : ↥u ≃ ↥u') (a : Assignment z) (b : Assignment z') :
    Prop :=
  ∀ (j : ↥u) (i : Pin T s) (r : Fin (z j i.1)) (r' : Fin (z' (g j) (e i).1)),
    r.val = r'.val → ((a i.1).symm ⟨j, r⟩).val = ((b (e i).1).symm ⟨g j, r'⟩).val

def assign (T : I → Board K S) (a : Assignment z) (j : J) (s : S) :
    (orders T (z j)).localPort s → (orders T (fun i => ∑ j, z j i)).localPort s :=
  (orders_sum T z a).symm.local s ∘ component (fun j => orders T (z j)) s j

theorem assign_atCopy (a : Assignment z) (j : J) (i : Pin T s) (r : Fin (z j i.1)) :
    assign T a j s (atCopy i r) = atCopy i ((a i.1).symm ⟨j, r⟩) :=
  Subtype.ext (orders_sum_slot T z a j i.1 r i.2.val)

theorem Align.assign {e : Pin T s ≃ Pin T' s'} {g : ↥u ≃ ↥u'}
    {a : Assignment z} {b : Assignment z'} (h : Align e g a b)
    (ht : Same e (fun i => ∑ j, z j i) (fun i => ∑ j, z' j i))
    (j : ↥u) (hj : Same e (z j) (z' (g j))) (x : (orders T (z j)).localPort s) :
    lift e ht (Pin.assign T a j s x) = Pin.assign T' b (g j) s' (lift e hj x) := by
  obtain ⟨i, r, rfl⟩ := exists_atCopy x
  rw [assign_atCopy, lift_atCopy, lift_atCopy, assign_atCopy]
  exact congrArg (atCopy (e i)) (Fin.ext (h j i r _ rfl))

end Pin

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Protocol.Wired -/

/-!
# Wiring a local board expansion into transport banks

The branch selector and every enabled endpoint are embedded injectively.
Invalid codes and nonzero padding must have zero weight. This makes
the two changes of summation indices exact over any field.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Transport Classical

variable {F E : Type} [Field F] {h p W z : ℕ}

abbrev End (m : E → ℕ) := Σ _ : (Σ e, Fin (m e)), Bool

abbrev Links (F : Type) [Field F] [Fintype E] (src dst : E → Site h) (m : E → ℕ) :=
  Board.orders (fun e => Board.link F (src e) (dst e)) m

abbrev Demand (F : Type) [Field F] (σ : Coloring.B h → Coloring.B h) (W : ℕ) :=
  Links F id (Routing.inflate h σ) (fun _ => W)

def opposite {m : E → ℕ} (i : End m) : End m := ⟨i.1, !i.2⟩

structure Placement (src dst : E → Site h) (m : E → ℕ)
    (g : Port h p → ℕ) (a : Orders h p) where
  embed : End m ↪ Port h p
  owner : ∀ i, (embed i).1 = if i.2 then dst i.1.1 else src i.1.1
  cmd : ∀ i, a (embed i) = (true, i.2, embed (opposite i))
  cover : ∀ i ∈ Enabled a, ∃ j, embed j = i
  group : ∀ i, g (embed (opposite i)) = g (embed i)

def Padded (a : Orders h p) (c : Site h → Channels p (2 ^ z)) : Prop :=
  ∀ i ∉ Enabled a, ∀ t, c i.1 (i.2, t) = false

def outside (σ : Coloring.B h → Coloring.B h) (W : ℕ) (x y : Site h → Data W (2 ^ z)) :
    Lines z (End (fun _ : Site h => W)) :=
  fun i t => if i.2 then y (Routing.inflate h σ i.1.1) (i.1.2, t) else x i.1.1 (i.1.2, t)

def Placement.inside {src dst : E → Site h} {m : E → ℕ} {g : Port h p → ℕ} {a : Orders h p}
    (P : Placement src dst m g a) (c : Site h → Channels p (2 ^ z)) : Lines z (End m) :=
  fun i t => c (P.embed i).1 ((P.embed i).2, t)

structure Wiring (S : System F h p W (2 ^ z)) (C : ℕ) (σ : Equiv.Perm (Coloring.B h)) where
  E : Type
  I : Type
  [finiteE : Fintype E]
  [finiteI : Fintype I]
  src : E → Site h
  dst : E → Site h
  m : I → E → ℕ
  proc : (Demand F σ W).Expansion (fun j => Links F src dst (m j))
  choose : I ↪ S.selector.obj
  place : ∀ j, Placement src dst (m j) S.group (commands (S.dispatch (σ, choose j)))
  cost : ∀ j, 2 * (∑ e, m j e) ≤ C * W * 2 ^ h
  agrees : ∀ j x y c, Padded (commands (S.dispatch (σ, choose j))) c → ∀ i,
    S.kernel ((S.dispatch (σ, choose j)) i).1 (x i) (y i) (c i) =
      proc.kernel j i z ((Demand F σ W).view i (outside σ W x y))
        ((Links F src dst (m j)).view i ((place j).inside c))
  invalid : ∀ t x y c, S.value (S.dispatch (σ, t)) x y c ≠ 0 →
    (∃ j, choose j = t) ∧ Padded (commands (S.dispatch (σ, t))) c

attribute [instance] Wiring.finiteE Wiring.finiteI

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! # Summing over padded banks and selectors -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Classical Transport

variable {F E : Type} [Field F] {h p z W C : ℕ} {src dst : E → Site h} {m : E → ℕ}
variable {g : Port h p → ℕ} {a : Orders h p}

private theorem sum_embed {I J : Type} [Fintype I] [Fintype J] (e : I ↪ J) (f : J → F)
    (he : ∀ j, f j ≠ 0 → ∃ i, e i = j) : ∑ j, f j = ∑ i, f (e i) := by
  rw [← Finset.sum_map]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
  by_contra h
  obtain ⟨i, rfl⟩ := he j h
  exact hj (Finset.mem_map_of_mem _ (Finset.mem_univ _))

private theorem links_eval [Fintype E] (x : Lines z (End m)) :
    (Links F src dst m).eval z x =
      if ∀ j, x ⟨j, false⟩ = x ⟨j, true⟩ then 1 else 0 := by
  change (∏ t, ∏ j : Σ e, Fin (m e), if x ⟨j, false⟩ t = x ⟨j, true⟩ t then 1 else 0) = _
  simp only [Finset.prod_boole, Finset.mem_univ, forall_const]
  congr 1
  exact propext ⟨fun e j => funext (fun t => e t j), fun e t j => congrFun (e j) t⟩

private theorem demand_eval (σ : Coloring.B h → Coloring.B h) (x y : Site h → Data W (2 ^ z)) :
    (Demand F σ W).eval z (outside σ W x y) =
      if ∀ i, x i = y (Routing.inflate h σ i) then 1 else 0 := by
  rw [links_eval]
  congr 1
  apply propext
  constructor
  · intro he i
    funext ⟨j, t⟩
    exact congrFun (he ⟨i, j⟩) t
  · intro he j
    funext t
    exact congrFun (he j.1) (j.2, t)

namespace Placement

variable (P : Placement src dst m g a)

private theorem enabled (i : End m) : P.embed i ∈ Enabled a := by simp [Enabled, P.cmd]

theorem valid (P : Placement src dst m g a) : Valid g a := by
  intro j hj
  obtain ⟨i, rfl⟩ := P.cover j hj
  have he : opposite (opposite i) = i := by rcases i with ⟨k, b⟩; simp [opposite]
  simp only [P.cmd, he]
  exact ⟨P.enabled _, trivial, rfl, P.group i⟩

theorem count [Fintype E] (P : Placement src dst m g a) :
    (Enabled a).card = 2 * (∑ e, m e) := by
  have he : Enabled a = Finset.univ.map P.embed := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨P.cover i, by rintro ⟨k, rfl⟩; exact P.enabled k⟩
  rw [he, Finset.card_map, Finset.card_univ]
  simp [End, Fintype.card_sigma, mul_comm]

private theorem agrees [Fintype E] (c : Site h → Channels p (2 ^ z)) :
    (Links F src dst m).eval z (P.inside c) = if Joins a c then 1 else 0 := by
  rw [links_eval]
  congr 1
  apply propext
  constructor
  · intro he j hj
    obtain ⟨⟨k, b⟩, rfl⟩ := P.cover j hj
    rw [P.cmd]
    cases b
    · exact congrFun (he k)
    · exact congrFun (he k).symm
  · intro he j
    have h := he _ (P.enabled ⟨j, false⟩)
    rw [P.cmd] at h
    exact funext h

private def fill (u : Lines z (End m)) : Site h → Channels p (2 ^ z) :=
  fun i ⟨k, t⟩ => if hi : (i, k) ∈ Enabled a then u (P.cover _ hi).choose t else false

private theorem fill_padded (u : Lines z (End m)) : Padded a (P.fill u) := by
  rintro ⟨i, k⟩ hi t
  simp [fill, hi]

private theorem inside_fill : Function.LeftInverse (P.inside (z := z)) P.fill := by
  intro u
  funext i t
  have hi := P.enabled i
  simp only [inside, fill, Prod.mk.eta, dif_pos hi]
  rw [P.embed.injective (P.cover _ hi).choose_spec]

private theorem fill_inside (c : Site h → Channels p (2 ^ z)) (hc : Padded a c) :
    P.fill (P.inside c) = c := by
  funext i ⟨k, t⟩
  unfold fill
  dsimp only
  split
  · rename_i hi
    unfold inside
    rw [(P.cover _ hi).choose_spec]
  · rename_i hi
    exact (hc (i, k) hi t).symm

end Placement

variable {S : System F h p W (2 ^ z)} {σ : Equiv.Perm (Coloring.B h)}

private theorem Wiring.term (q : Wiring S C σ) (j : q.I) (x y : Site h → Data W (2 ^ z)) :
    let v := S.dispatch (σ, q.choose j)
    let V := Links F q.src q.dst (q.m j)
    (∑ c : Site h → Channels p (2 ^ z), S.value v x y c * (if Joins (commands v) c then 1 else 0)) =
      ∑ u, Board.Kernel.prod (Demand F σ W) V (q.proc.kernel j) z (outside σ W x y) u * V.eval z u := by
  let P := q.place j
  let e : Lines z (Links F q.src q.dst (q.m j)).slot ↪ (Site h → Channels p (2 ^ z)) :=
    ⟨P.fill, P.inside_fill.injective⟩
  dsimp only
  rw [sum_embed e]
  · apply Finset.sum_congr rfl
    intro u _
    have hp := P.fill_padded (z := z) u
    change S.value _ x y (P.fill u) * (if Joins _ (P.fill u) then 1 else 0) = _
    rw [← P.agrees (F := F), P.inside_fill u]
    congr 1
    unfold System.value Board.Kernel.prod
    apply Finset.prod_congr rfl
    intro i _
    rw [q.agrees j x y _ hp, P.inside_fill u]
  · intro c hc
    have hp := (q.invalid (q.choose j) x y c (left_ne_zero_of_mul hc)).2
    exact ⟨P.inside c, P.fill_inside c hp⟩

theorem system_correct (hw : ∀ σ, Nonempty (Wiring S C σ)) : S.Correct C := by
  intro σ x y
  obtain ⟨q⟩ := hw σ
  constructor
  · intro t c _ hn
    obtain ⟨⟨j, rfl⟩, _⟩ := q.invalid t x y c hn
    exact ⟨(q.place j).valid, (q.place j).count.le.trans (q.cost j)⟩
  let e := q.choose.trans S.selector.code.toEmbedding
  rw [← demand_eval (F := F) σ x y, q.proc.identity z (outside σ W x y)]
  symm
  rw [sum_embed e]
  · apply Finset.sum_congr rfl
    intro j _
    change (∑ c : Site h → Channels p (2 ^ z),
      let v := S.dispatch (σ, S.selector.code.symm (S.selector.code (q.choose j)))
      S.value v x y c * (if Joins (commands v) c then 1 else 0)) = _
    rw [Equiv.symm_apply_apply]
    exact q.term j x y
  · intro t ht
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    obtain ⟨⟨j, hj⟩, _⟩ := q.invalid _ x y c (left_ne_zero_of_mul hc)
    exact ⟨j, S.selector.code.eq_symm_apply.mp hj⟩

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Routing.Packets -/

section
/-!
# Independent samples for affine partitions

A dependent tuple and one extra vector fit injectively into a coefficient
tuple and a vector tuple. Store a nonzero relation, then shift the tuple so
that evaluating this relation recovers the extra vector.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped Classical

theorem half_independent (k V I : Type) [Field k] [Fintype k]
    [AddCommGroup V] [Module k V] [Fintype V] [Fintype I] [DecidableEq I]
    (h : Fintype.card I < Module.finrank k V) :
    Fintype.card (I → V) ≤
      2 * (Finset.univ.filter (fun x : I → V => LinearIndependent k x)).card := by
  let D := {x : I → V // ¬ LinearIndependent k x}
  choose c hc hn using fun x : D => Fintype.not_linearIndependent_iff.mp x.2
  have correction (a : I → k) (ha : ∃ i, a i ≠ 0) (v : V) :
      ∃ y : I → V, ∑ i, a i • y i = v := by
    obtain ⟨j, hj⟩ := ha
    refine ⟨fun i => if i = j then (a j)⁻¹ • v else 0, ?_⟩
    simp [smul_ite, hj]
  choose! t ht using correction
  let f (p : D × V) : (I → k) × (I → V) :=
    (c p.1, p.1.val + t (c p.1) p.2)
  have recover (p : D × V) : ∑ i, (f p).1 i • (f p).2 i = p.2 := by
    simp only [f, Pi.add_apply, smul_add, Finset.sum_add_distrib, hc, ht _ (hn p.1), zero_add]
  have hinj : Function.Injective f := by
    rintro ⟨x, u⟩ ⟨y, v⟩ he
    have huv : u = v := by
      have hu := recover (x, u)
      rw [he, recover] at hu
      exact hu.symm
    subst v
    have hxy : c x = c y := congrArg Prod.fst he
    have hs := congrArg Prod.snd he
    simp only [f, hxy] at hs
    exact Prod.ext (Subtype.ext (add_right_cancel hs)) rfl
  have hb := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod, Fintype.card_prod] at hb
  have hd : 2 * Fintype.card (I → k) ≤ Fintype.card V := by
    rw [Fintype.card_fun, Module.card_eq_pow_finrank (K := k) (V := V)]
    calc
      _ ≤ Fintype.card k * Fintype.card k ^ Fintype.card I :=
        Nat.mul_le_mul_right _ Fintype.one_lt_card
      _ = Fintype.card k ^ (Fintype.card I + 1) := (pow_succ' _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right Fintype.card_pos h
  have hbad : 2 * Fintype.card D ≤ Fintype.card (I → V) := by
    apply Nat.le_of_mul_le_mul_right (c := Fintype.card (I → k)) _ Fintype.card_pos
    calc
      _ = Fintype.card D * (2 * Fintype.card (I → k)) := by ac_rfl
      _ ≤ Fintype.card D * Fintype.card V := Nat.mul_le_mul_left _ hd
      _ ≤ _ := hb.trans_eq (Nat.mul_comm _ _)
  rw [show Fintype.card D = _ from Fintype.card_subtype_compl _, Fintype.card_subtype] at hbad
  omega

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Replicating each request at the centers that can use it
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Finset
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  {N : ℕ} (b : Market I N) (A : Finset (Tensor K S))

namespace Shape

abbrev Req (s : Shape N) := BallShape.Requests (Fin s.1.val) A

def prices (s : Shape N) (μ d M : ℕ) (x : s.Req A → ℕ) : s.2.Goods A → ℝ
  | .inl none => price μ d (x none)
  | .inl (some a) => price μ M (x (some a))
  | .inr _ => 1

end Shape

namespace Market

def localStock (z : b.Request A → ℕ) (i : I) : (b.code i).Req A → ℕ := z ∘ b.request A i

def neighbors (i : I) := (b.support i).biUnion fun x => univ.filter fun j => x ∈ b.support j

theorem count_neighbors (i : I) : (b.neighbors i).card ≤ N * N := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ b.support i, N := sum_le_sum fun x _ => b.count_support x
    _ ≤ N * N := by simpa using Nat.mul_le_mul_right N (b.card_support i)

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
theorem request_surj (x : b.Request A) : ∃ i t, b.request A i t = x := by
  rcases x with i | ⟨⟨_, ⟨i, v⟩, rfl⟩, j⟩
  · exact ⟨i, none, rfl⟩
  · exact ⟨i, some (v, j), rfl⟩

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
theorem localStock_injective : Function.Injective (b.localStock A) := by
  intro z w h
  funext x
  obtain ⟨i, t, rfl⟩ := b.request_surj A x
  exact congrFun (congrFun h i) t

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
theorem localStock_rates (z : b.Request A → ℕ) (μ d M : ℕ) (i : I) :
    b.rates A (fun x => price μ (b.cap A d M x) (z x)) ∘ b.assign A i =
      (b.code i).prices A μ d M (b.localStock A z i) := by
  funext x
  rcases x with (_ | ⟨v, j⟩) | e <;> rfl

omit [DecidableEq S] in
theorem overlap_neighbor [Nonempty S] (i j : I) (x : (b.code i).Req A) (y : (b.code j).Req A)
    (he : b.request A i x = b.request A j y) : j ∈ b.neighbors i :=
  mem_biUnion.mpr ⟨b.home A (b.request A i x), b.home_mem A i (.inl x) _ rfl,
    mem_filter.mpr ⟨mem_univ _, he.symm ▸ b.home_mem A j (.inl y) _ rfl⟩⟩

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
theorem request_eq (i j : I) (x : (b.code i).Req A) (y : (b.code j).Req A) :
    b.request A i x = b.request A j y ↔
      match x, y with
      | none, none => i = j
      | some (a, k), some (c, l) => k = l ∧ ∀ s, b.name i (a s) = b.name j (c s)
      | _, _ => False := by
  cases x <;> cases y <;> simp [request, Prod.ext_iff, Subtype.ext_iff, funext_iff, and_comm]

end Market
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Unique finite descriptions of the outcomes of a policy round

Only active centers have an outcome. At each center the local prices
determine the active menu entry. Its histogram, or a unique inactive
marker, records the branch without adding multiplicity.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Finset
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)} (a : Atlas N A M ρ)

namespace Atlas

abbrev Branch (s : Shape N) (m : ℕ) (q : a.menu s) :=
  ↥(histograms q.val.move.letter (m + Fintype.card q.val.move.letter))

abbrev Record (s : Shape N) (m : ℕ) := Option (Σ q : a.menu s, a.Branch s m q)

def entry (s : Shape N) (p : s.2.Goods A → ℝ) (h : a.Enabled s p) : a.menu s :=
  ⟨a.select s p h, (a.selected s p h).1⟩

def Valid (s : Shape N) (m : ℕ) (p : s.2.Goods A → ℝ) (r : a.Record s m) : Prop :=
  if h : a.Enabled s p then ∃ j, r = some ⟨a.entry s p h, j⟩ else r = none

def changeAt (s : Shape N) (m : ℕ) (r : a.Record s m) (put : Bool) (j : s.2.Goods A) : ℕ :=
  match r with
  | none => 0
  | some ⟨q, h⟩ =>
    if put then q.val.output (s.2.links A) (m + Fintype.card q.val.move.letter) h.val j
    else Stock.copies q.val.demand (q.val.move.block * m) j

end Atlas

namespace Market
variable (b : Market I N) (p : b.Request A → ℝ) (m : ℕ)

def live (i : b.active a p) : a.menu (b.code i) :=
  a.entry _ (b.rates A p ∘ b.assign A i) (mem_filter.mp i.property).2

def record (j : (b.policy a p m).choice) (i : I) : a.Record (b.code i) m :=
  if h : i ∈ b.active a p then some ⟨b.live a p ⟨i, h⟩, j ⟨i, h⟩⟩ else none

theorem record_active (j : (b.policy a p m).choice) (i : b.active a p) :
    b.record a p m j i = some ⟨b.live a p i, j i⟩ := dif_pos i.property

theorem record_valid (j : (b.policy a p m).choice) (i : I) :
    a.Valid (b.code i) m (b.rates A p ∘ b.assign A i) (b.record a p m j i) := by
  by_cases he : a.Enabled (b.code i) (b.rates A p ∘ b.assign A i)
  · let u : b.active a p := ⟨i, mem_filter.mpr ⟨mem_univ _, he⟩⟩
    rw [Atlas.Valid, dif_pos he]
    exact ⟨j u, b.record_active a p m j u⟩
  · rw [Atlas.Valid, dif_neg he]
    have hi : i ∉ b.active a p := fun h => he (mem_filter.mp h).2
    exact dif_neg hi

theorem record_injective : Function.Injective (b.record a p m) := by
  intro u v h
  funext i
  have he := congrFun h i.val
  rw [record_active, record_active] at he
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj he)).2

theorem exists_record (r : ∀ i, a.Record (b.code i) m)
    (h : ∀ i, a.Valid (b.code i) m (b.rates A p ∘ b.assign A i) (r i)) :
    ∃! j, b.record a p m j = r := by
  have each (i : b.active a p) : ∃ j : (b.localMove a p m i).choice, r i = some ⟨b.live a p i, j⟩ := by
    have he := h i.val
    rw [Atlas.Valid, dif_pos (mem_filter.mp i.property).2] at he
    exact he
  choose j hj using each
  have he : b.record a p m j = r := by
    funext i
    by_cases hi : i ∈ b.active a p
    · exact (b.record_active a p m j ⟨i, hi⟩).trans (hj ⟨i, hi⟩).symm
    · have hv := h i
      have hn : ¬ a.Enabled (b.code i) (b.rates A p ∘ b.assign A i) :=
        fun hh => hi (mem_filter.mpr ⟨mem_univ _, hh⟩)
      rw [Atlas.Valid, dif_neg hn] at hv
      exact (dif_neg hi).trans hv.symm
  exact ⟨j, he, fun _ h => b.record_injective a p m (h.trans he.symm)⟩

end Market
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Updating a replicated stock from local records

Only the request coincidences between neighboring centers are used.
The order or naming of the global requests is immaterial.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Market
open Spectral Finset
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}
  (b : Market I N) (a : Atlas N A M ρ) (p : b.Request A → ℝ) (m : ℕ)

def sent (j : I) (r : a.Record (b.code j) m) (put : Bool) (x : b.Request A) :=
  ∑ y ∈ univ.filter (fun y => b.request A j y = x), a.changeAt (b.code j) m r put (.inl y)

omit [Fintype I] in
private theorem sent_collect (j : I) (r : a.Record (b.code j) m) (put : Bool) (x : b.Request A) :
    b.sent a m j r put x =
      Stock.collect (b.assign A j) (a.changeAt (b.code j) m r put) (.inl x) := by
  simp only [sent, Stock.collect, sum_filter]
  rw [Fintype.sum_sum_type]
  simp [assign]

theorem sent_active (j : b.active a p) (u : (b.policy a p m).choice) (put : Bool) (x : b.Request A) :
    b.sent a m j (b.record a p m u j) put x =
      if put then (b.localMove a p m j).put (u j) x else (b.localMove a p m j).take x := by
  rw [sent_collect, record_active]
  cases put <;> simp only [Bool.false_eq_true, ↓reduceIte, localMove,
    Proposal.flex, Proposal.trade, Function.comp_apply] <;> congr

theorem sent_inactive (j : I) (u : (b.policy a p m).choice) (put : Bool) (x : b.Request A)
    (hj : j ∉ b.active a p) : b.sent a m j (b.record a p m u j) put x = 0 := by
  rw [show b.record a p m u j = none from dif_neg hj]
  exact sum_eq_zero fun _ _ => rfl

variable [Nonempty S]

def incoming (r : ∀ i, a.Record (b.code i) m) (put : Bool) (i : I) (x : (b.code i).Req A) :=
  ∑ j ∈ b.neighbors i, b.sent a m j (r j) put (b.request A i x)

theorem incoming_eq (u : (b.policy a p m).choice) (put : Bool) (i : I) (x : (b.code i).Req A) :
    b.incoming a m (b.record a p m u) put i x =
      if put then (b.policy a p m).put u (b.request A i x)
      else (b.policy a p m).take (b.request A i x) := by
  let f j := b.sent a m j (b.record a p m u j) put (b.request A i x)
  change (∑ j ∈ b.neighbors i, f j) = _
  calc
    _ = ∑ j, f j := sum_subset (subset_univ _) fun j _ hj =>
      sum_eq_zero fun y hy => (hj (b.overlap_neighbor A i j x y (mem_filter.mp hy).2.symm)).elim
    _ = ∑ j ∈ b.active a p, f j :=
      (sum_subset (subset_univ _) fun j _ hj => b.sent_inactive a p m j u put _ hj).symm
    _ = ∑ j : b.active a p, f j := (sum_coe_sort _ _).symm
    _ = _ := by
      simp only [f, sent_active]
      cases put <;> rfl

def localNext (r : ∀ i, a.Record (b.code i) m) (i : I)
    (v : (b.code i).Req A → ℕ) (x : (b.code i).Req A) : ℕ :=
  v x - b.incoming a m r false i x + b.incoming a m r true i x + if x = none then 1 else 0

theorem localNext_eq (u : (b.policy a p m).choice) (z : b.Request A → ℕ) (i : I) :
    b.localNext a m (b.record a p m u) i (b.localStock A z i) =
      b.localStock A ((b.policy a p m).next z u + Stock.copies (b.payload A) 1) i := by
  funext x
  simp only [localNext, incoming_eq, Bool.false_eq_true, ↓reduceIte,
    localStock, Function.comp_apply, Pi.add_apply, Intervention.next]
  congr 1
  rcases x with _ | ⟨v, j⟩ <;> simp [Stock.copies, payload, request]

end OAI.LinearAlgebra.MatrixExponent.Routing.Market
end

/-!
# Checking one policy round with no spurious outcomes
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Market
open Spectral
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype I] [DecidableEq I] {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}
  (b : Market I N) (a : Atlas N A M ρ) (μ d m : ℕ)

abbrev stockPrice (z : b.Request A → ℕ) (x : b.Request A) := price μ (b.cap A d M x) (z x)

def Checks (v : (i : I) → (b.code i).Req A → ℕ)
    (r : ∀ i, a.Record (b.code i) m) (w : (i : I) → (b.code i).Req A → ℕ) : Prop :=
  ∀ i, a.Valid (b.code i) m ((b.code i).prices A μ d M (v i)) (r i) ∧
    w i = b.localNext a m r i (v i)

def after (z : b.Request A → ℕ) (u : (b.decision a μ d m z).choice) : b.Request A → ℕ :=
  (b.decision a μ d m z).next z u + Stock.copies (b.payload A) 1

theorem checks_iff (z : b.Request A → ℕ) (r : ∀ i, a.Record (b.code i) m)
    (w : (i : I) → (b.code i).Req A → ℕ) :
    b.Checks a μ d m (b.localStock A z) r w ↔
      ∃! u : (b.decision a μ d m z).choice,
        b.record a (b.stockPrice (M := M) μ d z) m u = r ∧ w = b.localStock A (b.after a μ d m z u) := by
  let p := b.stockPrice (M := M) μ d z
  have he (i) : b.rates A p ∘ b.assign A i =
      (b.code i).prices A μ d M (b.localStock A z i) := b.localStock_rates A z μ d M i
  constructor
  · intro h
    have hv (i) : a.Valid (b.code i) m (b.rates A p ∘ b.assign A i) (r i) := by
      rw [he]
      exact (h i).1
    obtain ⟨u, hu, hh⟩ := b.exists_record a p m r hv
    refine ⟨u, ⟨hu, funext fun i => ?_⟩, fun j hj => hh j hj.1⟩
    rw [(h i).2, ← hu]
    exact b.localNext_eq a p m u z i
  · rintro ⟨u, ⟨rfl, rfl⟩, _⟩ i
    rw [← he]
    exact ⟨b.record_valid a p m u i, (b.localNext_eq a p m u z i).symm⟩

/-- Each update introduces only boundedly many units of each type,
including the one newly injected payload bit. -/
theorem after_bound (room : a.Room m) (hm : 1 ≤ M) (hd : d ≤ M)
    (z : b.Request A → ℕ) (u : (b.decision a μ d m z).choice) (i : b.Request A) :
    b.after a μ d m z u i ≤ z i + N * (2 * a.capacity * m) + 1 := by
  let p := b.stockPrice (M := M) μ d z
  have hp (i) : p i ≤ M := by
    refine price_le.trans ?_
    cases i with
    | inl x => exact Nat.cast_le.mpr hd
    | inr x => exact le_rfl
  have he := b.local_efficient a p m room hm hp
  have h := (Intervention.parallel_bounds _ (b.local_overlap a p m) he i).2.2 u
  have hb : Stock.copies (b.payload A) 1 i ≤ 1 := by unfold Stock.copies; split <;> simp
  exact Nat.add_le_add (Nat.add_le_add (Nat.sub_le _ _) h) hb

end OAI.LinearAlgebra.MatrixExponent.Routing.Market
end

/-!
# An action-independent alphabet for one round

Only neighbor addresses and coincidence masks depend on the number
of centers. The local trade and its replay use a fixed finite table.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Finset
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S]
  [Fintype I] [DecidableEq I] {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}

abbrev Key (N : ℕ) (A : Finset (Tensor K S)) := Σ s : Shape N, s.Req A

namespace Market

variable (b : Market I N) (A : Finset (Tensor K S))

structure Ports (t : ℕ) where
  addr : Fin (2 ^ t) → I → I
  use : I → Finset (Fin (2 ^ t))
  image : ∀ i, (use i).image (fun j => addr j i) = b.neighbors i
  distinct : ∀ i, Set.InjOn (fun j => addr j i) (use i)

def mask {t : ℕ} (g : b.Ports t) (i : I) (j : Fin (2 ^ t))
    (x y : Key N A) : Bool :=
  decide (j ∈ g.use i ∧ ∃ u v, x = ⟨b.code i, u⟩ ∧ y = ⟨b.code (g.addr j i), v⟩ ∧
    b.request A i u = b.request A (g.addr j i) v)

theorem mask_test {t : ℕ} (g : b.Ports t) (i : I) (j : Fin (2 ^ t))
    (x : (b.code i).Req A) (y : (b.code (g.addr j i)).Req A) :
    b.mask A g i j ⟨_, x⟩ ⟨_, y⟩ = true ↔
      j ∈ g.use i ∧ b.request A i x = b.request A (g.addr j i) y := by
  rw [mask, decide_eq_true_eq]
  constructor
  · rintro ⟨hu, x', y', hx, hy, he⟩
    rw [eq_of_heq (Sigma.mk.inj hx).2, eq_of_heq (Sigma.mk.inj hy).2]
    exact ⟨hu, he⟩
  · exact fun h => ⟨h.1, x, y, rfl, rfl, h.2⟩

end Market

namespace Atlas
variable (a : Atlas N A M ρ) (m t R : ℕ)

abbrev Cell (s : Shape N) :=
  (s.Req A → Fin (R + 1)) × a.Record s m × (s.Req A → Fin (R + 1))

abbrev Packet := (Σ s : Shape N, a.Cell m R s) × (Fin (2 ^ t) → Key N A → Key N A → Bool)

instance : Fintype (a.Packet m t R) := by
  let _ : Fintype (Shape N) := Fintype.ofFinite _
  have _ (s : Shape N) : Finite (a.Record s m) := inferInstance
  have _ (s : Shape N) : Finite (a.Cell m R s) := inferInstance
  have _ : Finite (Key N A) := inferInstance
  exact Fintype.ofFinite _

def received (x : a.Packet m t R) (y : Fin (2 ^ t) → a.Packet m t R)
    (put : Bool) (u : x.1.1.Req A) : ℕ :=
  ∑ j, ∑ v ∈ univ.filter (fun v => x.2 j ⟨_, u⟩ ⟨(y j).1.1, v⟩ = true),
    a.changeAt (y j).1.1 m (y j).1.2.2.1 put (.inl v)

def test (μ d : ℕ) (x : a.Packet m t R) (y : Fin (2 ^ t) → a.Packet m t R) : Prop :=
  a.Valid x.1.1 m (x.1.1.prices A μ d M fun u => (x.1.2.1 u).val) x.1.2.2.1 ∧
    ∀ u, (x.1.2.2.2 u).val =
      (x.1.2.1 u).val - a.received m t R x y false u + a.received m t R x y true u +
        if u = none then 1 else 0

end Atlas
namespace Market

variable (b : Market I N) (a : Atlas N A M ρ) {m t R : ℕ} (g : b.Ports t)
  (c : (i : I) → a.Cell m R (b.code i))

def packet (i : I) : a.Packet m t R := (⟨b.code i, c i⟩, b.mask A g i)

theorem received_eq (put : Bool) (i : I) (u : (b.code i).Req A) :
    a.received m t R (b.packet a g c i) (fun j => b.packet a g c (g.addr j i)) put u =
      b.incoming a m (fun j => (c j).2.1) put i u := by
  rw [incoming, ← g.image i, sum_image (g.distinct i)]
  change (∑ j, ∑ v ∈ univ.filter (fun v => b.mask A g i j ⟨_, u⟩ ⟨b.code (g.addr j i), v⟩ = true),
    a.changeAt (b.code (g.addr j i)) m (c (g.addr j i)).2.1 put (.inl v)) = _
  simp only [mask_test]
  rw [← sum_subset (subset_univ (g.use i)) (fun j _ hj => by simp [hj])]
  refine sum_congr rfl fun j hj => ?_
  simp only [hj, true_and, sent, eq_comm]

theorem checked (μ d : ℕ) :
    (∀ i, a.test m t R μ d (b.packet a g c i) (fun j => b.packet a g c (g.addr j i))) ↔
    b.Checks a μ d m (fun i x => ((c i).1 x).val) (fun i => (c i).2.1)
      (fun i x => ((c i).2.2 x).val) := by
  simp only [Atlas.test, Checks, funext_iff, localNext]
  refine forall_congr' fun i => and_congr Iff.rfl (forall_congr' fun u => ?_)
  erw [received_eq, received_eq]
  rfl

end Market
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Packing the fixed groups for a hop

Round the common group size up to a power of two. This wastes at
most a factor of two, and allows the smaller groups to be packed
whole into dyadic groups of the prescribed capacity.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Coloring
open scoped Classical

private theorem dyadic_round (n : ℕ) (hn : 0 < n) : 2 ^ (Nat.clog 2 n) ≤ n * 2 := by
  cases he : Nat.clog 2 n with
  | zero => simp; omega
  | succ k =>
    rw [pow_succ]
    exact Nat.mul_le_mul_right 2 (Nat.pow_lt_of_lt_clog (show k < Nat.clog 2 n by omega)).le

private theorem group_chart (A D : Type) [Fintype A] [Fintype D] [Nonempty D] (h b : ℕ)
    (hb : b ≤ h) (hd : Fintype.card D ≤ 2 ^ b) (ha : Fintype.card A * Fintype.card D ≤ 2 ^ (h + 1)) :
    ∃ f : A × D ↪ B (h + 2 - b) × B b, ∀ i j : A × D, i.1 = j.1 → (f i).1 = (f j).1 := by
  let t := Nat.clog 2 (Fintype.card D)
  have ht : t ≤ b := Nat.clog_le_of_le_pow hd
  have hd' : Fintype.card A * 2 ^ t ≤ 2 ^ (h + 2) := calc
    _ ≤ Fintype.card A * (Fintype.card D * 2) :=
      Nat.mul_le_mul_left _ (dyadic_round _ Fintype.card_pos)
    _ ≤ 2 ^ (h + 1) * 2 := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ ha
    _ = _ := (pow_succ _ _).symm
  obtain ⟨a⟩ : Nonempty (A ↪ B (h + 2 - b) × B (b - t)) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_prod, Fintype.card_fin, ← pow_add]
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos t)
    rwa [← pow_add, show h + 2 - b + (b - t) + t = h + 2 by omega]
  obtain ⟨d⟩ : Nonempty (D ↪ B t) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) _
  let f : B (b - t) × B t ≃ B b := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fin, ← pow_add, Nat.sub_add_cancel ht])
  let g := (a.prodMap d).trans ((Equiv.prodAssoc _ _ _).toEmbedding.trans
    ((Equiv.refl _).prodCongr f).toEmbedding)
  exact ⟨g, fun _ _ he => congrArg (fun i => (a i).1) he⟩

/-- One packing works at the given height for all input permutations.
The group index is unchanged by the selected controller. -/
theorem Routes.grouping {F : Type} [Field F] {m : ℕ} (T : Routes F m)
    {g : controllers F T.embed} (hg : g ∈ T.params.core) (h b : ℕ)
    (hb : h / m + T.overhead ≤ b) (hb' : b ≤ h) :
    ∃ f : B (h + 1) ↪ B (h + 2 - b) × B b, ∀ σ i, (f ((T.action h σ).smul g i)).1 = (f i).1 := by
  obtain ⟨A, D, _, _, s, hd, hs⟩ := T.groups g hg h
  have : Nonempty D := ⟨(s (Classical.arbitrary _)).2⟩
  have ha : Fintype.card A * Fintype.card D ≤ 2 ^ (h + 1) := by
    rw [← Fintype.card_prod, ← Fintype.card_congr s]
    exact (T.size h).2.le
  obtain ⟨u, hu⟩ := group_chart A D h b hb' (hd.trans (Nat.pow_le_pow_right (by decide) hb)) ha
  obtain ⟨v⟩ : Nonempty (B (h + 1) ↪ B (h + 2 - b) × B b) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_prod, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair ((T.embed h).trans v) (s.toEmbedding.trans u)
    ((T.embed h).trans v).injective (s.toEmbedding.trans u).injective
  let f := v.trans p.toEmbedding
  have he (i : T.labels h) : f (T.embed h i) = u (s i) := hp i
  refine ⟨f, fun σ i => ?_⟩
  let q := g.val h (σ.viaEmbedding (T.base h))
  change (f (q.viaEmbedding (T.embed h) i)).1 = _
  by_cases hi : i ∈ Set.range (T.embed h)
  · obtain ⟨j, rfl⟩ := hi
    rw [Equiv.Perm.viaEmbedding_apply, he, he]
    exact hu _ _ (hs _ _)
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hi]

/-- Ports using the same generator retain a common group across each
hop. A group has at most the slot multiplicity times the site capacity. -/
theorem Routes.portGroup {F : Type} [Field F] {m : ℕ} (T : Routes F m)
    (h b p : ℕ) (hb : h / m + T.overhead ≤ b) (hb' : b ≤ h) (f : B p → T.params.core) :
    ∃ group : B (h + 1) × B p → ℕ,
      (∀ i, (Finset.univ.filter (fun k => group k = i)).card ≤ 2 ^ (b + p)) ∧
      ∀ σ x y i j, f i = f j → (T.action h σ).smul (f i).val x = y →
        group (x, i) = group (y, j) := by
  choose d hd using fun g : T.params.core => T.grouping g.property h b hb hb'
  let group := fun k : B (h + 1) × B p => (d (f k.2) k.1).1.val
  refine ⟨group, ?_, ?_⟩
  · intro i
    let g := fun k : B (h + 1) × B p => ((d (f k.2) k.1).2, k.2)
    have he : (Finset.univ.filter (fun k => group k = i)).card ≤
        (Finset.univ : Finset (B b × B p)).card := by
      refine Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) ?_
      rintro ⟨x, j⟩ hx ⟨y, l⟩ hy hxy
      obtain ⟨he, rfl⟩ := Prod.mk.inj hxy
      have hh := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      exact Prod.ext ((d (f j)).injective (Prod.ext (Fin.ext hh) he)) rfl
    simpa [pow_add] using he
  · intro σ x y i j he hh
    subst y
    change (d (f i) x).1.val = (d (f j) ((T.action h σ).smul (f i).val x)).1.val
    rw [← he, hd]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Routing.Control.Keys -/

/-!
# Ordering disjoint blocks by local keys

Only the keys of nonempty blocks need to be distinct. In particular
unused centers do not need to be globally ordered.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Finset
variable {J : Type} [Fintype J] (v key : J → ℕ)

def offset (j : J) := ∑ i ∈ univ.filter (fun i => key i < key j), v i

private theorem offset_le (j : J) (A : Finset J) (hA : ∀ i, key i ≤ key j → i ∈ A) :
    offset v key j + v j ≤ ∑ i ∈ A, v i := by
  classical
  let S := univ.filter fun i => key i < key j
  have he : j ∉ S := by simp [S]
  have hs : insert j S ⊆ A := insert_subset (hA j le_rfl)
    (fun i hi => hA i (mem_filter.mp hi).2.le)
  have h := sum_le_sum_of_subset (f := v) hs
  rw [sum_insert he, add_comm] at h
  exact h

def offsetIndex (u : Σ j, Fin (v j)) : Fin (∑ i, v i) :=
  ⟨offset v key u.1 + u.2.val,
    (Nat.add_lt_add_left u.2.isLt _).trans_le (offset_le v key u.1 univ (fun i _ => mem_univ i))⟩

theorem offset_lt {u z : Σ j, Fin (v j)} (h : key u.1 < key z.1) :
    offsetIndex v key u < offsetIndex v key z := by
  have e : offset v key u.1 + v u.1 ≤ offset v key z.1 :=
    offset_le v key _ _ fun i hi => mem_filter.mpr ⟨mem_univ _, hi.trans_lt h⟩
  exact ((Nat.add_lt_add_left u.2.isLt _).trans_le e).trans_le (Nat.le_add_right _ _)

def Ordered : Prop := ∀ i j, v i ≠ 0 → v j ≠ 0 → key i = key j → i = j

def pack (h : Ordered v key) : (Σ j, Fin (v j)) ≃ Fin (∑ i, v i) :=
  Equiv.ofBijective (offsetIndex v key) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp⟩
    rintro ⟨i, x⟩ ⟨j, y⟩ he
    have hk : key i = key j := by
      rcases lt_trichotomy (key i) (key j) with h | h | h
      · exact ((offset_lt v key (u := ⟨i, x⟩) (z := ⟨j, y⟩) h).ne he).elim
      · exact h
      · exact ((offset_lt v key (u := ⟨j, y⟩) (z := ⟨i, x⟩) h).ne he.symm).elim
    have hij := h i j (Nat.ne_of_gt (Nat.zero_lt_of_lt x.isLt))
      (Nat.ne_of_gt (Nat.zero_lt_of_lt y.isLt)) hk
    subst j
    exact congrArg (fun t : Fin (v i) => (⟨i, t⟩ : Σ j, Fin (v j)))
      (Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))))

theorem pack_val (h : Ordered v key) (j : J) (i : Fin (v j)) :
    (pack v key h ⟨j, i⟩).val = offset v key j + i := rfl

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Decor
open scoped Classical

variable {G : Type} [Group G] {q : ℕ} {X : Type*}

def shift (a : G) (r : Decor G q) : Decor G q := ⟨r.toRoot.shift a, r.mark⟩

theorem Local.shift {f : Decor G q → X} (h : Local f) (a : G) : Local (f ∘ Decor.shift a) := by
  obtain ⟨E, hE⟩ := h
  refine ⟨E.image (· * a), fun r s he hm => hE _ _ ?_ ?_⟩
  · intro x hx y hy
    have hh := he _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)
    simp only [Root.see, Root.label, Decor.shift, Root.shift, mul_smul] at hh ⊢
    exact hh
  · intro x hx
    have hh := hm _ (Finset.mem_image_of_mem _ hx)
    simp only [Root.label, Decor.shift, Root.shift, mul_smul] at hh ⊢
    exact hh

end OAI.LinearAlgebra.MatrixExponent.Routing.Decor
end

/-!
# Addressing overlapping action balls

Two centers are neighbors precisely when they differ by a product
of two radius words, one inverted. A fixed list enumerates these
products, and its first occurrence of each label is used.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open scoped Classical Pointwise

variable {G I : Type} [Group G] [MulAction G I] (H : Finset G) (r : ℕ)

namespace Root

variable {t : ℕ} (w : Fin (2 ^ t) → G)

def first (x : Root G) := Finset.univ.filter fun j : Fin (2 ^ t) =>
  ∀ l, x.see (w l) (w j) = true → j ≤ l

theorem local_first : Local (first w) := by
  have h : Local (fun x : Root G => fun j l => x.see (w l) (w j)) :=
    local_pi fun j => local_pi fun l => local_see _ _
  exact h.map (fun f => Finset.univ.filter fun j => ∀ l, f j l = true → j ≤ l)

theorem first_char (x : Root G) (j : Fin (2 ^ t)) :
    j ∈ x.first w ↔ ∀ l, x.label (w l) = x.label (w j) → j ≤ l := by
  simp only [first, Finset.mem_filter, Finset.mem_univ, true_and, see, decide_eq_true_eq]

theorem first_distinct (x : Root G) : Set.InjOn (fun j => x.label (w j)) (x.first w) :=
  fun _ hi _ hj he => le_antisymm ((first_char _ _ _).mp hi _ he.symm)
    ((first_char _ _ _).mp hj _ he)

theorem first_rep (x : Root G) (j : Fin (2 ^ t)) :
    ∃ i ∈ x.first w, x.label (w i) = x.label (w j) := by
  let u := Finset.univ.filter fun l => x.label (w l) = x.label (w j)
  have hu : u.Nonempty := ⟨j, by simp [u]⟩
  have hj := (Finset.mem_filter.mp (u.min'_mem hu)).2
  exact ⟨u.min' hu, (first_char _ _ _).mpr fun l hl =>
    u.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.trans hj⟩), hj⟩

end Root

def offsets := H ^ r * (H ^ r)⁻¹

theorem exists_offsets (hH : 1 ∈ H) :
    ∃ t : ℕ, ∃ w : Fin (2 ^ t) → G, Set.range w = offsets H r := by
  let D := offsets H r
  have hD : D.Nonempty := by
    have h := Finset.one_mem_pow (n := r) hH
    exact ⟨_, Finset.mul_mem_mul h (Finset.inv_mem_inv h)⟩
  let _ : Nonempty D := hD.to_subtype
  let f := D.equivFin.toEmbedding.trans (Fin.castLEEmb Nat.lt_two_pow_self.le)
  refine ⟨D.card, fun j => (Function.invFun f j).val, Set.ext fun x => ?_⟩
  exact ⟨fun ⟨_, he⟩ => he ▸ (Function.invFun f _).property,
    fun h => ⟨f ⟨x, h⟩, congrArg Subtype.val (Function.leftInverse_invFun f.injective _)⟩⟩

variable [Fintype I] (hH : 1 ∈ H) (g : G) (hg : g ∈ H ^ r)

omit [Fintype I] in
theorem market_support (i : I) : (market H hH r g hg).support i = ball H r i := by
  ext j
  rw [Market.support, Finset.mem_map]
  constructor
  · rintro ⟨t, _, rfl⟩
    exact (labels H hH r g hg i t).property
  · intro h
    obtain ⟨t, ht⟩ := (labels H hH r g hg i).surjective ⟨j, h⟩
    exact ⟨t, Finset.mem_univ _, congrArg Subtype.val ht⟩

variable [DecidableEq I]

theorem market_neighbors (i j : I) :
    j ∈ (market H hH r g hg).neighbors i ↔ ∃ a ∈ offsets H r, a • i = j := by
  simp only [Market.neighbors, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    market_support, ball, Finset.mem_image]
  constructor
  · rintro ⟨x, ⟨a, ha, rfl⟩, b, hb, he⟩
    exact ⟨b * a⁻¹, Finset.mul_mem_mul hb (Finset.inv_mem_inv ha),
      by rw [mul_smul, ← he, smul_inv_smul]⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_mul.mp ha
    exact ⟨c • i, ⟨c⁻¹, by simpa using hc, by rw [inv_inv]⟩,
      b, hb, by rw [mul_smul, inv_smul_smul]⟩

def marketPorts {t : ℕ} (w : Fin (2 ^ t) → G) (hw : Set.range w = offsets H r) :
    (market (I := I) H hH r g hg).Ports t where
  addr j i := w j • i
  use i := Root.first w ⟨I, i⟩
  distinct i := Root.first_distinct w ⟨I, i⟩
  image i := by
    ext j
    rw [market_neighbors, Finset.mem_image]
    constructor
    · rintro ⟨l, _, he⟩
      exact ⟨w l, Set.ext_iff.mp hw _ |>.mp ⟨l, rfl⟩, he⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := (Set.ext_iff.mp hw _).mpr ha
      exact Root.first_rep w ⟨I, i⟩ l

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# The control metadata uses only a bounded orbit diagram

In particular, comparing two request tuples does not require forming
an array indexed by every possible tuple of global labels.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical Pointwise

variable {G K S : Type} [Group G] [Field K] [Fintype S] [DecidableEq S]
  (A : Finset (Tensor K S)) (H : Finset G) (r : ℕ) (hH : 1 ∈ H) (g : G) (hg : g ∈ H ^ r)
  {t : ℕ} (w : Fin (2 ^ t) → G)

abbrev Mask (N t : ℕ) (A : Finset (Tensor K S)) := Fin (2 ^ t) → Key N A → Key N A → Bool

private def agreeSlots (a b : Board H r) (same : Bool) (names : ↥(H ^ r) → ↥(H ^ r) → Bool) :
    a.1.Req A → b.1.Req A → Prop
  | none, none => same = true
  | some (x, i), some (y, j) => i = j ∧ ∀ s, names (a.2 (x s)) (b.2 (y s)) = true
  | _, _ => False

private def linksAt (a b : Board H r) (use : Prop) (same : Bool)
    (names : ↥(H ^ r) → ↥(H ^ r) → Bool) (x y : Key (H ^ r).card A) : Bool :=
  decide (use ∧ ∃ u v, x = ⟨a.1, u⟩ ∧ y = ⟨b.1, v⟩ ∧ agreeSlots A H r a b same names u v)

def observations (x : Root G) : Mask (H ^ r).card t A := fun j =>
  linksAt A H r (Board.choose H r hH g hg x) (Board.choose H r hH g hg (x.shift (w j)))
    (j ∈ x.first w) (x.see 1 (w j)) (fun u v => x.see u.val⁻¹ (v.val⁻¹ * w j))

theorem local_observations : Root.Local (observations A H r hH g hg w) := by
  apply Root.local_pi
  intro j
  have he : Root.Local (fun x : Root G => fun u v : ↥(H ^ r) => x.see u.val⁻¹ (v.val⁻¹ * w j)) :=
    Root.local_pi fun _ => Root.local_pi fun _ => Root.local_see _ _
  have h := Board.local_choose H r hH g hg
  exact ((h.pair (h.shift (w j))).pair
    ((Root.local_first w).pair ((Root.local_see 1 (w j)).pair he))).map
      fun y => linksAt A H r y.1.1 y.1.2 (j ∈ y.2.1) y.2.2.1 y.2.2.2

variable {I : Type} [MulAction G I] [Fintype I] [DecidableEq I] (hw : Set.range w = offsets H r)

theorem observations_eq (i : I) :
    observations A H r hH g hg w ⟨I, i⟩ =
      (market H hH r g hg).mask A (marketPorts H r hH g hg w hw) i := by
  let b := market (I := I) H hH r g hg
  let x : Root G := ⟨I, i⟩
  let p := board H hH r g hg i
  funext j l n
  let y := w j • i
  let q := board H hH r g hg y
  let names := fun u v : ↥(H ^ r) => x.see u.val⁻¹ (v.val⁻¹ * w j)
  have he (u : p.1.Req A) (v : q.1.Req A) :
      agreeSlots A H r p q (x.see 1 (w j)) names u v ↔ b.request A i u = b.request A y v := by
    erw [b.request_eq]
    rcases u with _ | ⟨u, k⟩ <;> rcases v with _ | ⟨v, k'⟩
    · simp only [agreeSlots, Root.see, decide_eq_true_eq]
      change 1 • i = y ↔ i = y
      rw [one_smul]
    · rfl
    · rfl
    · simp only [agreeSlots, names, Root.see, decide_eq_true_eq]
      change (k = k' ∧ ∀ s, p.word (u s) • i = (q.word (v s) * w j) • i) ↔
        (k = k' ∧ ∀ s, p.word (u s) • i = q.word (v s) • (w j • i))
      simp only [mul_smul]
  apply Bool.eq_iff_iff.mpr
  simp only [observations, linksAt, Market.mask, decide_eq_true_eq]
  change (j ∈ x.first w ∧ ∃ u v, l = ⟨p.1, u⟩ ∧ n = ⟨q.1, v⟩ ∧
    agreeSlots A H r p q (x.see 1 (w j)) names u v) ↔ _
  simp only [he]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# A bounded local transcript of a whole schedule

A transcript records the initial stocks, the successive decisions
and the stocks after each round. The initial state and the local
update tests characterize the image of the branch encoding.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S]
  [Fintype I] [DecidableEq I] {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}

namespace Atlas
variable (a : Atlas N A M ρ) (m R : ℕ) (s : Shape N)

abbrev Timeline : ℕ → Type 1
  | 0 => ULift (s.Req A → Fin (R + 1))
  | k + 1 => (s.Req A → Fin (R + 1)) × a.Record s m × Timeline k

instance finiteTimeline (k : ℕ) : Finite (a.Timeline m R s k) := by
  have _ : Finite (a.Record s m) := inferInstance
  induction k with
  | zero => unfold Timeline; infer_instance
  | succ k ih => unfold Timeline; infer_instance

def start : (k : ℕ) → a.Timeline m R s k → s.Req A → Fin (R + 1)
  | 0, t => t.down
  | _ + 1, t => t.1

end Atlas

namespace Market

variable (b : Market I N) (a : Atlas N A M ρ) (μ d m R : ℕ)

abbrev Path := Protocol.Branch (b.payload A) (b.decision a μ d m)
abbrev Logset (k : ℕ) := ∀ i, a.Timeline m R (b.code i) k

def initialLog {k : ℕ} (x : b.Logset a m R k) (i : I) (j : (b.code i).Req A) :=
  (a.start m R _ k (x i) j).val

def checkedLog : (k : ℕ) → b.Logset a m R k → Prop
  | 0, _ => True
  | k + 1, x =>
    let y := fun i => (x i).2.2
    b.Checks a μ d m (b.initialLog a m R x) (fun i => (x i).2.1) (b.initialLog a m R y) ∧
      checkedLog k y

def project (z : b.Request A → ℕ) (i : I) (j : (b.code i).Req A) : Fin (R + 1) :=
  ⟨min (b.localStock A z i j) R, Nat.lt_succ_of_le (min_le_right _ _)⟩

def encodeLog : (k : ℕ) → (z : b.Request A → ℕ) → b.Path a μ d m k z → b.Logset a m R k
  | 0, z, _ => fun i => ⟨b.project R z i⟩
  | k + 1, z, u => fun i =>
    (b.project R z i, b.record a (b.stockPrice (M := M) μ d z) m u.1 i,
      encodeLog k (b.after a μ d m z u.1) u.2 i)

theorem encodeLog_injective (k : ℕ) (z : b.Request A → ℕ) :
    Function.Injective (b.encodeLog a μ d m R k z) := by
  induction k generalizing z with
  | zero => exact fun u v _ => Subsingleton.elim (α := Unit) u v
  | succ k ih =>
    rintro ⟨u, v⟩ ⟨u', v'⟩ he
    have hu : u = u' := b.record_injective a (b.stockPrice (M := M) μ d z) m
      (funext fun i => congrArg (fun x => x.2.1) (congrFun he i))
    subst u'
    have hv : v = v' := ih _ (funext fun i => congrArg (fun x => x.2.2) (congrFun he i))
    rw [hv]

variable [Nonempty S]

def rateBound := N * (2 * a.capacity * m) + 1

theorem encodeLog_spec (room : a.Room m) (hm : 1 ≤ M) (hd : d ≤ M)
    (k : ℕ) (z : b.Request A → ℕ) (hz : ∀ i, z i + k * rateBound a m ≤ R)
    (x : b.Logset a m R k) :
    (b.initialLog a m R x = b.localStock A z ∧ b.checkedLog a μ d m R k x) ↔
      ∃ u, b.encodeLog a μ d m R k z u = x := by
  have init (k : ℕ) (z : b.Request A → ℕ) (hz : ∀ i, z i + k * rateBound a m ≤ R)
      (u : b.Path a μ d m k z) :
      b.initialLog a m R (b.encodeLog a μ d m R k z u) = b.localStock A z := by
    funext i j
    have h : b.localStock A z i j ≤ R := (Nat.le_add_right _ _).trans (hz _)
    cases k <;> exact min_eq_left h
  induction k generalizing z with
  | zero =>
    constructor
    · rintro ⟨hx, _⟩
      refine ⟨(), funext fun i => ULift.ext _ _ (funext fun j => Fin.ext ?_)⟩
      exact congrFun (congrFun ((init _ z hz ()).trans hx.symm) i) j
    · rintro ⟨u, rfl⟩
      exact ⟨init _ _ hz u, trivial⟩
  | succ k ih =>
    have hb (u : (b.decision a μ d m z).choice) (i) :
        b.after a μ d m z u i + k * rateBound a m ≤ R := by
      have ht := b.after_bound a μ d m room hm hd z u i
      have hh := hz i
      rw [Nat.succ_mul] at hh
      unfold rateBound at hh ⊢
      omega
    constructor
    · rintro ⟨hx, hs, ht⟩
      rw [hx, b.checks_iff] at hs
      obtain ⟨u, ⟨hu, hu'⟩, _⟩ := hs
      obtain ⟨v, hv⟩ := (ih _ (hb u) _).mp ⟨hu', ht⟩
      let j : b.Path a μ d m (k + 1) z := ⟨u, v⟩
      refine ⟨j, funext fun i => Prod.ext ?_ (Prod.ext (congrFun hu i) (congrFun hv i))⟩
      exact funext fun y => Fin.ext (congrFun (congrFun ((init _ z hz j).trans hx.symm) i) y)
    · rintro ⟨u, rfl⟩
      have ht := (ih _ (hb u.1) _).mpr ⟨u.2, rfl⟩
      refine ⟨init _ _ hz u, ?_, ht.2⟩
      rw [init _ _ hz u, b.checks_iff]
      exact ⟨u.1, ⟨rfl, ht.1⟩, fun _ h => b.record_injective a _ m h.1⟩

end Market
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Local allocation of copies

A request is held at the same home by all its users. Their common
ordering is given by the list of neighbors at that home.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Market
open Spectral Finset
open scoped Classical

variable {I S K : Type} [Fintype I] [DecidableEq I] [Field K] [Fintype S] [DecidableEq S]
  {N t M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)} {b : Market I N}

namespace Ports

variable (g : b.Ports t)

def key (x i : I) : ℕ := ∑ j ∈ g.use x, if g.addr j x = i then j.val else 0

theorem key_addr (x : I) (j : Fin (2 ^ t)) (hj : j ∈ g.use x) :
    g.key x (g.addr j x) = j.val := by
  unfold key
  rw [sum_eq_single j]
  · simp
  · intro k hk hne
    exact if_neg (fun he => hne (g.distinct x hk hj he))
  · exact fun h => (h hj).elim

theorem key_inj (x : I) : Set.InjOn (g.key x) (b.neighbors x) := by
  rw [← g.image]
  intro i hi j hj hk
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
  rw [key_addr _ _ _ hu, key_addr _ _ _ hv] at hk
  rw [Fin.ext hk]

end Ports

variable (b) (a : Atlas N A M ρ) (p : b.Request A → ℝ) (m : ℕ)

theorem core_owner (j : b.active a p) (h : (b.localMove a p m j).choice) (e : b.Edge)
    (he : (b.localMove a p m j).core h e ≠ 0) : j.val = e.1 := by
  obtain ⟨i, hi⟩ := (b.moveAt a p j).trade_edge _ _ _ _ _ he
  rcases i with x | y
  · contradiction
  · exact congrArg Sigma.fst (Sum.inr.inj hi)

variable [Nonempty S] (g : b.Ports t)

def position (x : b.Request A) (j : b.active a p) : ℕ := g.key (b.home A x) j

theorem ordered (x : b.Request A) (v : b.active a p → ℕ)
    (hv : ∀ j, v j ≠ 0 → (b.localMove a p m j).affects x) :
    Ordered v (b.position a p g x) := by
  have hn (j : b.active a p) (hj : v j ≠ 0) : j.val ∈ b.neighbors (b.home A x) := by
    obtain ⟨k, hk⟩ := (b.moveAt a p j).flex_support _ _ _ (hv j hj)
    refine mem_biUnion.mpr ⟨b.home A x, mem_map.mpr ⟨_, mem_univ _, b.origin _⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, b.home_mem A _ _ _ hk⟩
  exact fun i j hi hj he => Subtype.ext (g.key_inj _ (hn i hi) (hn j hj) he)

def allocation : Protocol.Allocation (b.localMove a p m) where
  take x := (pack (fun j => (b.localMove a p m j).take x) (b.position a p g x)
    (b.ordered a p m g x _ (fun _ h => .inl h))).symm
  put h x := (pack (fun j => (b.localMove a p m j).put (h j) x) (b.position a p g x)
    (b.ordered a p m g x _ (fun _ e => .inr ⟨_, e⟩))).symm
  core h e := (pack (fun j => (b.localMove a p m j).core (h j) e) (fun _ => 0)
    (fun i j hi hj _ => Subtype.ext
      ((b.core_owner a p m i _ _ hi).trans (b.core_owner a p m j _ _ hj).symm))).symm

end OAI.LinearAlgebra.MatrixExponent.Routing.Market
end

/-!
# Designating one supplier per request

Use the first center in the common order at the request's home.
After this choice the route itself is fixed by the local shape.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Finset
open scoped Classical
variable {K S I : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  {N t : ℕ} (A : Finset (Tensor K S)) (d M : ℕ)

namespace Shape
variable (s : Shape N) (x : s.Req A)

def priceCap := if x = none then d else M

def route : s.2.edges → ℕ :=
  if h : s.2.Direct K (s.2.tensor A (.inl x)) (s.priceCap A d M x) then h.choose else 0

theorem route_spec (h : s.2.Direct K (s.2.tensor A (.inl x)) (s.priceCap A d M x)) :
    (∑ e, s.route A d M x e) ≤ s.priceCap A d M x ∧
    s.2.tensor A (.inl x) ≤ Stock.bundle (s.2.wire K) (s.route A d M x) := by
  rw [route, dif_pos h]
  exact h.choose_spec

end Shape

namespace Market
variable (b : Market I N)

omit [Fintype I] [DecidableEq I] in
theorem local_route (h : b.ready A d) (hc : UniformCap N A M)
    (i : I) (x : (b.code i).Req A) :
    (b.shape i).Direct K ((b.shape i).tensor A (.inl x)) ((b.code i).priceCap A d M x) := by
  cases x with
  | none => exact h i
  | some u => exact hc (b.code i) (.inl (some u))

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
theorem priceCap_eq (i : I) (x : (b.code i).Req A) :
    ((b.code i).priceCap A d M x : ℝ) = b.cap A d M (b.request A i x) := by
  rcases x with _ | ⟨z, j⟩ <;> rfl

variable [Nonempty S] (g : b.Ports t)

abbrev Source := Σ i, (b.code i).Req A

def requestOf (u : b.Source A) := b.request A u.1 u.2

def earliest (x : b.Request A) (u : b.Source A) : Prop :=
  b.requestOf A u = x ∧ ∀ v : b.Source A, b.requestOf A v = x →
    g.key (b.home A x) u.1 ≤ g.key (b.home A x) v.1

theorem depot_exists (x : b.Request A) : ∃! u, b.earliest A g x u := by
  let key (u : b.Source A) := g.key (b.home A x) u.1
  let P (n : ℕ) := ∃ u : b.Source A, b.requestOf A u = x ∧ key u = n
  have h : ∃ n, P n := by
    obtain ⟨i, j, h⟩ := b.request_surj A x
    exact ⟨_, ⟨i, j⟩, h, rfl⟩
  obtain ⟨u, hu, hk⟩ := Nat.find_spec h
  have min' (v : b.Source A) (hv : b.requestOf A v = x) : key u ≤ key v :=
    hk.le.trans (Nat.find_min' h ⟨v, hv, rfl⟩)
  refine ⟨u, ⟨hu, min'⟩, fun v hv => ?_⟩
  have hn (w : b.Source A) (hw : b.requestOf A w = x) : w.1 ∈ b.neighbors (b.home A x) := by
    refine mem_biUnion.mpr ⟨b.home A x, mem_map.mpr ⟨_, mem_univ _, b.origin _⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, b.home_mem A _ (.inl w.2) _ (congrArg Sum.inl hw)⟩
  have he := g.key_inj _ (hn v hv.1) (hn u hu) (le_antisymm (hv.2 u hu) (min' v hv.1))
  rcases u with ⟨i, u⟩
  rcases v with ⟨j, v⟩
  change j = i at he
  subst j
  have e : b.assign A i (.inl v) = b.assign A i (.inl u) := congrArg Sum.inl (hv.1.trans hu.symm)
  rw [Sum.inl.inj (b.assign_injective A i e)]

def depot (x : b.Request A) := (b.depot_exists A g x).exists.choose

theorem depot_spec (x : b.Request A) : b.earliest A g x (b.depot A g x) :=
  (b.depot_exists A g x).exists.choose_spec

theorem depot_iff (u : b.Source A) :
    b.depot A g (b.requestOf A u) = u ↔
      ∀ j ∈ b.neighbors u.1, ∀ v, b.request A j v = b.requestOf A u →
        g.key (b.home A (b.requestOf A u)) u.1 ≤ g.key (b.home A (b.requestOf A u)) j := by
  constructor
  · intro h j _ v hv
    have he := (b.depot_spec A g (b.requestOf A u)).2 ⟨j, v⟩ hv
    rwa [h] at he
  · intro h
    refine (b.depot_exists A g _).unique (b.depot_spec A g _) ⟨rfl, fun v hv => ?_⟩
    exact h _ (b.overlap_neighbor A _ _ _ _ hv.symm) _ hv

def tally (x : b.Request A) : b.Edge → ℕ :=
  let u := b.depot A g x
  Stock.collect (fun e => ⟨u.1, e⟩) ((b.code u.1).route A d M u.2)

theorem tally_cost (h : b.ready A d) (hc : UniformCap N A M) (x : b.Request A) :
    (∑ e, b.tally A d M g x e : ℕ) ≤ b.cap A d M x := by
  let u := b.depot A g x
  have he := ((b.code u.1).route_spec A d M u.2 (b.local_route A d M h hc u.1 u.2)).1
  change (↑(∑ e, Stock.collect (fun t => (⟨u.1, t⟩ : b.Edge)) ((b.code u.1).route A d M u.2) e) : ℝ) ≤ _
  rw [show (∑ e, Stock.collect _ _ e) = ∑ e, (b.code u.1).route A d M u.2 e
    from sum_fiberwise _ _ _]
  exact (Nat.cast_le.mpr he).trans_eq ((b.priceCap_eq A d M u.1 u.2).trans
    (congrArg _ (b.depot_spec A g x).1))

end Market
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Computing allocation keys from local orbit observations
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical Pointwise
variable {G K S : Type} [Group G] [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  {H : Finset G} {r t : ℕ} (w : Fin (2 ^ t) → G)

namespace Root

def index (a b : G) (x : Root G) : ℕ :=
  ∑ i ∈ first w (x.shift a), if x.see (w i * a) b then i.val else 0

theorem index_local (a b : G) : Local (index w a b) := by
  have h : Local (fun x : Root G => fun j => x.see (w j * a) b) :=
    local_pi (fun j => local_see _ _)
  exact (((local_first w).shift a).pair h).map
    (fun y => ∑ i ∈ y.1, if y.2 i then i.val else 0)

end Root

variable (A : Finset (Tensor K S))

def Board.home (b : Board H r) : b.1.Req A → G
  | none => 1
  | some (z, _) => b.word (z (Classical.arbitrary S))

variable (H) (hH : 1 ∈ H) (r) (g : G) (hg : g ∈ H ^ r)

def keys (x : Root G) (j : Fin (2 ^ t)) (u : Key (H ^ r).card A) : ℕ :=
  let b := Board.choose H r hH g hg x
  if h : u.1 = b.1 then x.index w (b.home A (h ▸ u.2)) (w j) else 0

omit [DecidableEq S] in
theorem local_keys : Root.Local (keys H r w A hH g hg) := by
  have h : Root.Local (fun x : Root G => fun (b : Board H r) (v : b.1.Req A) (j : Fin (2 ^ t)) =>
      x.index w (b.home A v) (w j)) :=
    Root.local_pi fun _ => Root.local_pi fun _ => Root.local_pi fun _ => Root.index_local _ _ _
  exact ((Board.local_choose H r hH g hg).pair h).map
    (fun y j (u : Key (H ^ r).card A) => if h : u.1 = y.1.1 then y.2 y.1 (h ▸ u.2) j else 0)

variable {I : Type} [MulAction G I] [Fintype I] [DecidableEq I] (hw : Set.range w = offsets H r)

theorem index_eq (i : I) (a b : G) :
    Root.index w a b ⟨I, i⟩ = (marketPorts H r hH g hg w hw).key (a • i) (b • i) := by
  unfold Root.index Market.Ports.key
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Root.see, decide_eq_true_eq]
  change (if (w j * a) • i = b • i then j.val else 0) = _
  simp only [mul_smul, marketPorts]
  congr

omit [DecidableEq S] in
theorem keys_eq (i : I) (j : Fin (2 ^ t)) (u : ((market H hH r g hg).code i).Req A) :
    let b := market H hH r g hg
    keys H r w A hH g hg ⟨I, i⟩ j ⟨b.code i, u⟩ =
      (marketPorts H r hH g hg w hw).key (b.home A (b.request A i u)) (w j • i) := by
  let b := market (I := I) H hH r g hg
  let x := board H hH r g hg i
  have he : x.home A u • i = b.home A (b.request A i u) := by
    rcases u with _ | ⟨z, k⟩
    · exact one_smul _ _
    · rfl
  dsimp only [keys]
  rw [dif_pos (show b.code i = x.1 from rfl)]
  exact (index_eq H r w hH g hg hw i (x.home A u) (w j)).trans
    (congrArg (fun y => (marketPorts H r hH g hg w hw).key y (w j • i)) he)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Assembly.RetagStore -/

/-! # Pinning the unused suffix of each payload slot -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Payload

open Coloring Transcript
open scoped Classical

variable {m V k : ℕ} (p : Payload m V k)

abbrev Lengths (m V k : ℕ) := Fmt.pi (fun _ : Slot (2 ^ m) V k => Format.addr (k + 1))

def used (s : Slot (2 ^ m) V k) := (p.seat.read s).elim 0 p.length

def lengths : (Lengths m V k).obj := fun s => ⟨p.used s, by
  unfold used
  cases p.seat.read s with
  | none => exact Nat.two_pow_pos _
  | some i =>
    change p.length i < 2 ^ (k + 1)
    rw [pow_succ]
    have := Nat.two_pow_pos k
    have := p.longest i
    omega⟩

def mask (x : (Lengths m V k).obj) (i : Fmt.Port m V k) := decide ((x i.1).val ≤ i.2.val)

theorem occupied (i : Fmt.Port m V k) : i ∈ Set.range p.wire ↔ i.2.val < p.used i.1 := by
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    change b.val < p.used (p.seat.write a)
    rw [used, (p.seat.valid _ _).mpr rfl]
    exact b.isLt
  · rcases i with ⟨i, b⟩
    intro hi
    change b.val < (p.seat.read i).elim 0 p.length at hi
    cases h : p.seat.read i with
    | none => simp [h] at hi
    | some a =>
      have ha := (p.seat.valid _ _).mp h
      subst i
      rw [h] at hi
      exact ⟨⟨a, b.val, hi⟩, rfl⟩

theorem mask_eq (i : Fmt.Port m V k) : mask p.lengths i = decide (i ∉ Set.range p.wire) := by
  apply Bool.eq_iff_iff.mpr
  simp only [mask, lengths, decide_eq_true_eq, occupied, not_lt]
  exact decide_eq_true_iff

variable {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}

private theorem threshold (j w : ℕ) :
    Circuit F (.addr w) (Fmt.raw (B j)) (fun x i => decide (x.val ≤ i.val)) (2000 * 2 ^ j * (w + 1)) := by
  have h := Install.BNet.share j _ fun i => Control.threshold_one F w i.val
  apply (h.rename (.refl _) (Equiv.prodUnique _ Unit)).mono
  rw [MatrixExponent.card_slots, wd_word]
  ring_nf
  omega

theorem mask_net (hu : 3 ≤ u) : Map F u L (Lengths m V k) (Fmt.payload m V k) mask
    (8000 * (k + 2) * (Fmt.payload m V k).width) := by
  let A := fun s : Slot (2 ^ m) V k => Fmt.raw (B s.1.val)
  have h (s : Slot (2 ^ m) V k) : Map F u L (.addr (k + 1)) (A s)
      (fun x i => decide (x.val ≤ i.val)) (8000 * (k + 2) * capacity s) := by
    refine (Map.circuit hu (threshold s.1.val (k + 1))).mono ?_
    unfold capacity
    exact le_of_eq (by ring)
  have t := Map.family h
  have eq : (∑ s : Slot (2 ^ m) V k, 8000 * (k + 2) * capacity s) =
      8000 * (k + 2) * (Fmt.payload m V k).width := by
    simp only [Fmt.payload, Format.width, Fintype.card_sigma, Fintype.card_fin, Finset.mul_sum]
  rw [eq] at t
  intro a b i j
  obtain ⟨v, hv, t⟩ := t a b i j
  refine ⟨v, hv, ?_⟩
  convert t using 1
  funext x y
  dsimp only
  congr 1
  apply propext
  constructor
  · intro he
    funext s i
    exact congrFun he ⟨s, i⟩
  · intro he
    funext ⟨s, i⟩
    exact congrFun (congrFun he s) i

end OAI.LinearAlgebra.MatrixExponent.Assembly.Payload
end

section
/-! Circuit for gathering a packet from span metadata. -/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Intervals
open Coloring
noncomputable section

variable (F : Type) [Field F] {j h k t : ℕ}

private theorem span_bound (hk : 3 * k ≤ t) : (span k).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by
  simp [span]
  omega

private theorem fixed (hk : 3 * k ≤ t) (a : B k) :
    Cheap F 0 t (span k) (.addr k) (fun _ => a) 2 :=
  Cheap.const F (span_bound hk) (by simp; omega) _

private theorem cheap_key (hk : 3 * k ≤ t) : Cheap F 0 t (span k) (.addr k) key 12 := by
  have h : k ≤ t := by omega
  have x := Cheap.id F (span_bound hk)
  have lt := (x.fst.pair x.snd.fst).comp (cheap_compare F h)
  have choose := ((x.fst.pair (fixed F hk ⊤)).pair lt).comp ((cheap_select F k).widen h)
  convert choose.mono (d := 12) (by decide) using 1
  funext v
  by_cases he : v.1 < v.2.1 <;> simp [key, he]

theorem cheap_add (h : k ≤ t) : Cheap F 0 t (.pair (.addr k) (.addr k)) (.addr k) (fun x => x.1 + x.2) 4 := by
  refine ⟨_, numeric_add F k, ?_⟩
  simp only [Format.width_pair, Format.width_addr]
  ring_nf
  omega

private theorem cheap_get (q pad : B k) (hk : 3 * k ≤ t) : Cheap F 0 t (span k) (.addr k) (get q pad) 16 := by
  have h : k ≤ t := by omega
  have hadd := cheap_add F h
  have v := Cheap.id F (span_bound hk)
  have query := fixed F hk q
  have default := fixed F hk pad
  have lower := (query.pair v.fst).comp (cheap_compare F h)
  have upper := (query.pair v.snd.fst).comp (cheap_compare F h)
  have index := (query.pair v.snd.snd).comp hadd
  have sel := (cheap_select F k).widen h
  have ptr := ((index.pair default).pair upper).comp sel
  have done := ((default.pair ptr).pair lower).comp sel
  convert done.mono (d := 16) (by decide) using 1
  funext v
  by_cases h₁ : q < v.1 <;> by_cases h₂ : q < v.2.1 <;> simp [get, h₁, h₂]

private theorem cheap_packed (q : B h → B k) (pad : B k) (hk : h + 3 * k ≤ t) :
    Cheap F h t (.vec h (span k)) (Col h k) (packed q pad) 60 := by
  have hs : 3 * k ≤ t := by omega
  have hw : (span k).width ≤ t := by simp [span]; omega
  have hb := vec_bound h (show (span k).width ≤ 100 + t by omega)
  have keys := Cheap.map _ (fun _ : B h => cheap_key F hs)
  have mask := Cheap.const F hb (vec_bound (A := .bit) (t := t) h (by simp; omega)) (fun _ => true)
  have perm := (keys.pair mask).comp ((cheap_permutation F h k).widen (show h + k ≤ t by omega))
  have read := Cheap.lookup F h t (span k) (by omega) hw
  have sorted := ((Cheap.id F hb).pair perm).comp read
  have which := (sorted.comp keys).comp (cheap_seek F q (show h + k ≤ t by omega))
  have answer := ((sorted.pair which).comp read).comp (Cheap.map _ (fun b => cheap_get F (q b) pad hs))
  exact answer.mono (by decide)

/-- The two vector heights are independent of the pointer width.
Padding reads existing rows repeatedly, so it never introduces new
intervals into a query. -/
theorem cheap (query : B h → B k) (pad : B k) :
    Cheap F (max j h) (max j h + 3 * k) (.vec j (span k)) (.vec h (.addr k)) (eval query pad) 100 := by
  let n := max j h
  let t := n + 3 * k
  have width (A : Format) (ha : A.width ≤ t) (l : ℕ) (hl : l ≤ n) :
      (Format.vec l A).width ≤ 2 ^ n * (100 + t) ^ 1 :=
    (vec_bound l (ha.trans (Nat.le_add_left _ _))).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hl))
  have hs : (span k).width ≤ t := by simp [span, t]; omega
  have hk : (Format.addr k).width ≤ t := by simp [t]; omega
  have hj : j ≤ n := le_max_left _ _
  have hh : h ≤ n := le_max_right _ _
  have prep : Cheap F n t (.vec j (span k)) (.vec n (span k)) (fun x => x ∘ shrink j) 2 :=
    Cheap.project F (width _ hs _ hj) (width _ hs _ le_rfl) (fun a => (shrink j a.1, a.2))
      (fun _ _ => rfl)
  have out : Cheap F n t (Col n k) (Col h k) (fun x => x ∘ extend hh) 2 :=
    Cheap.project F (width _ hk _ le_rfl) (width _ hk _ hh) (fun a => (extend hh a.1, a.2))
      (fun _ _ => rfl)
  exact ((prep.comp (cheap_packed F (query ∘ shrink h) pad le_rfl)).comp out).mono (by decide)

end
end OAI.LinearAlgebra.MatrixExponent.Assembly.Intervals
end

section
/-! Pointers from channel starts, span lengths and local bank addresses. -/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Intervals
open Coloring
noncomputable section
variable {j h k t : ℕ}

/-- Metadata is (channel start, length, bank start). -/
def encode (r : (span k).obj) : (span k).obj := (r.1, r.1 + r.2.1, r.2.2 - r.1)

def pointers (query : B h → B k) (pad : B k) (x : B j → (span k).obj) :=
  eval query pad (encode ∘ x)

def covers (v : (span k).obj) (i : ℕ) := v.1.val ≤ i ∧ i < v.1.val + v.2.1.val

theorem contains_encode (v : (span k).obj) (b : B k) (h : v.1.val + v.2.1.val < 2 ^ k) :
    contains (encode v) b ↔ covers v b.val := by
  simp only [contains, encode, covers, Fin.le_def, Fin.lt_def, Fin.val_add, Nat.mod_eq_of_lt h]

theorem pointers_at (query : B h → B k) (pad : B k) (x : B j → (span k).obj)
    (hx : ∀ i, (x i).1.val + (x i).2.1.val < 2 ^ k) (b : B h) (i : B j)
    (hc : covers (x i) (query b).val)
    (hu : ∀ u v, covers (x i) v → covers (x u) v → u = i) :
    pointers query pad x b = (x i).2.2 + (query b - (x i).1) := by
  unfold pointers
  rw [eval_at query pad _ b i ((contains_encode _ _ (hx i)).mpr hc) (fun u v hi hj => by
    rw [hu _ _ ((contains_encode _ _ (hx i)).mp hi) ((contains_encode _ _ (hx u)).mp hj)])]
  change query b + ((x i).2.2 - (x i).1) = _
  abel

theorem pointers_pad (query : B h → B k) (pad : B k) (x : B j → (span k).obj)
    (hx : ∀ i, (x i).1.val + (x i).2.1.val < 2 ^ k) (b : B h)
    (hc : ∀ i, ¬ covers (x i) (query b).val) : pointers query pad x b = pad :=
  eval_pad query pad _ b (fun i hi => hc i ((contains_encode _ _ (hx i)).mp hi))

variable (F : Type) [Field F]

private abbrev Pair (k : ℕ) := Format.pair (.addr k) (.addr k)

/-- After k doublings the coefficient 2^k vanishes modulo 2^k. -/
theorem cheap_neg (k : ℕ) : Cheap F 0 k (.addr k) (.addr k) Neg.neg 16 := by
  let step (x : (Pair k).obj) := (x.1, x.2 + x.2 + x.1)
  have he (n : ℕ) (x : B k) : step^[n] (x, 0) = (x, (2 ^ n : ℕ) • x - x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ, mul_nsmul, two_nsmul]
      unfold step
      congr 1
      dsimp only
      abel
  have hp : (Pair k).width ≤ 2 ^ 0 * (100 + k) ^ 2 := by simp [Pair]; ring_nf; omega
  have ha : (Format.addr k).width ≤ 2 ^ 0 * (100 + k) ^ 1 := by simp
  have x := Cheap.id F hp
  have sum := cheap_add F (k := k) le_rfl
  have db := (x.snd.pair x.snd).comp sum
  have it : Cheap F 0 k (Pair k) (Pair k) step 10 :=
    (x.fst.pair ((db.pair x.fst).comp sum)).mono (by decide)
  have init := (Cheap.id F ha).pair (Cheap.const F ha ha 0)
  have run := (init.comp (it.iterate le_rfl)).snd
  convert run.mono (d := 16) (by decide) using 1
  funext x
  have hz : (2 ^ k : ℕ) • x = 0 := by simpa using (card_nsmul_eq_zero (x := x))
  change -x = (step^[k] (x, 0)).2
  rw [he, hz, zero_sub]

theorem cheap_encode (hk : 3 * k ≤ t) : Cheap F 0 t (span k) (span k) encode 24 := by
  have hv : (span k).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by simp [span]; omega
  have x := Cheap.id F hv
  have h : k ≤ t := by omega
  have dest := (x.fst.pair x.snd.fst).comp (cheap_add F h)
  have neg := x.fst.comp ((cheap_neg F k).widen h)
  have bias := (x.snd.snd.pair neg).comp (cheap_add F h)
  convert (x.fst.pair (dest.pair bias)).mono (d := 24) (by decide) using 1
  funext v
  simp [encode, sub_eq_add_neg]

theorem cheap_pointers (query : B h → B k) (pad : B k) :
    Cheap F (max j h) (max j h + 3 * k) (.vec j (span k)) (.vec h (.addr k)) (pointers query pad) 101 := by
  let t := max j h + 3 * k
  have he : Cheap F (max j h) t (.vec j (span k)) (.vec j (span k)) (fun x => encode ∘ x) 24 := by
    obtain ⟨m, hm, hb⟩ := Cheap.map _ fun _ : B j => cheap_encode F (show 3 * k ≤ t by omega)
    exact ⟨m, hm, hb.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))⟩
  exact he.comp (cheap F query pad)

end
end OAI.LinearAlgebra.MatrixExponent.Assembly.Intervals
end

/-! A sparse edge list determines the global peer permutation. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring

namespace Peers

variable {p q : ℕ}

abbrev row (q : ℕ) := Format.pair .bit (.pair (.addr q) (.addr q))

def interval (v : (row q).obj) : (Intervals.span q).obj :=
  (v.2.1, if v.1 then 1 else 0, v.2.2)

def eval (x : B p → (row q).obj) (i : B q) : B q :=
  let j := Intervals.pointers id ⊤ (interval ∘ x) i
  if j < ⊤ then j else i

private theorem one_val {v : B q} (h : v < ⊤) : (1 : B q).val = 1 := by
  change (1 : ℕ) % 2 ^ q = 1
  apply Nat.mod_eq_of_lt
  have h₁ := (⊤ : B q).isLt
  change v.val < (⊤ : B q).val at h
  omega

theorem eval_eq (x : B p → (row q).obj) (f : B q → B q)
    (h : ∀ j, (x j).1 = true → (x j).2.1 < ⊤ ∧ (x j).2.2 < ⊤ ∧ f (x j).2.1 = (x j).2.2)
    (ha : ∀ i, f i ≠ i → ∃ j, (x j).1 = true ∧ (x j).2.1 = i) : eval x = f := by
  let y := interval ∘ x
  have fits (j : B p) : (y j).1.val + (y j).2.1.val < 2 ^ q := by
    by_cases hj : (x j).1 = true
    · have hlt := (h j hj).1
      simp only [y, Function.comp_apply, interval, if_pos hj, one_val hlt]
      exact (Nat.succ_le_of_lt hlt).trans_lt (⊤ : B q).isLt
    · simp [y, interval, hj]
  have hit (j : B p) (i : B q) :
      Intervals.contains (Intervals.encode (y j)) i ↔ (x j).1 = true ∧ (x j).2.1 = i := by
    rw [Intervals.contains_encode _ _ (fits j)]
    by_cases hj : (x j).1 = true
    · simp only [Intervals.covers, y, Function.comp_apply, interval, hj, ↓reduceIte, one_val (h j hj).1,
        true_and, Fin.ext_iff]
      omega
    · simp [Intervals.covers, y, interval, hj]
  funext i
  change (if Intervals.pointers id ⊤ y i < ⊤ then Intervals.pointers id ⊤ y i else i) = f i
  by_cases hh : ∃ j, (x j).1 = true ∧ (x j).2.1 = i
  · obtain ⟨j, hj, rfl⟩ := hh
    have hv := h j hj
    have he : Intervals.pointers id ⊤ y (x j).2.1 = (x j).2.2 := by
      unfold Intervals.pointers
      rw [Intervals.eval_at _ _ _ _ j ((hit _ _).mpr ⟨hj, rfl⟩) (fun a b h₁ h₂ => by
        obtain ⟨_, he⟩ := (hit j b).mp h₁
        obtain ⟨h', he'⟩ := (hit a b).mp h₂
        have heq := he'.trans he.symm
        have ho := (h a h').2.2.symm.trans ((congrArg f heq).trans hv.2.2)
        have e : x a = x j := Prod.ext (h'.trans hj.symm) (Prod.ext heq ho)
        simp [y, e])]
      change _ + ((x j).2.2 - (x j).2.1) = _
      simp
    rw [he, if_pos hv.2.1, hv.2.2]
  · have he : Intervals.pointers id ⊤ y i = ⊤ :=
      Intervals.eval_pad _ _ _ _ (fun j hj => hh ⟨j, (hit _ _).mp hj⟩)
    rw [he, if_neg (lt_irrefl _)]
    exact (not_not.mp (mt (ha i) hh)).symm

end Peers

namespace Bank
variable {A D : Format} {P : Bank A D} {k d : ℕ} (i : P.Level k d)

theorem index_lt_top (v : P.Port d i.1.val) : P.index k d i v < ⊤ := by
  change (Fintype.equivFin _ v).val < 2 ^ (P.count k d i) - 1
  have h := Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card (P.Port d i.1.val) + 1)
  exact (Fintype.equivFin _ v).isLt.trans_le (by unfold count; omega)

namespace Links
variable (L : P.Links k d) (i : P.Level k d)

def peerRow (a : L.At i × Bool) : (Peers.row (P.count k d i)).obj :=
  (true, P.index k d i (L.location i a), P.index k d i (L.location i (L.opposite i a)))

theorem peers_correct {p : ℕ} (x : B p → (Peers.row (P.count k d i)).obj)
    (ok : ∀ j, (x j).1 = true → ∃ a, x j = L.peerRow i a)
    (cover : ∀ a, ∃ j, x j = L.peerRow i a) : Peers.eval x = L.plan.control.2.1 i := by
  classical
  let f := P.index k d i
  let g := L.location i
  let t := L.opposite i
  change Peers.eval x = ⇑((t.viaEmbedding g).viaEmbedding f)
  apply Peers.eval_eq
  · intro j hj
    obtain ⟨a, he⟩ := ok j hj
    rw [he]
    refine ⟨index_lt_top _ _, index_lt_top _ _, ?_⟩
    change (t.viaEmbedding g).viaEmbedding f (f (g a)) = f (g (t a))
    rw [Equiv.Perm.viaEmbedding_apply, Equiv.Perm.viaEmbedding_apply]
  · intro b hb
    by_cases hf : b ∈ Set.range f
    · obtain ⟨a, rfl⟩ := hf
      by_cases hg : a ∈ Set.range g
      · obtain ⟨e, rfl⟩ := hg
        obtain ⟨j, hj⟩ := cover e
        exact ⟨j, by rw [hj]; rfl, by rw [hj]; rfl⟩
      · exact (hb (by rw [Equiv.Perm.viaEmbedding_apply,
          Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hg])).elim
    · exact (hb (Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hf)).elim

end Links
end Bank
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! Expand compact interval metadata only at the local channel endpoints. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Channels
open Coloring
open scoped Classical

variable {A D : Format} (S : Channels A D) (n : S.I → ℕ)

private abbrev Global := Format.pair (Fmt.pi (fun k => Perm (S.count k))) (Fmt.raw D.pins)

abbrev shortControl : Format :=
  .pair (Fmt.pi (fun i => .vec (n i) (Intervals.span (S.localWidth i)))) S.Global

def expandControl (query : ∀ i, B (S.localWidth i) → B (S.localWidth i))
    (pad : ∀ i, B (S.localWidth i)) (x : (S.shortControl n).obj) : S.control.obj :=
  (fun i => Intervals.pointers (query i) (pad i) (x.1 i), x.2)

def pointerCost (j k : ℕ) := 4 * (2 ^ max j k * (100 + (max j k + 3 * k)) ^ 101)

def expandCost := (∑ i, pointerCost (n i) (S.localWidth i)) + 4 * S.Global.width

theorem expand_control {F : Type} [Field F] {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (query : ∀ i, B (S.localWidth i) → B (S.localWidth i)) (pad : ∀ i, B (S.localWidth i)) :
    Map F u L (S.shortControl n) S.control (S.expandControl n query pad) (S.expandCost n) := by
  have h (i : S.I) : Map F u L (.vec (n i) (Intervals.span (S.localWidth i))) (Perm (S.localWidth i))
      (Intervals.pointers (query i) (pad i)) (pointerCost (n i) (S.localWidth i)) := by
    obtain ⟨m, hm, hb⟩ := Intervals.cheap_pointers F (j := n i) (query i) (pad i)
    exact (Map.circuit hu hm).mono (Nat.mul_le_mul_left _ (by omega))
  exact (Map.family h).par (Map.circuit hu (Circuit.id F S.Global))

theorem expand_bound {j k : ℕ} (hj : ∀ i, n i ≤ j) (hk : ∀ i, S.localWidth i ≤ k) :
    S.expandCost n ≤ 4 * ((Fintype.card S.I * 2 ^ j + ∑ i, 2 ^ S.localWidth i) *
      (100 + j + 4 * k) ^ 101 + (∑ i, 2 ^ S.count i * S.count i) + D.width) := by
  have hh (i : S.I) : pointerCost (n i) (S.localWidth i) ≤
      4 * ((2 ^ j + 2 ^ S.localWidth i) * (100 + j + 4 * k) ^ 101) := by
    have hu : 2 ^ max (n i) (S.localWidth i) ≤ 2 ^ j + 2 ^ S.localWidth i := by
      rw [max_def]
      split
      · exact Nat.le_add_left _ _
      · exact (Nat.pow_le_pow_right (by decide) (hj i)).trans (Nat.le_add_right _ _)
    have hx : 100 + (max (n i) (S.localWidth i) + 3 * S.localWidth i) ≤ 100 + j + 4 * k := by
      have := hj i
      have := hk i
      omega
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hu (Nat.pow_le_pow_left hx _))
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at ht
  unfold expandCost
  rw [show S.Global.width = (∑ i, 2 ^ S.count i * S.count i) + D.width by simp [Global]]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Channels
end

/-!
# Encoding active gathers by disjoint runs

A run specifies its first position in the packed lane, length and
first bank address. No condition is needed on unused ports, whose
permutation is the identity.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Bank

open Coloring
open scoped Classical

variable {A D : Format} {P : Bank A D} {k d : ℕ}

private theorem Plan.pointer_eq (p : P.Plan k d) (i : P.Level k d) (e : P.Port d i.1.val)
    (b : B i.1.val) :
    p.control.1 ⟨i, e.1⟩ (P.bitIndex k d ⟨i, e.1⟩ (e.2, b)) = encode (p.pointer i e b) := by
  unfold Plan.control
  dsimp only
  rw [(P.bitIndex k d ⟨i, e.1⟩).injective.extend_apply]

namespace Links
variable (M : P.Links k d)


def vector (i : P.Level k d) (e : M.At i × Bool) : P.Endpoint k d := ⟨i, (M.location i e).1⟩

def offset (i : P.Level k d) (e : M.At i × Bool) (b : B i.1.val) :=
  P.bitIndex k d (M.vector i e) ((M.location i e).2, b)

theorem offset_val (i : P.Level k d) (e : M.At i × Bool) (b : B i.1.val) :
    (M.offset i e b).val = b.val + 2 ^ i.1.val * (M.location i e).2.val := rfl

/-- Equality of commands where they are actually read. -/
structure Represents (q : (P.channels k d).control.obj) : Prop where
  peer : q.2.1 = M.plan.control.2.1
  mask : q.2.2 = M.pad
  reads : ∀ i e b, q.1 (M.vector i e) (M.offset i e b) =
    encode (M.plan.pointer i (M.location i e) b)

private theorem Represents.atPort {q : (P.channels k d).control.obj} (hq : M.Represents q)
    (i : P.Level k d) (e : M.At i × Bool) (b : B i.1.val) :
    (P.channels k d).atPort q i (P.index k d i (M.location i e)) b =
      (P.channels k d).atPort M.plan.control i (P.index k d i (M.location i e)) b := by
  have ht : (P.channels k d).tap i (P.index k d i (M.location i e)) b =
      some ⟨M.vector i e, M.offset i e b⟩ := by
    unfold channels
    dsimp only
    exact (P.index k d i).injective.extend_apply _ _ _
  have hr : q.1 (M.vector i e) (M.offset i e b) =
      M.plan.control.1 (M.vector i e) (M.offset i e b) :=
    (hq.reads i e b).trans (M.plan.pointer_eq i (M.location i e) b).symm
  unfold Channels.atPort
  rw [ht, Option.bind_some, Option.bind_some]
  exact congrArg ((P.channels k d).bank (M.vector i e)) hr

theorem Represents.carries {q : (P.channels k d).control.obj} (hq : M.Represents q)
    (x : A.obj) (y : D.obj) : (P.channels k d).Carries q x y ↔ M.Matches x y := by
  let S := P.channels k d
  let a := M.plan.control
  have he (i : P.Level k d) (j : B (P.count k d i)) (b : B i.1.val) :
      Channels.value x y (S.atPort q i j b) = Channels.value x y (S.atPort q i (a.2.1 i j) b) ↔
      Channels.value x y (S.atPort a i j b) = Channels.value x y (S.atPort a i (a.2.1 i j) b) := by
    by_cases h₁ : j ∈ Set.range (P.index k d i)
    swap
    · rw [show a.2.1 i j = j from Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h₁]
      simp
    obtain ⟨t, rfl⟩ := h₁
    rw [show a.2.1 i (P.index k d i t) = P.index k d i (M.plan.peer i t) from
      Equiv.Perm.viaEmbedding_apply _ _ _]
    by_cases h₂ : t ∈ Set.range (M.location i)
    swap
    · rw [show M.plan.peer i t = t from Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h₂]
      simp
    obtain ⟨⟨e, c⟩, rfl⟩ := h₂
    rw [M.peer_at, Represents.atPort M hq i (e, c) b, Represents.atPort M hq i (e, !c) b]
  rw [← M.carries]
  unfold Channels.Carries
  rw [hq.peer, hq.mask]
  exact and_congr Iff.rfl (forall_congr' fun i =>
    and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun b => he i j b))

end Links
end OAI.LinearAlgebra.MatrixExponent.Assembly.Bank
end

/-! # Expanding a description by contiguous intervals -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Bank
open Coloring
open scoped Classical

variable {A D : Format} (P : Bank A D) (k d : ℕ) (n : P.Endpoint k d → ℕ)

abbrev intervals := Fmt.pi (fun i => .vec (n i) (Intervals.span (P.localWidth k d i)))

def sentinel (i : P.Endpoint k d) : B (P.localWidth k d i) := encode none

variable {P k d} (M : P.Links k d) (x : (P.intervals k d n).obj)

namespace Links

/-- Span starts are measured from the start of the whole packed
buffer. The first bit of lane `i` in a level-`j` buffer is at
`i*2^j`. -/
structure Runs : Prop where
  fits : ∀ i u, (x i u).1.val + (x i u).2.1.val < 2 ^ (P.localWidth k d i)
  disjoint : ∀ i a b t, Intervals.covers (x i a) t → Intervals.covers (x i b) t → b = a
  live : ∀ i (e : M.At i × Bool) (b : B i.1.val) (h : b.val < M.length e.1.val),
    let r := M.vector i e
    let t := (M.offset i e b).val
    ∃ v, Intervals.covers (x r v) t ∧
      (x r v).2.2.val + (t - (x r v).1.val) = (M.pointer e.1.val e.2 ⟨b.val, h⟩).val
  gap : ∀ i (e : M.At i × Bool) (b : B i.1.val), M.length e.1.val ≤ b.val →
    ∀ v, ¬Intervals.covers (x (M.vector i e) v) (M.offset i e b).val

theorem Runs.read (h : M.Runs n x) (i : P.Level k d) (e : M.At i × Bool) (b : B i.1.val) :
    Intervals.pointers id (P.sentinel k d (M.vector i e)) (x (M.vector i e)) (M.offset i e b)
      = encode (M.plan.pointer i (M.location i e) b) := by
  apply Fin.ext
  rw [M.pointer_at]
  let r := M.vector i e
  let t := M.offset i e b
  split
  · rename_i hb
    obtain ⟨v, hv, he⟩ := h.live i e b hb
    have ht := Intervals.pointers_at id (P.sentinel k d r) (x r) (h.fits r) t v hv (h.disjoint r v)
    change (Intervals.pointers id (P.sentinel k d r) (x r) t).val = _
    rw [ht, id_eq, Fin.val_add, Fin.sub_val_of_le (show (x r v).1 ≤ t from hv.1)]
    change (x r v).2.2.val + (t.val - (x r v).1.val) = _ at he
    rw [he]
    exact Nat.mod_eq_of_lt ((M.pointer _ _ _).isLt.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
  · rename_i hb
    have ht := Intervals.pointers_pad id (P.sentinel k d r) (x r) (h.fits r) t
      (h.gap i e b (Nat.le_of_not_gt hb))
    exact congrArg Fin.val ht

theorem Runs.represents (h : M.Runs n x) :
    M.Represents ((P.channels k d).expandControl n (fun _ => id) (P.sentinel k d)
      (x, M.plan.control.2)) := by
  refine ⟨rfl, rfl, fun i e b => ?_⟩
  exact Runs.read n M x h i e b

end Links
end OAI.LinearAlgebra.MatrixExponent.Assembly.Bank
end

/-!
# Changing the station number of the exterior

At a host, all exterior bits use a common station number. Changing
this number preserves their order by block, span and bit offset.
Thus the same physical payload can be used before and after the cut.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} (p : S.Presentation x G) (q : U.Presentation y H)
  {V k : ℕ}

structure Retag : Prop where
  m : U.m = S.m
  owner : ∀ i, (U.owner y (q.boundary i)).val = (S.owner x (p.boundary i)).val
  block : ∀ i, (q.boundary i).val.1.1.2.1.val = (p.boundary i).val.1.1.2.1.val
  span : ∀ i, (q.boundary i).val.1.2.val = (p.boundary i).val.1.2.val
  offset : ∀ i, (q.boundary i).val.2.val = (p.boundary i).val.2.val
  left : ∀ i j, (p.boundary i).val.1.1.2.2 = (p.boundary j).val.1.1.2.2
  right : ∀ i j, (q.boundary i).val.1.1.2.2 = (q.boundary j).val.1.1.2.2

namespace Retag
variable {p q} (t : Retag p q)

private abbrev names := finCongr (congrArg (fun v => 2 ^ v) t.m)

theorem load (v : B U.m) : U.load y v = S.load x (names t v) := by
  let e := q.boundary.symm.trans p.boundary
  have same (j : U.exposed y) : U.owner y j = v ↔ S.owner x (e j) = t.names v := by
    have eq := t.owner (q.boundary.symm j)
    simp only [Equiv.apply_symm_apply] at eq
    simp only [Fin.ext_iff]
    exact iff_of_eq (congrArg (· = v.val) eq)
  exact Fintype.card_congr (e.subtypeEquiv same)

include t in
theorem fits (h : S.Fits x V k) : U.Fits y V k := by
  refine ⟨?_, fun v => (t.load v).le.trans (h.2 _)⟩
  simpa only [t.load, (t.names).sum_comp (fun v => max 1 (S.load x v))] using h.1

omit [Field F] in
private theorem precedes (f : S.Fits x V k) (i j : S.exposed x) (hs : S.owner x i = S.owner x j)
    (h : S.spanIndex i.val.1 < S.spanIndex j.val.1) :
    (S.index x f i).2.val < (S.index x f j).2.val := by
  have small (u : S.exposed x) : u.val.2.val < S.extent x (S.owner x u) (S.spanIndex u.val.1) := by
    simp [Scheme.extent, Scheme.owner, u.property]
  have hi := small i
  rw [hs] at hi
  rw [S.index_val, S.index_val, hs]
  exact Routing.offset_lt (S.extent x (S.owner x j)) Fin.val
    (u := ⟨_, ⟨_, hi⟩⟩) (z := ⟨_, ⟨_, small j⟩⟩) h

omit [Field F] in
private theorem index_order (f : S.Fits x V k) (i j : S.exposed x) (hs : S.owner x i = S.owner x j) :
    (S.index x f i).2.val < (S.index x f j).2.val ↔
      S.spanIndex i.val.1 < S.spanIndex j.val.1 ∨
        S.spanIndex i.val.1 = S.spanIndex j.val.1 ∧ i.val.2.val < j.val.2.val := by
  rcases lt_trichotomy (S.spanIndex i.val.1) (S.spanIndex j.val.1) with h | h | h
  · exact iff_of_true (precedes f i j hs h) (.inl h)
  · simp [S.index_val, hs, h]
  · exact iff_of_false (precedes f j i hs.symm h).not_gt
      (fun hh => hh.elim h.not_gt (fun h' => h.ne' h'.1))

omit [Field F] in
private theorem span_order (i j : S.Span) (he : i.1.2.2 = j.1.2.2) :
    S.spanIndex i < S.spanIndex j ↔ i.1.2.1.val < j.1.2.1.val ∨
      (i.1.2.1.val = j.1.2.1.val ∧ i.2.val < j.2.val) := by
  change (Match.rowIndex _ _).symm ((Match.rowIndex S.h S.k).symm i.1.2, i.2) <
    (Match.rowIndex _ _).symm ((Match.rowIndex S.h S.k).symm j.1.2, j.2) ↔ _
  rw [rowIndex_lt, rowIndex_lt, (Match.rowIndex S.h S.k).symm.injective.eq_iff, Prod.ext_iff, he]
  simp only [lt_self_iff_false, and_false, or_false, and_true, Fin.lt_def, Fin.ext_iff]

include t in
theorem order (f : S.Fits x V k) (g : U.Fits y V k) (i j : slots a ⊕ slots b)
    (hh : S.owner x (p.boundary i) = S.owner x (p.boundary j)) :
    (U.index y g (q.boundary i)).2.val < (U.index y g (q.boundary j)).2.val ↔
      (S.index x f (p.boundary i)).2.val < (S.index x f (p.boundary j)).2.val := by
  have hv : U.owner y (q.boundary i) = U.owner y (q.boundary j) :=
    Fin.ext (by rw [t.owner, t.owner, hh])
  have hf (u v) : U.spanIndex (q.boundary u).val.1 < U.spanIndex (q.boundary v).val.1 ↔
      S.spanIndex (p.boundary u).val.1 < S.spanIndex (p.boundary v).val.1 := by
    rw [span_order _ _ (t.right ..), span_order _ _ (t.left ..), t.block, t.block, t.span, t.span]
  have he : U.spanIndex (q.boundary i).val.1 = U.spanIndex (q.boundary j).val.1 ↔
      S.spanIndex (p.boundary i).val.1 = S.spanIndex (p.boundary j).val.1 := by
    simp only [le_antisymm_iff, ← not_lt, hf]
  rw [index_order g _ _ hv, index_order f _ _ hh, hf, he, t.offset, t.offset]

end Retag
end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

/-! # Uniqueness of the order-preserving enumeration in a payload bank -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring

variable {m n V k : ℕ} {I : Type}

private theorem same_order (P : Payload m V k) (f g : I ≃ P.Bit)
    (host : ∀ i, (g i).1.val = (f i).1.val)
    (order : ∀ i j, (f i).1 = (f j).1 → (f i).2.val < (f j).2.val → (g i).2.val < (g j).2.val) :
    g = f := by
  have first (i) := Fin.ext (host i)
  have eq (v : B m) (i : Fin (P.length v)) :
      g (f.symm ⟨v, i⟩) = ⟨v, i⟩ := by
    have hv (j : Fin (P.length v)) : (g (f.symm ⟨v, j⟩)).1 = v :=
      (first _).trans (congrArg Sigma.fst (f.apply_symm_apply _))
    let perm (j : Fin (P.length v)) : Fin (P.length v) :=
      (g (f.symm ⟨v, j⟩)).2.cast (congrArg _ (hv j))
    have mono : StrictMono perm := by
      intro i j hij
      exact order _ _ (by rw [f.apply_symm_apply, f.apply_symm_apply])
        (by rw [f.apply_symm_apply, f.apply_symm_apply]; exact hij)
    exact Sigma.ext (hv i) ((Fin.heq_ext_iff (congrArg P.length (hv i))).mpr
      (congrArg Fin.val (congrFun mono.eq_id i)))
  exact Equiv.ext fun i => by simpa using eq (f i).1 (f i).2

private theorem same_bank (P : Payload m V k) (Q : Payload n V k) (hm : n = m)
    (length : ∀ v, Q.length v = P.length (finCongr (congrArg (fun t => 2 ^ t) hm) v))
    (f : I ≃ P.Bit) (g : I ≃ Q.Bit)
    (host : ∀ i, (g i).1.val = (f i).1.val)
    (order : ∀ i j, (f i).1 = (f j).1 → (f i).2.val < (f j).2.val → (g i).2.val < (g j).2.val)
    (s : P.Bit → Bool) (t : Q.Bit → Bool) (read : ∀ i, t (g i) = s (f i)) :
    HEq (Q.store t) (P.store s) := by
  subst n
  have he : Q.length = P.length := funext length
  have h : Q = P := by cases Q; cases P; cases he; rfl
  subst Q
  have hf := same_order P f g host order
  subst g
  have ht : t = s := by
    funext j
    obtain ⟨i, rfl⟩ := f.surjective j
    exact read i
  rw [ht]

namespace Scheme.Presentation.Retag
variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} {p : S.Presentation x G} {q : U.Presentation y H}
  (t : Retag p q)

theorem store (h : S.Fits x V k) (i : Val a) (j : Val b) :
    HEq (U.store y (t.fits h) (q.exterior i j)) (S.store x h (p.exterior i j)) := by
  refine same_bank (S.payload x h) (U.payload y (t.fits h)) t.m t.load
    (p.boundary.trans (S.index x h)) (q.boundary.trans (U.index y (t.fits h))) t.owner
    (fun i j he => (t.order h (t.fits h) i j he).mpr) _ _ ?_
  intro u
  simp only [Equiv.trans_apply, Function.comp_apply, Equiv.symm_apply_apply, exterior_boundary]

end Scheme.Presentation.Retag
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! Expand sparse peers as singleton intervals. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Peers

open Coloring
variable (F : Type) [Field F] {q t : ℕ}

private theorem prepare (hq : q ≤ t) :
    Cheap F 0 t (row q) (Intervals.span q) interval 12 := by
  have hi : (row q).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp [row]; ring_nf; omega
  have hw : (Format.addr q).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp; ring_nf; omega
  have x := Cheap.id F hi
  have u := ((Cheap.const F hi hw 1).pair (Cheap.const F hi hw 0)).pair x.fst
  have len := u.comp ((cheap_select F q).widen hq)
  exact (x.snd.fst.pair (len.pair x.snd.snd)).mono (by decide)

private theorem restore (hq : q ≤ t) (i : B q) :
    Cheap F 0 t (.addr q) (.addr q) (fun x => if x < ⊤ then x else i) 12 := by
  have hw : (Format.addr q).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by simp; omega
  have x := Cheap.id F hw
  have lt := (x.pair (Cheap.const F hw hw ⊤)).comp (Intervals.cheap_compare F hq)
  have y := ((x.pair (Cheap.const F hw hw i)).pair lt).comp ((cheap_select F q).widen hq)
  convert y.mono (d := 12) (by decide) using 1
  funext x
  by_cases h : x < ⊤ <;> simp [h]

theorem lift {A D : Format} {f : A.obj → D.obj} {h k c : ℕ}
    (v : Cheap F h t A D f c) (hk : h ≤ k) : Cheap F k t A D f c := by
  obtain ⟨m, hm, h⟩ := v
  exact ⟨m, hm, h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk))⟩

theorem cheap (p q : ℕ) :
    Cheap F (max p q) (max p q + 3 * q) (.vec p (row q)) (Perm q) eval 110 := by
  have hq : q ≤ max p q + 3 * q := by omega
  have a := lift F (Cheap.map _ (fun _ : B p => prepare F hq)) (le_max_left p q)
  have b := Intervals.cheap_pointers F (j := p) (h := q) id ⊤
  have c := lift F (Cheap.map _ (restore F hq)) (le_max_right p q)
  exact ((a.comp b).comp c).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Peers
end

/-! Reading physical port addresses from fixed slot-and-lane lookup tables. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring

namespace Peers
variable (F : Type) [Field F]

private theorem full_table (R : Format) {p q t : ℕ} (hr : R.width = p) (hp : p ≤ t) (hq : q ≤ t)
    (v : R.obj → B q) :
    Cheap F p t (.vec p R) (.vec p (.addr q)) (fun x => v ∘ x) 10 := by
  subst p
  have hi := Intervals.vec_bound R.width (show R.width ≤ 100 + t by omega)
  have ht := Cheap.const F hi (column_width R.width hq) (v ∘ R.serial.symm)
  have read := (ht.pair (cheap_keys R F R.width hp)).comp (Cheap.lookup F R.width t (.addr q) hp
    (by simpa using hq))
  convert read.mono (d := 10) (by decide) using 1
  funext x j
  simp [Format.keys]

theorem cheap_table (p : ℕ) (R : Format) {q : ℕ} (v : R.obj → B q) :
    Cheap F (max p R.width) (max p R.width + q + 1) (.vec p R) (.vec p (.addr q)) (fun x => v ∘ x) 20 := by
  let n := max p R.width
  let t := n + q + 1
  let K := Format.pair R (.addr (n - R.width))
  have hk : K.width = n := by simp [K, n]
  have hp : p ≤ n := le_max_left _ _
  have width (A : Format) (ha : A.width ≤ t) (l : ℕ) (hl : l ≤ n) :
      (Format.vec l A).width ≤ 2 ^ n * (100 + t) ^ 1 :=
    (Intervals.vec_bound l (ha.trans (Nat.le_add_left _ _))).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hl))
  have hr : R.width ≤ t := by omega
  have hq : (Format.addr q).width ≤ t := by simp [t]; omega
  have pad : Cheap F n t (.vec p R) (.vec n R) (fun x => x ∘ Intervals.shrink p) 2 :=
    Cheap.project F (width _ hr p hp) (width _ hr n le_rfl) (fun i => (Intervals.shrink p i.1, i.2))
      (fun _ _ => rfl)
  have zeros := Cheap.const F (width _ hr p hp)
    (column_width n (show n - R.width ≤ t by omega)) (fun _ => 0)
  have read := full_table F K hk (show n ≤ t by omega) (show q ≤ t by omega) (fun z => v z.1)
  have out : Cheap F n t (.vec n (.addr q)) (.vec p (.addr q))
      (fun x => x ∘ Intervals.extend hp) 2 :=
    Cheap.project F (width _ hq n le_rfl) (width _ hq p hp) (fun i => (Intervals.extend hp i.1, i.2))
      (fun _ _ => rfl)
  convert (((pad.pair zeros).zip.comp read).comp out).mono (d := 20) (by decide) using 1
  funext x i
  simp only [Function.comp_apply, Intervals.shrink_extend]

end Peers

namespace Bank
variable {A D : Format} (P : Bank A D) {k d h q : ℕ} (i : P.Level k d)
  (host : P.Slot ↪ B h) (hd : d ≤ 2 ^ q)

abbrev pairCode (h q : ℕ) := Format.pair (.addr h) (.addr q)

def codePort : P.Port d i.1.val ↪ (pairCode h q).obj where
  toFun e := (host e.1.val, e.2.castLE ((min_le_left _ _).trans hd))
  inj' := by
    rintro ⟨s, v⟩ ⟨t, w⟩ he
    have h : s = t := Subtype.ext (host.injective (congrArg Prod.fst he))
    subst t
    have h : v = w := Fin.ext (congrArg (fun x => x.2.val) he)
    rw [h]

def portTable : (pairCode h q).obj → B (P.count k d i) :=
  Function.extend (P.codePort i host hd) (P.index k d i) (fun _ => ⊤)

theorem portTable_at (e : P.Port d i.1.val) :
    P.portTable i host hd (P.codePort i host hd e) = P.index k d i e :=
  (P.codePort i host hd).injective.extend_apply _ _ _

end Bank
end OAI.LinearAlgebra.MatrixExponent.Assembly
end


