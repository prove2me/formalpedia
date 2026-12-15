-- Prove2me | Definitions.hex_fe.hex_b4.Def_NCSharing02
-- name    : NCSharing02
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:13:45.003468+00:00
-- url     : https://prove2.me/theorems/feb434db-e36c-5456-a9fe-baae64e3e1ba
-- title:
--   Effective selection of flag distributions
-- statement:
--   Finite tables encode rational probabilities and signed permutations of Pauli labels. The tests on these tables and the realization by orthogonal unitaries permit a search for a suitable distribution. The search produces the flag data used to encode the input register.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.GramSearch, Noncomputability.FlagTables, Noncomputability.FlagIndex, Noncomputability.LabelRec.

import Definitions.hex_28.hex_57.Def_NCChannels
import Definitions.hex_a2.hex_80.Def_NCSharing01
import Definitions.hex_9f.hex_2f.Def_NCAnalytic

/- Noncomputability.GramSearch -/
section
/-! # Searching for rational Kraus tables

The check compares exact rational numbers at all matrix units. Neither the
Gram factors nor a bound on their denominators are given to the program.
-/
namespace Noncomputability
open Encodable

theorem comp_pred {α β : Type} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a => p (f a) := by
  obtain ⟨d, h⟩ := hp
  exact ⟨fun a => d (f a), h.comp hf⟩

/-- An exhaustive search through codes, total when the relation has a
witness on every input. The selected witness need not be unique. -/
theorem computable_witness {α β : Type} [Primcodable α] [Primcodable β] [Inhabited β]
    (R : α → β → Prop) (hr : ComputablePred (fun x : α × β => R x.1 x.2))
    (exists_witness : ∀ a, ∃ b, R a b) :
    ∃ f : α → β, Computable f ∧ ∀ a, R a (f a) := by
  let d := fun i : ℕ => (decode (α := β) i).getD default
  have hd : Computable d := Primrec.option_getD_default.to_comp.comp Computable.decode
  let p := fun t : α × ℕ => R t.1 (d t.2)
  have hp : ComputablePred p := comp_pred hr (Computable.fst.pair (hd.comp Computable.snd))
  obtain ⟨dec, h⟩ := hp
  let search := fun a => Nat.rfind fun j => Part.some (decide (p (a,j)))
  have hs : Partrec search := Partrec.rfind h.partrec
  have hh (a) : (search a).Dom := by
    obtain ⟨b,hb⟩ := exists_witness a
    refine (Nat.rfind_dom (p := fun j => Part.some (decide (p (a,j))))).mpr ?_
    exact ⟨encode b, by simp [p,d,hb], fun {_} _ => trivial⟩
  let g := fun a => (search a).get (hh a)
  have hg (a) : g a ∈ search a := Part.get_mem _
  refine ⟨fun a => d (g a), hd.comp (hs.of_eq_tot hg), fun a => ?_⟩
  have he := Nat.rfind_spec (hg a)
  simpa [p] using he

/-- A three-dimensional rational array preceded by the number of rows. -/
abbrev GramCode := ℕ × List (List (List Fraction))

namespace GramCode

def value (w : GramCode) (k i x : ℕ) : Fraction :=
  (((w.2.getD k []).getD i []).getD x (0,0,0))

def dot (w : GramCode) (i x j y n : ℕ) : Fraction :=
  Nat.rec (motive := fun _ => Fraction) (0,0,0)
    (fun k acc => acc.plus ((value w k i x).times (value w k j y))) n

def Fits (z : MatrixCode) (w : GramCode) : Prop :=
  ∀ i < z.1, ∀ x < z.2.1, ∀ j < z.1, ∀ y < z.2.1,
    (z.entry i x j y).rat = (dot w i x j y w.1).rat

theorem dot_rat (w : GramCode) (i x j y n : ℕ) :
    (dot w i x j y n).rat =
      ∑ k : Fin n, (value w k i x).rat * (value w k j y).rat := by
  induction n with
  | zero => simp [dot, Fraction.rat]
  | succ n ih =>
    have add (u v : Fraction) : (u.plus v).rat = u.rat + v.rat := by
      exact_mod_cast (show ((u.plus v).rat : ℝ) = (u.rat : ℝ) + v.rat from u.val_plus v)
    rw [Fin.sum_univ_castSucc, show dot w i x j y (n+1) =
      (dot w i x j y n).plus ((value w n i x).times (value w n j y)) from rfl, add,
      Fraction.rat_times, ih]
    rfl

section
open Primrec
variable {α : Type} [Primcodable α]

theorem bounded {f : α → ℕ} {p : α → ℕ → Prop} (hf : Primrec f)
    (hp : PrimrecPred (fun z : α × ℕ => p z.1 z.2)) :
    PrimrecPred fun a => ∀ i < f a, p a i := by
  have h : PrimrecRel (fun i a => p a i) := hp.comp (snd.pair fst)
  exact (h.forall_mem_list.comp (list_range.comp hf) .id).of_eq fun a => by simp

theorem value_rec {w : α → GramCode} {k i x : α → ℕ} (hw : Primrec w)
    (hk : Primrec k) (hi : Primrec i) (hx : Primrec x) :
    Primrec fun a => value (w a) (k a) (i a) (x a) :=
  (list_getD (0,0,0)).comp ((list_getD []).comp
    ((list_getD []).comp (snd.comp hw) hk) hi) hx

theorem dot_rec {w : α → GramCode} {i x j y : α → ℕ} (hw : Primrec w)
    (hi : Primrec i) (hx : Primrec x) (hj : Primrec j) (hy : Primrec y) :
    Primrec fun a => dot (w a) (i a) (x a) (j a) (y a) (w a).1 :=
  nat_rec' (β := Fraction) (h := fun a v => Fraction.plus v.2 ((value (w a) v.1 (i a) (x a)).times
    (value (w a) v.1 (j a) (y a)))) (fst.comp hw) (const (0,0,0))
    (Fraction.plus_rec.comp (snd.comp snd) (Fraction.times_rec.comp
      (value_rec (hw.comp fst) (fst.comp snd) (hi.comp fst) (hx.comp fst))
      (value_rec (hw.comp fst) (fst.comp snd) (hj.comp fst) (hy.comp fst)))).to₂

theorem rat_eq_rec {a b : α → Fraction} (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun x => (a x).rat = (b x).rat := by
  refine ((Fraction.lt_rec.comp ha hb).not.and (Fraction.lt_rec.comp hb ha).not).of_eq ?_
  intro x
  simp only [not_lt, Fraction.val, Rat.cast_le]
  exact (and_comm.trans le_antisymm_iff.symm)

theorem fits_rec : PrimrecRel Fits := by
  change PrimrecPred (fun z : MatrixCode × GramCode => ∀ i < z.1.1, ∀ x < z.1.2.1,
    ∀ j < z.1.1, ∀ y < z.1.2.1,
    (z.1.entry i x j y).rat = (dot z.2 i x j y z.2.1).rat)
  refine bounded (fst.comp fst) ?_
  refine bounded (fst.comp (snd.comp (fst.comp fst))) ?_
  refine bounded (fst.comp (fst.comp (fst.comp fst))) ?_
  refine bounded (fst.comp (snd.comp (fst.comp (fst.comp (fst.comp fst))))) ?_
  exact rat_eq_rec
    (MatrixCode.entry_rec (fst.comp (fst.comp (fst.comp (fst.comp fst))))
      (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)) (snd.comp fst) snd)
    (dot_rec (snd.comp (fst.comp (fst.comp (fst.comp fst))))
      (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)) (snd.comp fst) snd)

end
end GramCode
end Noncomputability
end

/- Noncomputability.FlagTables -/
section
/-!
# Finite certificates for a short signed Pauli law

Each flag records a rational probability and, for each Pauli label, the image
label and one sign bit. It suffices to check additivity, injectivity, parity,
the multiplication signs and finitely many equalities of rational masses.
The check makes no reference to the entries of a conjugating unitary.
-/
noncomputable section
namespace Noncomputability.FlagTables
open Survival RealPauli Purity
open scoped Matrix

abbrev Table := ℕ × List (Fraction × List (ℕ × ℕ))

def weight (w : Table) (i : ℕ) : Fraction := (w.2.getD i default).1

def cell (w : Table) (i x : ℕ) : ℕ × ℕ :=
  (w.2.getD i default).2.getD x default

variable {b m d : ℕ} [NeZero d] (e : Label b m ≃ Fin d) (w : Table)

def move (i : ℕ) (x : Label b m) : Label b m :=
  e.symm (Fin.ofNat d (cell w i (e x)).1)

def phase (i : ℕ) (x : Label b m) : ZMod 2 := (cell w i (e x)).2

def transition (v x : Label b m) : ℚ :=
  ∑ i : Fin w.1, if move e w i v = x then (weight w i).rat else 0

def Valid : Prop :=
  w.1 ≤ 16^(b*m) + 1 ∧
  (∑ i : Fin w.1, (weight w i).rat) = 1 ∧
  (∀ i < w.1, 0 < (weight w i).rat ∧ phase e w i 0 = 0 ∧
    ∀ x y, (move e w i x = move e w i y → x = y) ∧
      move e w i (x+y) = move e w i x + move e w i y ∧
      parity (move e w i x) = parity x ∧
      phase e w i (x+y) + cross x y =
        phase e w i x + phase e w i y + cross (move e w i x) (move e w i y)) ∧
  ∀ v x y, x ≠ 0 → y ≠ 0 → parity x = parity y →
    transition e w v x = transition e w v y

private theorem mass_cast (g : Fin w.1 → LabelGroup b m)
    (hg : ∀ i, (g i).val.toFun = move e w i) (v x : Label b m) :
    (transition e w v x : ℝ) =
      mass (fun i : Fin w.1 => ((weight w i).rat : ℝ)) (fun i => (g i).val) v x := by
  rw [transition, Rat.cast_sum, mass]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : (g i).val v = move e w i v := congrFun (hg i) v
  rw [eq]
  split <;> simp

/-- The rational compression theorem supplies a passing table for any
numbering of the labels. -/
theorem exists_valid : ∃ w, Valid e w := by
  obtain ⟨k,g,p,hk,_,pos,total,_,law⟩ := exists_short_flags b m
  choose s h0 hs using fun i => phase_correction (g i)
  choose q hq using Fraction.rat_surjective
  let w : Table := (k, List.ofFn fun i => (q (p i), List.ofFn fun x : Fin d =>
    ((e ((g i).val (e.symm x))).val, (s i (e.symm x)).val)))
  have hw (i : Fin k) : (weight w i).rat = p i := by
    simp [weight,w,List.getD_eq_getElem?_getD,i.isLt,hq]
  have cell_eq (i : Fin k) (x : Label b m) :
      cell w i (e x) = ((e ((g i).val x)).val,(s i x).val) := by
    simp [cell,w,List.getD_eq_getElem?_getD,i.isLt,(e x).isLt]
  have hg (i : Fin k) : (g i).val.toFun = move e w i := by
    funext x
    rw [move, cell_eq]
    simp [Fin.ofNat_eq_cast]
  have hp (i : Fin k) : phase e w i = s i := by
    funext x
    rw [phase, cell_eq]
    exact ZMod.natCast_zmod_val (s i x)
  have hm (v x : Label b m) : (transition e w v x : ℝ) =
      mass (fun i => (p i : ℝ)) (fun i => (g i).val) v x := by
    rw [mass_cast e w g hg]
    congr 1
    exact funext fun i => congrArg (fun t : ℚ => (t : ℝ)) (hw i)
  refine ⟨w,hk,?_,?_,?_⟩
  · change (∑ i : Fin k, (weight w i).rat) = 1
    simp only [hw,total]
  · intro j hj
    let i : Fin k := ⟨j,hj⟩
    change 0 < (weight w i).rat ∧ phase e w i 0 = 0 ∧ _
    refine ⟨(hw i).symm ▸ pos i, by rw [hp,h0], ?_⟩
    intro x y
    have he : move e w j = (g i).val := (hg i).symm
    have he' : phase e w j = s i := hp i
    rw [he,he']
    exact ⟨fun h => (g i).val.injective h, (g i).property.1 x y, (g i).property.2 x, hs i x y⟩
  · intro v x y hx hy he
    apply Rat.cast_injective (α := ℝ)
    rw [hm,hm,law.flat v x y hx hy he]

/-- A passing table gives physical gates with the specified signs. -/
theorem Valid.realize (h : Valid e w) :
    ∃ (g : Fin w.1 → LabelGroup b m) (U : Fin w.1 → unitary (Register b m)),
      (∀ i, (g i).val.toFun = move e w i) ∧
      OrbitLaw (fun i : Fin w.1 => ((weight w i).rat : ℝ)) (fun i => (g i).val) ∧
      ∀ i x, (U i).val * W x * (U i).valᴴ =
        sign (phase e w i x) • W ((g i).val x) := by
  have perm (i : Fin w.1) : Function.Bijective (move e w i) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x y => ((h.2.2.1 i i.isLt).2.2 x y).1,rfl⟩
  let g : Fin w.1 → LabelGroup b m := fun i =>
    ⟨Equiv.ofBijective _ (perm i),
      fun x y => ((h.2.2.1 i i.isLt).2.2 x y).2.1,
      fun x => ((h.2.2.1 i i.isLt).2.2 x 0).2.2.1⟩
  have gates (i : Fin w.1) : ∃ U : unitary (Register b m),
      ∀ x, U.val * W x * U.valᴴ = sign (phase e w i x) • W ((g i).val x) := by
    obtain ⟨_,h0,hs⟩ := h.2.2.1 i i.isLt
    let s := phase e w i
    obtain ⟨U,hu,_,he⟩ := real_unitary_conjugacy W (signed (g i) s)
      W_basis (signed_basis _ _) W_zero (signed_zero _ _ h0)
      W_unitary (signed_unitary _ _) W_real (signed_real _ _)
      (fun x y => sign (cross x y)) (fun _ _ => sign_normSq _) W_mul
      (signed_mul _ _ (fun x y => (hs x y).2.2.2))
    exact ⟨⟨U,hu⟩,he⟩
  choose U hU using gates
  refine ⟨g,U,fun _ => rfl,⟨?_,?_,fun i => labelGroup_zero (g i),
    fun i => (g i).property.2,?_⟩,hU⟩
  · intro i
    exact_mod_cast (h.2.2.1 i i.isLt).1.le
  · exact_mod_cast h.2.1
  · intro v x y hx hy he
    rw [← mass_cast e w g (fun _ => rfl), ← mass_cast e w g (fun _ => rfl),
      h.2.2.2 v x y hx hy he]

end Noncomputability.FlagTables
end
end

/- Noncomputability.FlagIndex -/
section
/-! # Numbering the signed Pauli table -/

noncomputable section
namespace Noncomputability.FlagTables
open Survival Binary Primrec

def labelEquiv (b m : ℕ) : Label b m ≃ Fin (2^(b*m)*2^(b*m)) :=
  ((rowsEquiv b m).prodCongr (rowsEquiv b m)).trans finProdFinEquiv

variable {α : Type} [Primcodable α] {w : α → Table} {i x : α → ℕ}

theorem weight_rec (hw : Primrec w) (hi : Primrec i) :
    Primrec fun a => weight (w a) (i a) :=
  fst.comp ((list_getD default).comp (snd.comp hw) hi)

theorem cell_rec (hw : Primrec w) (hi : Primrec i) (hx : Primrec x) :
    Primrec fun a => cell (w a) (i a) (x a) :=
  (list_getD default).comp (snd.comp ((list_getD default).comp (snd.comp hw) hi)) hx

end Noncomputability.FlagTables
end
end

/- Noncomputability.LabelRec -/
section
/-! # Bounded quantification over variable Pauli alphabets

A family of labels is primitive recursive when its finite index is.
The two components are the quotient and remainder by the key dimension.
-/
noncomputable section
namespace Noncomputability.FlagTables
open Survival RealPauli Primrec
variable {α β : Type} [Primcodable α] [Primcodable β]
  {b m : α → ℕ} {x y : ∀ a, Label (b a) (m a)}

def LRec (x : ∀ a : α, Label (b a) (m a)) : Prop :=
  Primrec fun a => (labelEquiv (b a) (m a) (x a)).val

theorem LRec.comp (hx : LRec x) {f : β → α} (hf : Primrec f) :
    LRec (b := b ∘ f) (m := m ∘ f) (fun t => x (f t)) := Primrec.comp hx hf

theorem LRec.eq (hx : LRec x) (hy : LRec y) : PrimrecPred fun a => x a = y a :=
  (Primrec.eq.comp hx hy).of_eq fun a => by rw [Fin.val_inj, Equiv.apply_eq_iff_eq]

theorem lzero : LRec (b := b) (m := m) (fun _ => 0) := by
  unfold LRec
  refine (const 0).of_eq ?_
  intro a
  change 0 = (Binary.rowsEquiv (b a) (m a) 0).val +
    2^(b a*m a) * (Binary.rowsEquiv (b a) (m a) 0).val
  simp

theorem dimension_rec (hb : Primrec b) (hm : Primrec m) :
    Primrec fun a => 2^(b a * m a) :=
  Binary.pow_rec.comp (const 2) (nat_mul.comp hb hm)

theorem LRec.left (hx : LRec x) (hb : Primrec b) (hm : Primrec m) :
    Primrec fun a => (Binary.rowsEquiv (b a) (m a) (x a).1).val := by
  refine (nat_div.comp hx (dimension_rec hb hm)).of_eq fun a => ?_
  exact congrArg (fun z => z.1.val) (finProdFinEquiv.symm_apply_apply
    (Binary.rowsEquiv (b a) (m a) (x a).1,Binary.rowsEquiv (b a) (m a) (x a).2))

theorem LRec.right (hx : LRec x) (hb : Primrec b) (hm : Primrec m) :
    Primrec fun a => (Binary.rowsEquiv (b a) (m a) (x a).2).val := by
  refine (nat_mod.comp hx (dimension_rec hb hm)).of_eq fun a => ?_
  exact congrArg (fun z => z.2.val) (finProdFinEquiv.symm_apply_apply
    (Binary.rowsEquiv (b a) (m a) (x a).1,Binary.rowsEquiv (b a) (m a) (x a).2))

theorem LRec.add (hx : LRec x) (hy : LRec y) (hb : Primrec b) (hm : Primrec m) :
    LRec (b := b) (m := m) fun a => x a + y a := by
  unfold LRec
  refine (nat_add.comp (Binary.add_comp hb hm (hx.right hb hm) (hy.right hb hm))
    (nat_mul.comp (dimension_rec hb hm)
      (Binary.add_comp hb hm (hx.left hb hm) (hy.left hb hm)))).of_eq fun a => ?_
  rw [Binary.add_eq,Binary.add_eq]
  rfl

theorem LRec.parity (hx : LRec x) (hb : Primrec b) (hm : Primrec m) :
    Primrec fun a => (Survival.parity (x a)).val :=
  (Binary.pairing_comp hb hm (hx.left hb hm) (hx.right hb hm)).of_eq
    fun _ => Binary.pairing_eq _ _

theorem LRec.cross (hx : LRec x) (hy : LRec y) (hb : Primrec b) (hm : Primrec m) :
    Primrec fun a => (RealPauli.cross (x a) (y a)).val :=
  (Binary.pairing_comp hb hm (hx.right hb hm) (hy.left hb hm)).of_eq
    fun _ => Binary.pairing_eq _ _

variable {w : α → Table} {i : α → ℕ}

theorem LRec.move (hx : LRec x) (hb : Primrec b) (hm : Primrec m)
    (hw : Primrec w) (hi : Primrec i) :
    LRec (b := b) (m := m) fun a =>
      FlagTables.move (labelEquiv (b a) (m a)) (w a) (i a) (x a) := by
  have d := dimension_rec hb hm
  unfold LRec
  refine (nat_mod.comp (fst.comp (cell_rec hw hi hx)) (nat_mul.comp d d)).of_eq fun a => ?_
  simp only [FlagTables.move, Equiv.apply_symm_apply, Fin.val_ofNat]

theorem LRec.phase (hx : LRec x) (hw : Primrec w) (hi : Primrec i) :
    Primrec fun a => (FlagTables.phase (labelEquiv (b a) (m a)) (w a) (i a) (x a)).val :=
  (nat_mod.comp (snd.comp (cell_rec hw hi hx)) (const 2)).of_eq fun _ =>
    (ZMod.val_natCast _ _).symm

/-- An index larger than the alphabet wraps around. The bounded universal
test visits each legal index once. -/
def read (b m u : ℕ) : Label b m :=
  (labelEquiv b m).symm (Fin.ofNat _ u)

theorem read_rec (hb : Primrec b) (hm : Primrec m) (hi : Primrec i) :
    LRec (b := b) (m := m) (fun a => read (b a) (m a) (i a)) := by
  have d := dimension_rec hb hm
  unfold LRec
  refine (nat_mod.comp hi (nat_mul.comp d d)).of_eq fun a => ?_
  simp only [read, Equiv.apply_symm_apply, Fin.val_ofNat]

theorem all_labels (hb : Primrec b) (hm : Primrec m)
    {p : ∀ a, Label (b a) (m a) → Prop}
    (hp : PrimrecPred fun z : α × ℕ => p z.1 (read (b z.1) (m z.1) z.2)) :
    PrimrecPred fun a => ∀ x, p a x := by
  have d := dimension_rec hb hm
  refine (GramCode.bounded (p := fun a i => p a (read (b a) (m a) i))
    (nat_mul.comp d d) hp).of_eq fun a => ?_
  refine ⟨fun h x => ?_,fun h i _ => h _⟩
  let e := labelEquiv (b a) (m a) x
  have he : read (b a) (m a) e = x := by
    rw [read, show Fin.ofNat _ e.val = e by exact Fin.ext (Nat.mod_eq_of_lt e.isLt)]
    exact Equiv.symm_apply_apply _ _
  exact he ▸ h e e.isLt

end Noncomputability.FlagTables
end
end

/- Noncomputability.FractionSum -/
section
/-! # Finite sums and division by a positive integer on exact codes -/

namespace Noncomputability.Fraction

def sum (n : ℕ) (f : ℕ → Fraction) : Fraction :=
  Nat.rec (motive := fun _ => Fraction) (0,0,0) (fun i x => x.plus (f i)) n

def over (x : Fraction) (n : ℕ) : Fraction :=
  (x.1, x.2.1, (x.2.2+1)*n - 1)

theorem rat_sum (n : ℕ) (f : ℕ → Fraction) :
    (sum n f).rat = ∑ i : Fin n, (f i).rat := by
  induction n with
  | zero => simp [sum,rat]
  | succ n ih =>
    have add (u v : Fraction) : (u.plus v).rat = u.rat + v.rat := by
      exact_mod_cast (show ((u.plus v).rat : ℝ) = (u.rat : ℝ) + v.rat from u.val_plus v)
    rw [Fin.sum_univ_castSucc, show sum (n+1) f = (sum n f).plus (f n) by rfl, add, ih]
    rfl

theorem rat_over (x : Fraction) (n : ℕ) (hn : 0 < n) :
    (over x n).rat = x.rat / (n : ℚ) := by
  have h : 1 ≤ (x.2.2+1)*n := Nat.mul_pos (Nat.succ_pos _) hn
  simp only [rat, over, ← Nat.cast_one (R := ℚ), ← Nat.cast_add, Nat.sub_add_cancel h,
    Nat.cast_mul, div_div]

variable {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ → Fraction}

open Primrec in
theorem over_rec : Primrec₂ over :=
  (fst.comp fst).pair ((fst.comp (snd.comp fst)).pair
    (nat_sub.comp (nat_mul.comp (succ.comp (snd.comp (snd.comp fst))) snd) (const 1)))

open Primrec in
theorem sum_rec (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun a => sum (n a) (f a) :=
  nat_rec' (β := Fraction) (h := fun a p => p.2.plus (f a p.1)) hn (const (0,0,0))
    (plus_rec.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂

open Computable in
theorem sum_comp (hn : Computable n) (hf : Computable₂ f) :
    Computable fun a => sum (n a) (f a) :=
  nat_rec (σ := Fraction) (h := fun a p => p.2.plus (f a p.1)) hn (const (0,0,0))
    (plus_rec.to_comp.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂

end Noncomputability.Fraction
end

/- Noncomputability.FlagCheck -/
section
/-! # Computable choice of signed Pauli tables

All comparisons in the transition law use exact rational arithmetic. The
search runs on a pair of widths, independently of the input channel.
-/
noncomputable section
namespace Noncomputability.FlagTables
open Survival RealPauli Primrec

variable {α : Type} [Primcodable α] {b m : α → ℕ} {w : α → Table} {i : α → ℕ}
  {v x y : ∀ a, Label (b a) (m a)}

private theorem imp_rec {P Q : α → Prop} (hp : PrimrecPred P) (hq : PrimrecPred Q) :
    PrimrecPred fun a => P a → Q a :=
  (hp.not.or hq).of_eq fun _ => or_iff_not_imp_left.trans (by simp)

private theorem bit_eq {u v : α → ZMod 2} (hu : Primrec fun a => (u a).val)
    (hv : Primrec fun a => (v a).val) : PrimrecPred fun a => u a = v a :=
  (Primrec.eq.comp hu hv).of_eq fun _ => (ZMod.val_injective 2).eq_iff

private theorem bit_add {u v : α → ZMod 2} (hu : Primrec fun a => (u a).val)
    (hv : Primrec fun a => (v a).val) : Primrec fun a => (u a + v a).val :=
  (nat_mod.comp (nat_add.comp hu hv) (const 2)).of_eq fun _ => (ZMod.val_add _ _).symm

private theorem total_rec (hw : Primrec w) :
    PrimrecPred fun a => (∑ i : Fin (w a).1, (weight (w a) i).rat) = 1 := by
  have h : Primrec fun a => Fraction.sum (w a).1 (weight (w a)) :=
    Fraction.sum_rec (fst.comp hw) (weight_rec (hw.comp fst) snd).to₂
  exact (GramCode.rat_eq_rec h (const (1,0,0))).of_eq fun _ => by
    simp only [Fraction.rat_sum, show Fraction.rat (1,0,0) = 1 by norm_num [Fraction.rat]]

private def massCode {b m : ℕ} (w : Table) (v x : Label b m) : Fraction :=
  Fraction.sum w.1 fun i =>
    if move (labelEquiv b m) w i v = x then weight w i else (0,0,0)

private theorem massCode_rat {b m : ℕ} (w : Table) (v x : Label b m) :
    (massCode w v x).rat = transition (labelEquiv b m) w v x := by
  rw [massCode, Fraction.rat_sum, transition]
  refine Finset.sum_congr rfl fun _ _ => ?_
  split <;> simp [Fraction.rat]

private theorem mass_rec (hb : Primrec b) (hm : Primrec m) (hw : Primrec w)
    (hv : LRec v) (hx : LRec x) :
    Primrec fun a => massCode (w a) (v a) (x a) := by
  unfold massCode
  refine Fraction.sum_rec (fst.comp hw) ?_
  exact (Primrec.ite
    (((hv.comp fst).move (hb.comp fst) (hm.comp fst) (hw.comp fst) snd).eq (hx.comp fst))
    (weight_rec (hw.comp fst) snd) (const (0,0,0))).to₂

private theorem flat_rec (hb : Primrec b) (hm : Primrec m) (hw : Primrec w)
    (hv : LRec v) (hx : LRec x) (hy : LRec y) :
    PrimrecPred fun a => x a ≠ 0 → y a ≠ 0 → parity (x a) = parity (y a) →
      transition (labelEquiv (b a) (m a)) (w a) (v a) (x a) =
      transition (labelEquiv (b a) (m a)) (w a) (v a) (y a) := by
  refine imp_rec (hx.eq lzero).not (imp_rec (hy.eq lzero).not
    (imp_rec (bit_eq (hx.parity hb hm) (hy.parity hb hm)) ?_))
  exact (GramCode.rat_eq_rec (mass_rec hb hm hw hv hx) (mass_rec hb hm hw hv hy)).of_eq
    fun _ => by simp only [massCode_rat]

private theorem action_rec (hb : Primrec b) (hm : Primrec m) (hw : Primrec w)
    (hi : Primrec i) (hx : LRec x) (hy : LRec y) :
    PrimrecPred fun a =>
      let e := labelEquiv (b a) (m a)
      let g := move e (w a) (i a)
      let s := phase e (w a) (i a)
      (g (x a) = g (y a) → x a = y a) ∧
        g (x a + y a) = g (x a) + g (y a) ∧ parity (g (x a)) = parity (x a) ∧
        s (x a + y a) + cross (x a) (y a) =
          s (x a) + s (y a) + cross (g (x a)) (g (y a)) := by
  have h₁ := hx.move hb hm hw hi
  have h₂ := hy.move hb hm hw hi
  have hxy := hx.add hy hb hm
  exact (imp_rec (h₁.eq h₂) (hx.eq hy)).and
    (((hxy.move hb hm hw hi).eq (h₁.add h₂ hb hm)).and
      ((bit_eq (h₁.parity hb hm) (hx.parity hb hm)).and
        (bit_eq (bit_add (hxy.phase hw hi) (hx.cross hy hb hm))
          (bit_add (bit_add (hx.phase hw hi) (hy.phase hw hi)) (h₁.cross h₂ hb hm)))))

set_option maxHeartbeats 800000 in
theorem valid_rec (hb : Primrec b) (hm : Primrec m) (hw : Primrec w) :
    PrimrecPred fun a => Valid (labelEquiv (b a) (m a)) (w a) := by
  unfold Valid
  refine (nat_le.comp (fst.comp hw)
    (succ.comp (Binary.pow_rec.comp (const 16) (nat_mul.comp hb hm)))).and
    ((total_rec hw).and (PrimrecPred.and ?_ ?_))
  · apply GramCode.bounded (fst.comp hw)
    apply PrimrecPred.and
    · exact (Fraction.lt_rec.comp (const (0,0,0))
        (weight_rec (hw.comp fst) snd)).of_eq fun _ => by
          simp [Fraction.val,show Fraction.rat (0,0,0) = 0 by simp [Fraction.rat]]
    apply PrimrecPred.and
    · exact bit_eq ((lzero (b := b ∘ Prod.fst) (m := m ∘ Prod.fst)).phase
        (hw.comp fst) snd) (const ((0 : ZMod 2).val))
    apply all_labels (hb.comp fst) (hm.comp fst)
    apply all_labels (hb.comp (fst.comp fst)) (hm.comp (fst.comp fst))
    have u : Primrec (fun z : ((α × ℕ) × ℕ) × ℕ => z.1.1.1) := fst.comp (fst.comp fst)
    have hb' := hb.comp u
    have hm' := hm.comp u
    exact action_rec hb' hm' (hw.comp u) (snd.comp (fst.comp fst))
      (read_rec hb' hm' (snd.comp fst)) (read_rec hb' hm' snd)
  · apply all_labels hb hm
    apply all_labels (hb.comp fst) (hm.comp fst)
    apply all_labels (hb.comp (fst.comp fst)) (hm.comp (fst.comp fst))
    have u : Primrec (fun z : ((α × ℕ) × ℕ) × ℕ => z.1.1.1) := fst.comp (fst.comp fst)
    have hb' := hb.comp u
    have hm' := hm.comp u
    exact flat_rec hb' hm' (hw.comp u) (read_rec hb' hm' (snd.comp (fst.comp fst)))
      (read_rec hb' hm' (snd.comp fst)) (read_rec hb' hm' snd)

/-- One total program chooses a suitable finite distribution at every size. -/
theorem select_tables :
    ∃ w : ℕ × ℕ → Table, Computable w ∧ ∀ a, Valid (labelEquiv a.1 a.2) (w a) := by
  apply computable_witness (fun a : ℕ × ℕ => Valid (labelEquiv a.1 a.2))
  · exact (valid_rec (fst.comp fst) (snd.comp fst) snd).computablePred
  · exact fun _ => exists_valid _

end Noncomputability.FlagTables
end
end

/- Noncomputability.Cyclic -/
section
/-!
# The cyclic average in the sharing converse

A block of n uses has 2L+1 shares per use. For a fixed input let S(T) denote
the entropy of the shares in T, averaged over the unitaries *after* evaluating
each entropy. We apply submodularity directly to the receiver's sets, i.e.
the complements of the groups Gₜ. This avoids carrying a reference register
through every inequality. For a pure block input, the entropy of all shares
equals the reference entropy. No decomposition across uses is involved.
-/

noncomputable section
namespace Noncomputability.Cyclic
open Finset

variable {n L : ℕ}

@[simp] theorem mem_lost (j : Omission n L) (x : Share n L) :
    x ∈ lost j ↔ j x.1 = x.2 := by
  rcases x with ⟨i, a⟩
  simp [lost]

theorem shift_apply (j : Omission n L) (t : Fin L) (i : Fin n) :
    shift n t j i = j i + Fin.castLE (show L ≤ 2 * L + 1 by omega) t := rfl

/-- Distinct offsets give distinct shares at every use. -/
theorem shift_injective (j : Omission n L) (i : Fin n) :
    Function.Injective (fun t : Fin L => shift n t j i) := by
  intro s t h
  simp only [shift_apply] at h
  exact Fin.castLE_injective _ (add_left_cancel h)

theorem disjoint_lost (j : Omission n L) {s t : Fin L} (hne : s ≠ t) :
    Disjoint (lost (shift n s j)) (lost (shift n t j)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  apply hne
  exact shift_injective j x.1 ((mem_lost _ _).mp hx |>.trans ((mem_lost _ _).mp hy).symm)

theorem balanced_remaining (j : Omission n L) : Balanced (remaining j) := by
  intro i
  have h : (univ.filter fun a => (i, a) ∈ remaining j) =
      (univ.image fun t : Fin L => shift n t j i)ᶜ := by
    ext a
    simp [remaining, mem_biUnion]
  rw [h, card_compl, card_image_of_injective _ (shift_injective j i),
    card_univ, Fintype.card_fin, Fintype.card_fin]
  omega

/-- Conditional subadditivity, written on complements of disjoint groups. -/
theorem chain {A I : Type*} [Fintype A] [DecidableEq A] [DecidableEq I]
    (S : Finset A → ℝ) (hS : Submodular S) (G : I → Finset A)
    (hd : ∀ i j, i ≠ j → Disjoint (G i) (G j)) (s : Finset I) :
    ((s.card : ℝ) - 1) * S univ + S (s.biUnion G)ᶜ ≤ ∑ t ∈ s, S (G t)ᶜ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hd' : Disjoint (G i) (s.biUnion G) :=
      (disjoint_biUnion_right _ _ _).mpr fun j hj => hd i j (by rintro rfl; contradiction)
    have hm := hS (G i)ᶜ (s.biUnion G)ᶜ
    rw [← compl_union, ← compl_inter, disjoint_iff_inter_eq_empty.mp hd', compl_empty] at hm
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, biUnion_insert, sum_insert hi]
    linarith

/-- The underlying entropy function is held fixed while shifting the omissions. -/
theorem shift_sum (S : Finset (Share n L) → ℝ) (t : Fin L) :
    (∑ j : Omission n L, S (lost (shift n t j))ᶜ) =
    ∑ j : Omission n L, S (lost j)ᶜ :=
  Equiv.sum_comp (shift n t) (fun j => S (lost j)ᶜ)

/-- Cyclic averaging. Only a lower bound on subsets with L+1 shares
per use is needed, in addition to submodularity. -/
theorem cyclic_average (S : Finset (Share n L) → ℝ) (hS : Submodular S) (c : ℝ)
    (hT : ∀ T, Balanced T → c ≤ S T) :
    ((L : ℝ) - 1) * S univ + c ≤ L * receiverMean S := by
  have h (j : Omission n L) : ((L : ℝ) - 1) * S univ + c ≤
      ∑ t : Fin L, S (lost (shift n t j))ᶜ := by
    have hc := chain S hS (fun t => lost (shift n t j)) (fun _ _ => disjoint_lost j) univ
    rw [card_univ, Fintype.card_fin] at hc
    exact (add_le_add_right (hT _ (balanced_remaining j)) _).trans hc
  have ht := Finset.sum_le_sum (s := univ) fun j _ => h j
  rw [sum_const, card_univ, nsmul_eq_mul, sum_comm] at ht
  simp_rw [shift_sum S] at ht
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  have hp : 0 < (Fintype.card (Omission n L) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [receiverMean, ← mul_div_assoc, le_div_iff₀ hp, mul_comm _ (Fintype.card _ : ℝ)]
  exact ht

theorem flagMean_submodular {U : Type*} [Fintype U] (p : U → ℝ)
    (hp : ∀ u, 0 ≤ p u) (S : U → Finset (Share n L) → ℝ)
    (hS : ∀ u, Submodular (S u)) : Submodular (flagMean p S) := by
  intro a b
  simp only [flagMean, ← sum_add_distrib, ← mul_add]
  exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hS u a b) (hp u)

/-- A finite convex average preserves a common lower bound. -/
private theorem mean_lower {X : Type*} [Fintype X] (w : X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (f : X → ℝ) {a : ℝ}
    (h : ∀ i, a ≤ f i) : a ≤ ∑ i, w i * f i := by
  calc
    a = ∑ i, w i * a := by rw [← sum_mul, hw1, one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

/-- The receiver's entropy lower bound, in bits per block.
The lower bound on all shares comes from the complementary output of
the input channel. The balanced-subset bound is the preceding purity estimate. -/
theorem receiver_entropy {U : Type*} [Fintype U] (hL : 1 ≤ L) (b h : ℝ)
    (p : U → ℝ) (hp : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    (S : U → Finset (Share n L) → ℝ) (hS : ∀ u, Submodular (S u))
    (hfull : ∀ u, n * h ≤ S u univ)
    (hT : ∀ T, Balanced T → (n : ℝ) * L * b - n ≤ flagMean p S T) :
    (n : ℝ) * b + (1 - 1 / (L : ℝ)) * n * h - n / (L : ℝ) ≤
      receiverMean (flagMean p S) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hpos : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one hL'
  have he : n * h ≤ flagMean p S univ := mean_lower p hp hp1 _ hfull
  have hsum := cyclic_average _ (flagMean_submodular p hp S hS) _ hT
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = ((L : ℝ) - 1) * (n * h) + ((n : ℝ) * L * b - n) := by field_simp; ring
    _ ≤ _ := le_trans (add_le_add_left
      (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hL')) _) hsum

/-- The final arithmetic in the converse, allowing each signal to be mixed.
For a message x, the signal entropy is bounded from below by a convex
combination of entropies for its pure refinements y. The dimension bound
applies to the averaged signal. The flags are independent of the message. -/
theorem holevo_converse {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (hn : 0 < n) (hL : 1 ≤ L) (b h : ℝ)
    (p : U → ℝ) (hp : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (r : X → Y → ℝ) (hr : ∀ x y, 0 ≤ r x y) (hr1 : ∀ x, ∑ y, r x y = 1)
    (S : X → Y → U → Finset (Share n L) → ℝ)
    (hS : ∀ x y u, Submodular (S x y u))
    (hfull : ∀ x y u, n * h ≤ S x y u univ)
    (hT : ∀ x y T, Balanced T → (n : ℝ) * L * b - n ≤ flagMean p (S x y) T)
    (signal : X → ℝ) (hconc : ∀ x,
      (∑ y, r x y * receiverMean (flagMean p (S x y))) ≤ signal x)
    (output : ℝ) (hdim : output ≤ (n : ℝ) * (2 * L) * b) :
    (output - ∑ x, w x * signal x) / n ≤ (2 * (L : ℝ) - 1) * b - h + (h + 1) / L := by
  have hmix : (n : ℝ) * b + (1 - 1 / (L : ℝ)) * n * h - n / (L : ℝ) ≤
      ∑ x, w x * signal x := by
    refine mean_lower w hw hw1 signal fun x => le_trans ?_ (hconc x)
    refine mean_lower (r x) (hr x) (hr1 x) _ fun y => ?_
    exact receiver_entropy hL b h p hp hp1 _ (hS x y) (hfull x y) (hT x y)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [div_le_iff₀ hn']
  refine (sub_le_sub hdim hmix).trans ?_
  apply le_of_eq
  field_simp
  ring

open QIT
section Quantum
variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

private def split (D : Type) (a b s : Finset I) (hab : a ∪ b = s) (hd : Disjoint a b) :
    Words D s ≃ Words D a × Words D b where
  toFun f := (fun i => f ⟨i, hab ▸ mem_union_left b i.property⟩,
    fun i => f ⟨i, hab ▸ mem_union_right a i.property⟩)
  invFun p i := if h : i.val ∈ a then p.1 ⟨i, h⟩
    else p.2 ⟨i, (mem_union.mp (hab.symm ▸ i.property : i.val ∈ a ∪ b)).resolve_left h⟩
  left_inv f := by funext i; simp
  right_inv p := by
    apply Prod.ext <;> funext i
    · simp [i.property]
    · simp [Finset.disjoint_left.mp hd.symm i.property]

private theorem entropy_of_regroup {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (ρ : QIT.State (I → D)) (s : Finset I)
    (g : (I → D) ≃ A × B) (e : Words D s ≃ A) (f : Words D sᶜ ≃ B)
    (h : ∀ x, g x = (e ((cut D s x).1), f ((cut D s x).2))) :
    entropy ρ s = (ρ.reindex g).marginalA.vonNeumann := by
  have he : g = (cut D s).trans (e.prodCongr f) := Equiv.ext h
  rw [he]
  have hr : ρ.reindex ((cut D s).trans (e.prodCongr f)) =
      (ρ.reindex (cut D s)).reindex (e.prodCongr f) := by
    apply QIT.State.ext
    rfl
  rw [hr, QIT.State.marginalA_reindex_prodCongr, QIT.State.vonNeumann_reindex]
  rfl

variable {A B C F : Type}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype F] [DecidableEq F]

private def bcFirst (A B C F : Type) : ((A × B) × C) × F ≃ (B × C) × A × F where
  toFun p := ((p.1.1.2,p.1.2),p.1.1.1,p.2)
  invFun p := (((p.2.1,p.1.1),p.1.2),p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def bFirst (A B C F : Type) : ((A × B) × C) × F ≃ B × A × C × F where
  toFun p := (p.1.1.2,p.1.1.1,p.1.2,p.2)
  invFun p := (((p.2.1,p.1),p.2.2.1),p.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem qssa (ρ : QIT.State (((A × B) × C) × F)) :
    (ρ.reindex (bFirst A B C F)).marginalA.vonNeumann + ρ.marginalA.vonNeumann ≤
    (ρ.reindex (Equiv.prodAssoc (A × B) C F)).marginalA.vonNeumann +
    (ρ.reindex (bcFirst A B C F)).marginalA.vonNeumann := by
  have h1 : (ρ.reindex (bFirst A B C F)).marginalA = ρ.marginalA.marginalBOfABC := by
    apply QIT.State.ext
    ext i j
    simp [QIT.State.marginalBOfABC, QIT.State.marginalAB, QIT.State.marginalA,
      QIT.State.marginalB, QIT.State.reindex, bFirst, partialTraceA,
      partialTraceB, Fintype.sum_prod_type]
  have h2 : (ρ.reindex (Equiv.prodAssoc (A × B) C F)).marginalA =
      ρ.marginalA.marginalAB := by
    apply QIT.State.ext
    ext i j
    simp [QIT.State.marginalAB, QIT.State.marginalA, QIT.State.reindex,
      partialTraceB, Fintype.sum_prod_type]
  have h3 : (ρ.reindex (bcFirst A B C F)).marginalA = ρ.marginalA.marginalBC := by
    apply QIT.State.ext
    ext i j
    simp [QIT.State.marginalA, QIT.State.marginalBC, QIT.State.reindex,
      bcFirst, partialTraceB, Fintype.sum_prod_type]
  rw [h1, h2, h3]
  have h := ρ.marginalA.condMutualInfo_nonneg
  rw [QIT.State.condMutualInfo_eq] at h
  linarith

/-- Submodularity for an arbitrary joint density matrix, from strong subadditivity.
Split the tensor factors into the two differences, the intersection, and the
complement of the union. Trace out the last part before applying SSA. -/
theorem entropy_submodular (ρ : QIT.State (I → D)) : Submodular (entropy ρ) := by
  intro s t
  let a := s \ t
  let b := s ∩ t
  let c := t \ s
  let f := (s ∪ t)ᶜ
  have hab : a ∪ b = s := by ext; simp [a,b]; tauto
  have hbc : b ∪ c = t := by ext; simp [b,c]; tauto
  have hcf : c ∪ f = sᶜ := by ext; simp [c,f]; tauto
  have haf : a ∪ f = tᶜ := by ext; simp [a,f]; tauto
  have has : a ∪ sᶜ = bᶜ := by ext; simp [a,b]; tauto
  have hsc : s ∪ c = s ∪ t := by ext; simp [c]
  have dab : Disjoint a b := by simp [Finset.disjoint_left,a,b]; tauto
  have dbc : Disjoint b c := by simp [Finset.disjoint_left,b,c]; tauto
  have dcf : Disjoint c f := by simp [Finset.disjoint_left,c,f]; tauto
  have daf : Disjoint a f := by simp [Finset.disjoint_left,a,f]; tauto
  have das : Disjoint a sᶜ := by simp [Finset.disjoint_left,a]; tauto
  have dsc : Disjoint s c := by simp [Finset.disjoint_left,c]; tauto
  let ab := split D a b s hab dab
  let cf := split D c f sᶜ hcf dcf
  let abc := (split D s c (s ∪ t) hsc dsc).trans (ab.prodCongr (Equiv.refl _))
  let acf := (split D a sᶜ bᶜ has das).trans ((Equiv.refl _).prodCongr cf)
  let g := (cut D (s ∪ t)).trans (abc.prodCongr (Equiv.refl (Words D f)))
  let eB := bFirst (Words D a) (Words D b) (Words D c) (Words D f)
  let eAB := Equiv.prodAssoc (Words D a × Words D b) (Words D c) (Words D f)
  let eBC := bcFirst (Words D a) (Words D b) (Words D c) (Words D f)
  have hB := entropy_of_regroup ρ b (g.trans eB) (Equiv.refl _) acf (fun _ => rfl)
  have hABC := entropy_of_regroup ρ (s ∪ t) g abc (Equiv.refl _) (fun _ => rfl)
  have hAB := entropy_of_regroup ρ s (g.trans eAB) ab cf (fun _ => rfl)
  have hBC := entropy_of_regroup ρ t (g.trans eBC) (split D b c t hbc dbc)
    (split D a f tᶜ haf daf) (fun _ => rfl)
  change entropy ρ b + entropy ρ (s ∪ t) ≤ entropy ρ s + entropy ρ t
  rw [hB,hABC,hAB,hBC]
  exact qssa (ρ.reindex g)
end Quantum

open scoped NNReal
variable {U X Y D : Type} [Fintype U] [Fintype X] [Fintype Y] [Fintype D] [DecidableEq D]

private theorem branch_mono {p : U → ℝ} (hp : ∀ u, 0 ≤ p u)
    {f g : U → Omission n L → ℝ} (h : ∀ u j, f u j ≤ g u j) :
    branchMean p f ≤ branchMean p g := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun j _ => sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left (h u j) (hp u)

private theorem branch_bound {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    {g : U → Omission n L → ℝ} {a : ℝ} (h : ∀ u j, g u j ≤ a) :
    branchMean p g ≤ a := by
  apply (branch_mono hp (g := fun _ _ => a) h).trans
  have hcard : (Fintype.card (Omission n L) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [branchMean, ← sum_mul, hp1, one_mul, sum_const, card_univ, nsmul_eq_mul]
  exact le_of_eq (mul_div_cancel_left₀ a hcard)

private theorem branch_sum (p : U → ℝ) (w : X → ℝ) (f : X → U → Omission n L → ℝ) :
    branchMean p (fun u j => ∑ x, w x * f x u j) =
    ∑ x, w x * branchMean p (f x) := by
  simp only [branchMean, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  rw [show (∑ x, w x * ∑ j, ∑ u, p u * f x u j) =
    ∑ j, ∑ x, w x * ∑ u, p u * f x u j from by
      simp only [mul_sum]; rw [sum_comm]]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => mul_left_comm _ _ _

theorem card_receiver (j : Omission n L) :
    (lost j)ᶜ.card = n * (2 * L) := by
  have h : (lost j).card = n := by
    unfold lost
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    exact fun _ _ h => congrArg Prod.fst h
  rw [card_compl, h, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]

theorem receiver_dim (j : Omission n L) (σ : QIT.State (Words D (lost j)ᶜ)) :
    σ.vonNeumann ≤ (n : ℝ) * (2 * L) * QIT.log2 (Fintype.card D) := by
  apply σ.vonNeumann_le_log_card.trans
  apply le_of_eq
  rw [Fintype.card_fun, Fintype.card_coe, card_receiver, Nat.cast_pow]
  unfold QIT.log2
  rw [Real.log_pow]
  push_cast
  ring

/-- The actual conditional Holevo bound in bits per use. The two substantive
hypotheses are lower bounds on full and balanced-subset entropy before
routing, for each refinement of each message. The states are arbitrary
joint density matrices across the n uses. -/
theorem quantum_holevo_converse [DecidableEq Y] (hn : 0 < n) (hL : 1 ≤ L) (h : ℝ)
    (p : U → ℝ) (hp : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    (w : X → ℝ≥0) (hw : ∑ x, w x = 1)
    (r : X → Y → ℝ≥0) (hr : ∀ x, ∑ y, r x y = 1)
    (ρ : U → X → Y → QIT.State (Share n L → D))
    (hfull : ∀ x y u, n * h ≤ entropy (ρ u x y) univ)
    (hT : ∀ x y T, Balanced T →
      (n : ℝ) * L * QIT.log2 (Fintype.card D) - n ≤
      flagMean p (fun u => entropy (ρ u x y)) T) :
    branchMean p (fun u j => (received w hw r hr (ρ u) j).holevoInformation) / n ≤
      (2 * (L : ℝ) - 1) * QIT.log2 (Fintype.card D) - h + (h + 1) / L := by
  let o := fun u j => (received w hw r hr (ρ u) j).averageState.vonNeumann
  let f := fun x u j => ((received w hw r hr (ρ u) j).states x).vonNeumann
  have eq : branchMean p (fun u j => (received w hw r hr (ρ u) j).holevoInformation) =
      branchMean p o - ∑ x, (w x : ℝ) * branchMean p (f x) := by
    rw [← branch_sum p (fun x => (w x : ℝ)) f]
    simp only [QIT.Ensemble.holevoInformation, branchMean, mul_sub, sum_sub_distrib,
      sub_div, f, o, received]
  rw [eq]
  apply holevo_converse hn hL (QIT.log2 (Fintype.card D)) h p hp hp1
    (fun x => (w x : ℝ)) (fun _ => NNReal.coe_nonneg _) (by simpa using congrArg (fun t : ℝ≥0 => (t : ℝ)) hw)
    (fun x y => (r x y : ℝ)) (fun _ _ => NNReal.coe_nonneg _)
    (fun x => by simpa using congrArg (fun t : ℝ≥0 => (t : ℝ)) (hr x)) (fun x y u => entropy (ρ u x y))
    (fun x y u => entropy_submodular (ρ u x y)) hfull hT (fun x => branchMean p (f x))
    _ (branchMean p o)
  · apply branch_bound hp hp1
    exact fun u j => receiver_dim j _
  · intro x
    let g := fun y u (j : Omission n L) => entropy (ρ u x y) (lost j)ᶜ
    change ∑ y, (r x y : ℝ) * branchMean p (g y) ≤ branchMean p (f x)
    rw [← branch_sum p (fun y => (r x y : ℝ)) g]
    apply branch_mono hp
    intro u j
    exact (refinement (r x) (hr x) (ρ u x) j).vonNeumann_average_ge_sum
end Noncomputability.Cyclic
end
end

/- Noncomputability.Purity -/
section
/-! # Mean entropy on the selected shares

For the purity estimate we use the two-copy identity for the weighted
Pauli coefficients of an arbitrary joint input state. The weight is the
probability of survival. The weight at the identity is bounded separately.
-/
noncomputable section
namespace Noncomputability.Purity

open Noncomputability.Cyclic Nonadditivity Finset
open scoped Matrix Kronecker Matrix.Norms.L2Operator ComplexOrder

variable {n L : ℕ} {A D U V W : Type}
  [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype U]
  [Fintype V] [DecidableEq V] [Fintype W]

/-- Jensen's inequality in bits, using the tangent to the negative logarithm
at an upper bound on the mean purity. No commutation of the states is needed. -/
theorem entropy_of_mean_purity (p : U → ℝ) (hp : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    (σ : U → QIT.State D) {r : ℝ} (hr : 0 < r)
    (hm : ∑ u, p u * (density (σ u)).purity ≤ r) :
    -QIT.log2 r ≤ ∑ u, p u * (σ u).vonNeumann := by
  rw [QIT.log2, ← neg_div, div_le_iff₀ (Real.log_pos one_lt_two)]
  have lower (u : U) :
      1 - (density (σ u)).purity / r - Real.log r ≤ (σ u).vonNeumann * Real.log 2 := by
    let τ := density (σ u)
    have h := Real.log_le_sub_one_of_pos (div_pos τ.purity_pos hr)
    rw [Real.log_div τ.purity_pos.ne' hr.ne'] at h
    have eq : (σ u).vonNeumann * Real.log 2 = τ.vonNeumann :=
      FlagEntropy.toState_entropy τ
    rw [eq]
    apply le_trans _ τ.vonNeumann_ge_neg_log_purity
    change 1 - τ.purity / r - Real.log r ≤ -Real.log τ.purity
    linarith
  have H := sum_le_sum (s := univ) fun u _ => mul_le_mul_of_nonneg_left (lower u) (hp u)
  simp only [mul_sub, mul_one, ← mul_div_assoc, sum_sub_distrib, ← sum_div,
    ← mul_assoc, ← sum_mul, hp1, one_mul] at H
  linarith only [H, (div_le_one hr).2 hm]

theorem balanced_card (T : Finset (Share n L)) (hT : Balanced T) :
    T.card = n * (L + 1) := by
  let f (i : Fin n) := (univ.filter fun a => (i, a) ∈ T).image (Prod.mk i)
  have eq : T = univ.biUnion f := by
    ext ⟨i,a⟩
    simp [f]
  have disj : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint f := by
    intro i _ j _ h
    apply disjoint_left.mpr
    rintro ⟨k,a⟩ hi hj
    simp [f] at hi hj
    exact h (hi.2.trans hj.2.symm)
  have hc (i : Fin n) : (f i).card = L + 1 :=
    (card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).trans (hT i)
  rw [eq, card_biUnion disj]
  simp [hc]

/-- The dimension-normalized purity estimate implies precisely the balanced
subset hypothesis used in the cyclic Holevo bound. -/
theorem balanced_entropy_of_purity [Nonempty D] (T : Finset (Share n L)) (hT : Balanced T)
    (p : U → ℝ) (hp : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    (σ : U → QIT.State (Share n L → D))
    (hm : (Fintype.card (Words D T) : ℝ) *
      ∑ u, p u * (density (reduced (σ u) T)).purity ≤ (2 * (Fintype.card D : ℝ)) ^ n) :
    (n : ℝ) * L * QIT.log2 (Fintype.card D) - n ≤
      flagMean p (fun u => entropy (σ u)) T := by
  let d : ℝ := Fintype.card D
  have hd : 0 < d := by unfold d; positivity
  have hc : (Fintype.card (Words D T) : ℝ) = d ^ n * d ^ (n * L) := by
    simp [Words, d, balanced_card T hT, mul_add, pow_add, mul_comm]
  rw [hc, mul_pow, mul_comm ((2 : ℝ) ^ n), mul_assoc] at hm
  have h := le_of_mul_le_mul_left hm (pow_pos hd n)
  have hr := (le_div_iff₀ (pow_pos hd (n * L))).2 ((mul_comm _ _).trans_le h)
  refine le_trans ?_ (entropy_of_mean_purity p hp hp1 (fun u => reduced (σ u) T)
    (div_pos (by positivity) (pow_pos hd (n * L))) hr)
  change (n : ℝ) * L * QIT.log2 d - n ≤ _
  rw [QIT.log2, QIT.log2, Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  push_cast
  have h2 := Real.log_pos one_lt_two
  apply le_of_eq
  field_simp
  ring

/-- The averaging over flags factors only the probability of survival.
The function of all input Pauli labels can be arbitrary. -/
theorem survival_sum (p : Fin n → U → ℝ) (pull : Fin n → U → W ↪ V)
    (a : (Fin n → V) → ℝ) :
    (∑ u, productLaw p u * ∑ y : Fin n → W, a (fun i => pull i (u i) (y i))) =
    ∑ x : Fin n → V, (∏ i, survival (p i) (pull i) (x i)) * a x := by
  classical
  have inner (u : Fin n → U) :
      (∑ y : Fin n → W, a (fun i => pull i (u i) (y i))) =
      ∑ x : Fin n → V, (∏ i, if x i ∈ univ.image (pull i (u i)) then (1 : ℝ) else 0) *
        a x := by
    let f (y : Fin n → W) (i : Fin n) := pull i (u i) (y i)
    have hf : Function.Injective f := fun _ _ h => funext fun i =>
      (pull i (u i)).injective (congrFun h i)
    have mem (x : Fin n → V) :
        (∀ i, x i ∈ univ.image (pull i (u i))) ↔ x ∈ univ.image f := by
      simp only [mem_image, mem_univ, true_and]
      constructor
      · intro h
        choose y hy using h
        exact ⟨y, funext hy⟩
      · rintro ⟨y, rfl⟩ i
        exact ⟨y i, rfl⟩
    simp only [Fintype.prod_ite_zero, prod_const_one, mem, ite_mul, one_mul, zero_mul,
      ← sum_filter, filter_mem_eq_inter, univ_inter]
    exact (sum_image (f := a) hf.injOn).symm
  simp only [inner, productLaw, mul_sum, ← mul_assoc, ← prod_mul_distrib]
  rw [sum_comm]
  simp only [survival, Fintype.prod_sum, sum_mul]

/-- Completeness of the orthogonal basis gives the swap matrix as its
unweighted two-copy sum. -/
theorem swap_sum [Nonempty A] (P : V → Matrix A A ℂ) (hP : TraceBasis P) :
    ∑ v, P v ⊗ₖ (P v)ᴴ =
    (Fintype.card A : ℂ) • Matrix.of (fun i j : A × A => if i.swap = j then (1 : ℂ) else 0) := by
  let F : Matrix (A × A) V ℂ := Matrix.of fun i v => P v i.2 i.1
  let d : ℂ := Fintype.card A
  have hd : d ≠ 0 := by unfold d; exact_mod_cast Fintype.card_ne_zero
  have gram : Fᴴ * F = d • (1 : Matrix V V ℂ) := by
    ext i j : 1
    simpa [F, d, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
      using hP.gram i j
  have hc : Fintype.card V = Fintype.card (A × A) := by
    rw [hP.card, Fintype.card_prod, pow_two]
  have inverse : (d⁻¹ • Fᴴ) * F = 1 := by
    rw [Matrix.smul_mul, gram, inv_smul_smul₀ hd]
  have eq : F * Fᴴ = d • (1 : Matrix (A × A) (A × A) ℂ) := by
    rw [Matrix.mul_eq_one_comm_of_card_eq _ _ _ hc, Matrix.mul_smul] at inverse
    rw [← inverse, smul_inv_smul₀ hd]
  ext ⟨i,k⟩ ⟨j,l⟩ : 1
  simpa [F, d, Matrix.mul_apply, Matrix.one_apply, Matrix.sum_apply, Matrix.kronecker,
    eq_comm] using congrArg (fun M => M (j,i) (k,l)) eq

private theorem pauli_moment [Nonempty A] [Zero V] (P : V → Matrix A A ℂ)
    (hP : TraceBasis P) (h0 : P 0 = 1) {a : ℝ} (ha : 0 ≤ a) :
    let B := ∑ v, (((if v = 0 then (1 : ℝ) else 0) + a : ℝ) : ℂ) • (P v ⊗ₖ (P v)ᴴ)
    B.IsHermitian ∧ ‖B‖ ≤ 1 + a * Fintype.card A := by
  let S : Matrix (A × A) (A × A) ℂ :=
    Matrix.of fun i j => if i.swap = j then 1 else 0
  have hS : S.IsHermitian := by
    ext ⟨i,k⟩ ⟨j,l⟩ : 1
    simp [S, eq_comm, and_comm]
  have hSS : S * S = 1 := by
    ext i j : 1
    simp only [S, Matrix.of_apply, Matrix.mul_apply, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, sum_ite_eq]
    simp
  have hu : S ∈ unitary _ := by
    change Sᴴ * S = 1 ∧ S * Sᴴ = 1
    rw [hS.eq]
    exact ⟨hSS, hSS⟩
  let c : ℂ := (a : ℂ) * Fintype.card A
  have hc : IsSelfAdjoint c := by simp [IsSelfAdjoint, c]
  have hn : ‖c‖ = a * Fintype.card A := by simp [c, abs_of_nonneg ha]
  have eq : (∑ v, (((if v = 0 then (1 : ℝ) else 0) + a : ℝ) : ℂ) • (P v ⊗ₖ (P v)ᴴ))
      = 1 + c • S := by
    simp only [Complex.ofReal_add, add_smul, sum_add_distrib, ← Finset.smul_sum, swap_sum P hP]
    simp [h0, ite_smul, c, S, smul_smul]
  dsimp only
  rw [eq]
  refine ⟨Matrix.isHermitian_one.add (hS.smul hc), (norm_add_le _ _).trans ?_⟩
  rw [norm_one, norm_smul, CStarRing.norm_of_mem_unitary hu, hn, mul_one]

/-- Pauli survival controls mean purity even for an input entangled across
all uses. The only probabilistic hypothesis concerns a single nonzero label. -/
theorem mean_purity [Nonempty A] [Nonempty D] [Nonempty W] [DecidableEq W] [Zero V]
    (p : Fin n → U → ℝ) (hp : ∀ i u, 0 ≤ p i u) (hp1 : ∀ i, ∑ u, p i u = 1)
    (P : V → Matrix A A ℂ) (hP : TraceBasis P) (h0 : P 0 = 1)
    (Q : (Fin n → W) → Matrix D D ℂ) (hQ : TraceBasis Q)
    (pull : Fin n → U → W ↪ V) {a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ i v, v ≠ 0 → survival (p i) (pull i) v ≤ a)
    (ρ : QIT.State (Fin n → A)) (σ : (Fin n → U) → QIT.State D)
    (hcoeff : Pullback P Q pull ρ σ) :
    (Fintype.card D : ℝ) * ∑ u, productLaw p u * (density (σ u)).purity ≤
      (1 + a * Fintype.card A) ^ n := by
  let f (x : Fin n → V) := Complex.normSq (ρ.matrix * Moment.blockTensor (fun i => P (x i))).trace
  have parse (u : Fin n → U) :
      (Fintype.card D : ℝ) * (density (σ u)).purity =
      ∑ y : Fin n → W, f (fun i => pull i (u i) (y i)) := by
    rw [MaskedPurity.parseval Q hQ.card hQ.gram]
    exact sum_congr rfl (fun y _ => hcoeff u y)
  have heq : (Fintype.card D : ℝ) * ∑ u, productLaw p u * (density (σ u)).purity =
      ∑ x : Fin n → V, (∏ i, survival (p i) (pull i) (x i)) * f x := by
    rw [← survival_sum, mul_sum]
    apply sum_congr rfl
    intro u _
    rw [mul_left_comm, parse]
  let w (v : V) := (if v = 0 then (1 : ℝ) else 0) + a
  have hle (i : Fin n) (v : V) : survival (p i) (pull i) v ≤ w v := by
    by_cases h : v = 0
    · have h1 : survival (p i) (pull i) v ≤ ∑ u, p i u := by
        exact sum_le_sum fun u _ => mul_le_of_le_one_right (hp i u) (by split <;> simp)
      simpa [hp1, w, h] using h1.trans (le_add_of_nonneg_right ha)
    · simpa [w, h] using hs i v h
  have hnon (i : Fin n) (v : V) : 0 ≤ survival (p i) (pull i) v :=
    sum_nonneg fun u _ => mul_nonneg (hp i u) (by split <;> simp)
  obtain ⟨hB, hnorm⟩ := pauli_moment P hP h0 ha
  have hm := Moment.product_moment_le w P hB ρ.matrix ρ.pos ρ.trace_eq_one
  rw [Fintype.card_fin] at hm
  rw [heq]
  refine le_trans ?_ (hm.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm _))
  apply sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_right (prod_le_prod (fun i _ => hnon i (x i))
    (fun i _ => hle i (x i))) (Complex.normSq_nonneg _)

/-- The elementary dimension estimate in Section II. The proof also works
when the local share dimension is any integer at least two. -/
theorem alpha_factor {d : ℝ} (hd : 2 ≤ d) (hL : 2 ≤ L) :
    0 ≤ alpha d L ∧ 1 + alpha d L * d ^ (2*L+1) ≤ 2*d := by
  have hd1 : 1 ≤ d := by linarith
  have hd0 : 0 < d := by linarith
  have h4 : 4 ≤ d ^ 2 := by nlinarith
  have h16 : 16 ≤ d ^ (2*L) := by
    calc
      16 = (2:ℝ)^4 := by norm_num
      _ ≤ d ^ 4 := pow_le_pow_left₀ (by norm_num) hd _
      _ ≤ d ^ (2*L) := pow_le_pow_right₀ hd1 (by omega)
  have hk : 0 < d ^ (2*L) - 1 := by linarith
  unfold alpha
  refine ⟨by positivity, ?_⟩
  have ht : (1 + 1 / d ^ 2) / (d ^ (2*L) - 1) * d ^ (2*L) ≤ 4/3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hk]
    calc
      _ ≤ (1 + 1 / 4) * d ^ (2*L) := by gcongr
      _ ≤ _ := by linarith
  rw [pow_succ d (2*L), ← mul_assoc]
  linarith only [mul_le_mul_of_nonneg_right ht hd0.le, hd]

/-- Balanced shares have high entropy on average over the public unitaries.
Neither site independence of the state nor independence of its reductions
is assumed. The flag law is a product and the Pauli action is local. -/
theorem balanced_entropy [Nonempty A] [Nonempty D] [Nonempty W] [DecidableEq W] [Zero V]
    (hL : 2 ≤ L) (hd : 2 ≤ Fintype.card D)
    (hA : Fintype.card A = Fintype.card D ^ (2*L+1))
    (T : Finset (Share n L)) (hT : Cyclic.Balanced T)
    (p : Fin n → U → ℝ) (hp : ∀ i u, 0 ≤ p i u) (hp1 : ∀ i, ∑ u, p i u = 1)
    (P : V → Matrix A A ℂ) (hP : TraceBasis P) (h0 : P 0 = 1)
    (Q : (Fin n → W) → Matrix (Words D T) (Words D T) ℂ) (hQ : TraceBasis Q)
    (pull : Fin n → U → W ↪ V)
    (hs : ∀ i v, v ≠ 0 → survival (p i) (pull i) v ≤ alpha (Fintype.card D) L)
    (ρ : QIT.State (Fin n → A)) (σ : (Fin n → U) → QIT.State (Share n L → D))
    (hcoeff : Pullback P Q pull ρ (fun u => reduced (σ u) T)) :
    (n : ℝ) * L * QIT.log2 (Fintype.card D) - n ≤
      flagMean (productLaw p) (fun u => entropy (σ u)) T := by
  have hp0 (u : Fin n → U) : 0 ≤ productLaw p u := prod_nonneg fun i _ => hp i (u i)
  have hp' : ∑ u, productLaw p u = 1 := by
    simpa [hp1, productLaw] using (Fintype.prod_sum p).symm
  obtain ⟨ha, hm⟩ := alpha_factor (d := Fintype.card D) (by exact_mod_cast hd) hL
  apply balanced_entropy_of_purity T hT _ hp0 hp'
  refine (mean_purity p hp hp1 P hP h0 Q hQ pull ha hs ρ _ hcoeff).trans ?_
  rw [hA, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) hm _

open scoped NNReal

/-- Combine the local Pauli estimate and cyclic averaging. Inputs to the
encoding and the share states may be entangled across all uses. The public
flag determines the isometry, while each message has a finite refinement. -/
theorem quantum_holevo_of_pauli {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    [Nonempty A] [Nonempty D] [Nonempty W] [DecidableEq W] [Zero V]
    (hn : 0 < n) (hL : 2 ≤ L) (hd : 2 ≤ Fintype.card D)
    (hA : Fintype.card A = Fintype.card D ^ (2*L+1)) (h : ℝ)
    (p : Fin n → U → ℝ) (hp : ∀ i u, 0 ≤ p i u) (hp1 : ∀ i, ∑ u, p i u = 1)
    (w : X → ℝ≥0) (hw : ∑ x, w x = 1)
    (r : X → Y → ℝ≥0) (hr : ∀ x, ∑ y, r x y = 1)
    (P : V → Matrix A A ℂ) (hP : TraceBasis P) (h0 : P 0 = 1)
    (ρ : X → Y → QIT.State (Fin n → A))
    (σ : (Fin n → U) → X → Y → QIT.State (Share n L → D))
    (hfull : ∀ x y u, n * h ≤ entropy (σ u x y) univ)
    (hact : ∀ T : Finset (Share n L), Cyclic.Balanced T →
      ∃ (Q : (Fin n → W) → Matrix (Words D T) (Words D T) ℂ)
        (pull : Fin n → U → W ↪ V), TraceBasis Q ∧
        (∀ i v, v ≠ 0 → survival (p i) (pull i) v ≤ alpha (Fintype.card D) L) ∧
        ∀ x y, Pullback P Q pull (ρ x y) (fun u => reduced (σ u x y) T)) :
    branchMean (productLaw p)
      (fun u j => (received w hw r hr (σ u) j).holevoInformation) / n ≤
      (2 * (L : ℝ) - 1) * QIT.log2 (Fintype.card D) - h + (h + 1) / L := by
  have hp0 (u : Fin n → U) : 0 ≤ productLaw p u := prod_nonneg fun i _ => hp i (u i)
  have hp' : ∑ u, productLaw p u = 1 := by
    simpa [hp1, productLaw] using (Fintype.prod_sum p).symm
  refine quantum_holevo_converse hn (by omega) h _ hp0 hp' w hw r hr σ hfull ?_
  intro x y T hT
  obtain ⟨Q, pull, hQ, hs, hcoeff⟩ := hact T hT
  exact balanced_entropy hL hd hA T hT p hp hp1 P hP h0 Q hQ pull hs (ρ x y)
    (fun u => σ u x y) (hcoeff x y)

end Noncomputability.Purity
end
end

/- Noncomputability.PauliRational -/
section
/-!
# Dyadic entries of a real Clifford conjugation

The signed action on Pauli matrices determines the conjugation on every
matrix unit. Each coefficient is an explicitly given integer divided by
the dimension of the binary space. The conjugating matrix itself can
have irrational entries.
-/

namespace Noncomputability.RealPauli
noncomputable section
open Survival Finset
open scoped Matrix Kronecker

/-- Read off the expansion of one matrix unit from the two-copy swap identity. -/
theorem single_expansion {A V : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype V] [DecidableEq V] (P : V → Matrix A A ℂ) (hP : Purity.TraceBasis P)
    (i j : A) :
    (Fintype.card A : ℂ) • Matrix.single i j (1 : ℂ) = ∑ z, star (P z i j) • P z := by
  ext a c
  have h := congrArg (fun M : Matrix (A × A) (A × A) ℂ => M (a,j) (c,i))
    (Purity.swap_sum P hP)
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Prod.swap_prod_mk, Prod.mk.injEq,
    Matrix.single_apply, and_comm, eq_comm, mul_comm] using h.symm

variable {b m : ℕ}

def integerSign (t : ZMod 2) : ℤ := if t = 0 then 1 else -1

def integerEntry (z : Label b m) (i j : Rows b m) : ℤ :=
  if i = j + z.1 then integerSign (parity (z.2,j)) else 0

theorem integerSign_cast (t : ZMod 2) : (integerSign t : ℂ) = sign t := by
  unfold integerSign sign
  split <;> simp

theorem integerEntry_cast (z : Label b m) (i j : Rows b m) :
    (integerEntry z i j : ℂ) = W z i j := by
  unfold integerEntry W
  split <;> simp [integerSign_cast]

private theorem entry_star (z : Label b m) (i j : Rows b m) :
    star (W z i j) = W z i j := by
  unfold W
  split <;> simp

variable (g : Label b m → Label b m) (s : Label b m → ZMod 2)

/-- Integer numerator of the coefficient taking the input unit (i,j)
to the output entry (a,c). -/
def conjugateNumerator (i j a c : Rows b m) : ℤ :=
  ∑ z : Label b m, integerEntry z i j * (integerSign (s z) * integerEntry (g z) a c)

def conjugateCoeff (i j a c : Rows b m) : ℚ :=
  (conjugateNumerator g s i j a c : ℚ) / 2^(b*m)

section Action

variable (U : Matrix (Rows b m) (Rows b m) ℂ)
variable (h : ∀ z, U * W z * Uᴴ = sign (s z) • W (g z))

include h in
theorem conjugate_single (i j a c : Rows b m) :
    (U * Matrix.single i j (1 : ℂ) * Uᴴ) a c = (conjugateCoeff g s i j a c : ℂ) := by
  have hc : Fintype.card (Rows b m) = 2^(b*m) := by
    simp only [Rows, Sharing.Word, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_mul]
  have he := congrArg (fun M : Matrix (Rows b m) (Rows b m) ℂ => (U * M * Uᴴ) a c)
    (single_expansion W W_basis i j)
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, h,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, entry_star, hc, Nat.cast_pow,
    Nat.cast_ofNat] at he
  rw [conjugateCoeff, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat,
    eq_div_iff (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)), mul_comm]
  simpa only [conjugateNumerator, Int.cast_sum, Int.cast_mul, integerEntry_cast,
    integerSign_cast] using he

include h in
theorem conjugate_rational (i j a c : Rows b m) :
    ∃ q : ℚ, (U * Matrix.single i j (1 : ℂ) * Uᴴ) a c = (q : ℂ) :=
  ⟨conjugateCoeff g s i j a c, conjugate_single g s U h i j a c⟩

include h in
theorem entry_product (i j a c : Rows b m) :
    U a i * star (U c j) = (conjugateCoeff g s i j a c : ℂ) := by
  rw [← conjugate_single g s U h, Matrix.mul_apply, sum_eq_single_of_mem j (mem_univ j)]
  · simp
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]

end Action
end
end Noncomputability.RealPauli
end

/- Noncomputability.FlagCoeff -/
section
/-!
# Exact coefficients from a signed Pauli table

The computation needs only the shift, phase and image of each label.
The table may be arbitrary. Reduction modulo the label count and modulo
two agrees with the finite semantics even before the validity checks.
-/

namespace Noncomputability.FlagTables
open Survival RealPauli Binary

private def signFraction (t : ℕ) : Fraction :=
  if t % 2 = 0 then (1,0,0) else (0,1,0)

private def entryFraction (b m z u v : ℕ) : Fraction :=
  if u = Binary.add b m v (z / 2^(b*m)) then
    signFraction (pairing b m (z % 2^(b*m)) v)
  else (0,0,0)

private def imageIndex (b m : ℕ) (w : Table) (i z : ℕ) : ℕ :=
  (cell w i z).1 % (2^(b*m)*2^(b*m))

private def summand (b m : ℕ) (w : Table) (i u v a c z : ℕ) : Fraction :=
  (entryFraction b m z u v).times
    ((signFraction (cell w i z).2).times (entryFraction b m (imageIndex b m w i z) a c))

/-- Coefficient from input matrix unit (u,v) to output position (a,c). -/
def coeff (b m : ℕ) (w : Table) (i u v a c : ℕ) : Fraction :=
  (Fraction.sum (2^(b*m)*2^(b*m)) (summand b m w i u v a c)).over (2^(b*m))

section Correctness

variable {b m : ℕ}

private theorem signFraction_eq (t : ℕ) :
    (signFraction t).rat = (integerSign (t : ZMod 2) : ℚ) := by
  have e : (t : ZMod 2) = 0 ↔ t % 2 = 0 := by rw [← ZMod.val_natCast, ZMod.val_eq_zero]
  unfold signFraction integerSign
  simp only [e]
  split <;> simp [Fraction.rat]

private theorem quot_label (z : Label b m) :
    (labelEquiv b m z).val / 2^(b*m) = (rowsEquiv b m z.1).val :=
  congrArg (fun t : Fin (2^(b*m)) × Fin (2^(b*m)) ↦ t.1.val)
    (finProdFinEquiv.symm_apply_apply (rowsEquiv b m z.1, rowsEquiv b m z.2))

private theorem rem_label (z : Label b m) :
    (labelEquiv b m z).val % 2^(b*m) = (rowsEquiv b m z.2).val :=
  congrArg (fun t : Fin (2^(b*m)) × Fin (2^(b*m)) ↦ t.2.val)
    (finProdFinEquiv.symm_apply_apply (rowsEquiv b m z.1, rowsEquiv b m z.2))

private theorem entryFraction_eq (z : Label b m) (u v : Rows b m) :
    (entryFraction b m (labelEquiv b m z) (rowsEquiv b m u) (rowsEquiv b m v)).rat =
      (integerEntry z u v : ℚ) := by
  have he : (rowsEquiv b m u).val = (rowsEquiv b m (v + z.1)).val ↔ u = v + z.1 :=
    Fin.ext_iff.symm.trans (rowsEquiv b m).injective.eq_iff
  simp only [entryFraction, quot_label, rem_label, add_eq, pairing_eq, he, integerEntry]
  split
  · rw [signFraction_eq, ZMod.natCast_zmod_val]
  · simp [Fraction.rat]

private theorem imageIndex_eq (w : Table) (i : ℕ) (z : Label b m) :
    imageIndex b m w i (labelEquiv b m z) =
      (labelEquiv b m (move (labelEquiv b m) w i z)).val := by
  rw [move, Equiv.apply_symm_apply]
  rfl

private theorem summand_eq (w : Table) (i : ℕ) (u v a c : Rows b m) (z : Label b m) :
    (summand b m w i (rowsEquiv b m u) (rowsEquiv b m v) (rowsEquiv b m a)
      (rowsEquiv b m c) (labelEquiv b m z)).rat =
      ((integerEntry z u v * (integerSign (phase (labelEquiv b m) w i z) *
        integerEntry (move (labelEquiv b m) w i z) a c) : ℤ) : ℚ) := by
  rw [summand, Fraction.rat_times, Fraction.rat_times, imageIndex_eq, entryFraction_eq,
    entryFraction_eq, signFraction_eq, Int.cast_mul, Int.cast_mul]
  rfl

/-- The arithmetic formula computes the exact conjugation coefficient,
without constructing any entries of a conjugating unitary. -/
theorem coeff_eq (w : Table) (i : ℕ) (u v a c : Rows b m) :
    (coeff b m w i (rowsEquiv b m u) (rowsEquiv b m v)
      (rowsEquiv b m a) (rowsEquiv b m c)).rat =
    conjugateCoeff (move (labelEquiv b m) w i) (phase (labelEquiv b m) w i) u v a c := by
  rw [coeff, Fraction.rat_over _ _ (by positivity), Fraction.rat_sum, conjugateCoeff,
    conjugateNumerator, Int.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  refine (Equiv.sum_comp (labelEquiv b m) (fun z ↦ (summand b m w i (rowsEquiv b m u)
    (rowsEquiv b m v) (rowsEquiv b m a) (rowsEquiv b m c) z).rat)).symm.trans ?_
  exact Finset.sum_congr rfl fun z _ ↦ summand_eq w i u v a c z

end Correctness

section Recursive
open Primrec

variable {α : Type} [Primcodable α] {b m i u v a c z : α → ℕ} {w : α → Table}

private theorem signFraction_rec : Primrec signFraction :=
  Primrec.ite (Primrec.eq.comp (nat_mod.comp .id (const 2)) (const 0))
    (const (1,0,0)) (const (0,1,0))

private theorem entryFraction_rec (hb : Primrec b) (hm : Primrec m)
    (hz : Primrec z) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun x ↦ entryFraction (b x) (m x) (z x) (u x) (v x) := by
  have hd := pow_rec.comp (const 2) (nat_mul.comp hb hm)
  exact Primrec.ite (Primrec.eq.comp hu (add_comp hb hm hv (nat_div.comp hz hd)))
    (signFraction_rec.comp (pairing_comp hb hm (nat_mod.comp hz hd) hv)) (const (0,0,0))

private theorem imageIndex_rec (hb : Primrec b) (hm : Primrec m)
    (hw : Primrec w) (hi : Primrec i) (hz : Primrec z) :
    Primrec fun x ↦ imageIndex (b x) (m x) (w x) (i x) (z x) := by
  have hd := pow_rec.comp (const 2) (nat_mul.comp hb hm)
  exact nat_mod.comp (fst.comp (cell_rec hw hi hz)) (nat_mul.comp hd hd)

private theorem summand_rec (hb : Primrec b) (hm : Primrec m)
    (hw : Primrec w) (hi : Primrec i) (hu : Primrec u) (hv : Primrec v)
    (ha : Primrec a) (hc : Primrec c) (hz : Primrec z) :
    Primrec fun x ↦ summand (b x) (m x) (w x) (i x) (u x) (v x) (a x) (c x) (z x) :=
  Fraction.times_rec.comp (entryFraction_rec hb hm hz hu hv)
    (Fraction.times_rec.comp (signFraction_rec.comp (snd.comp (cell_rec hw hi hz)))
      (entryFraction_rec hb hm (imageIndex_rec hb hm hw hi hz) ha hc))

theorem coeff_rec (hb : Primrec b) (hm : Primrec m)
    (hw : Primrec w) (hi : Primrec i) (hu : Primrec u) (hv : Primrec v)
    (ha : Primrec a) (hc : Primrec c) :
    Primrec fun x ↦ coeff (b x) (m x) (w x) (i x) (u x) (v x) (a x) (c x) := by
  have hd := pow_rec.comp (const 2) (nat_mul.comp hb hm)
  exact Fraction.over_rec.comp
    (Fraction.sum_rec (f := fun x ↦ summand (b x) (m x) (w x) (i x) (u x) (v x) (a x) (c x))
      (nat_mul.comp hd hd)
      (summand_rec (hb.comp fst) (hm.comp fst) (hw.comp fst) (hi.comp fst)
        (hu.comp fst) (hv.comp fst) (ha.comp fst) (hc.comp fst) snd).to₂) hd

end Recursive
end Noncomputability.FlagTables
end

/- Noncomputability.SharingEncoder -/
section
/-!
# Marginals of the sharing encoder with a maximally mixed key

The input is an arbitrary operator on R and the full block of data words B.
Each partial trace identifies at least one output coordinate per use.
Equality of the two input key labels then forces the entire output labels
to coincide. Summing the surviving diagonal entries is a translation on
binary words, or a uniform average of such translations.
-/

namespace Noncomputability.Sharing

open Nonadditivity.Entropy QIT
open scoped Kronecker
noncomputable section

abbrev Words (b n : ℕ) := Fin n → Word b
abbrev Keys (b n L : ℕ) := Fin n → Key b L

variable {b n L : ℕ} {R : Type}

/-- Permute the BK basis while leaving the reference alone. -/
def withRef (R : Type) (b : ℕ) (j : Fin n → Fin (2*L+1)) :
    Equiv.Perm ((R × Words b n) × Keys b n L) :=
  let e := Equiv.prodAssoc R (Words b n) (Keys b n L)
  (e.trans ((Equiv.refl R).prodCongr (block b j))).trans e.symm

/-- Encode an arbitrary RB operator with a maximally mixed key.
The resulting coordinates are ((reference, omitted), retained). -/
def joint (j : Fin n → Fin (2*L+1)) (ρ : CMatrix (R × Words b n)) :
    CMatrix ((R × Words b n) × Keys b n L) :=
  Matrix.reindex (withRef R b j) (withRef R b j)
    (ρ ⊗ₖ (maximallyMixed (Keys b n L)).matrix)

/-- A unitary on an independent maximally mixed key has no effect in this branch. -/
theorem mixed_unitary {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (U : CMatrix A) (h : U * U.conjTranspose = 1) :
    U * (maximallyMixed A).matrix * U.conjTranspose = (maximallyMixed A).matrix := by
  simp only [maximallyMixed, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h]

private theorem mixed_apply {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (a c : A) :
    (maximallyMixed A).matrix a c = if a = c then (Fintype.card A : ℂ)⁻¹ else 0 := by
  by_cases h : a = c <;> simp [maximallyMixed, h]

variable (j : Fin n → Fin (2*L+1)) (ρ : CMatrix (R × Words b n))

private theorem joint_apply (r s : R) (x y : Words b n) (k l : Keys b n L) :
    joint j ρ ((r,x),k) ((s,y),l) =
      ρ (r, x + sums k) (s, y + sums l) *
      (if ((block b j).symm (x,k)).2 = ((block b j).symm (y,l)).2
       then (Fintype.card (Keys b n L) : ℂ)⁻¹ else 0) := by
  change ρ (r, ((block b j).symm (x,k)).1) (s, ((block b j).symm (y,l)).1) *
    (maximallyMixed (Keys b n L)).matrix ((block b j).symm (x,k)).2
      ((block b j).symm (y,l)).2 = _
  rw [mixed_apply, block_decode, block_decode]

/-- Exchange the two blocks of shares, keeping the reference first. -/
def exchange (R A B : Type) : ((R × A) × B) ≃ ((R × B) × A) :=
  ((Equiv.prodAssoc R A B).trans ((Equiv.refl R).prodCongr (Equiv.prodComm A B))).trans
    (Equiv.prodAssoc R B A).symm

/-- Trace out the omitted words. The entire retained block is maximally
mixed and independent of R, even for inputs entangled across all uses. -/
theorem trace_omitted :
    QIT.partialTraceB (Matrix.reindex (exchange R _ _) (exchange R _ _) (joint j ρ)) =
      QIT.partialTraceB ρ ⊗ₖ (maximallyMixed (Keys b n L)).matrix := by
  ext ⟨r,k⟩ ⟨s,l⟩
  change (∑ x, joint j ρ ((r,x),k) ((s,x),l)) = (∑ z, ρ (r,z) (s,z)) *
    (maximallyMixed (Keys b n L)).matrix k l
  simp only [joint_apply, key_eq_of_omitted, mixed_apply]
  by_cases h : k = l
  · subst l
    rw [← Finset.sum_mul]
    exact congrArg (· * _) (Equiv.sum_comp (Equiv.addRight (sums k)) (fun z => ρ (r,z) (s,z)))
  · simp [h]

/-- Tracing out the reference as well leaves the receiver maximally mixed
for every trace-one input. -/
theorem trace_reference [Fintype R] :
    QIT.partialTraceA (joint j ρ) = ρ.trace • (maximallyMixed (Keys b n L)).matrix := by
  ext k l
  have ht (r : R) : (∑ x, joint j ρ ((r,x),k) ((r,x),l)) =
      (∑ z, ρ (r,z) (r,z)) * (maximallyMixed (Keys b n L)).matrix k l :=
    congrArg (fun M : CMatrix (R × Keys b n L) => M (r,k) (r,l)) (trace_omitted j ρ)
  change (∑ a : R × Words b n, joint j ρ (a,k) (a,l)) =
    (∑ a, ρ a a) * (maximallyMixed (Keys b n L)).matrix k l
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => ht r

private theorem sum_translates (hL : 0 < L) (f : Words b n → ℂ) (x : Words b n) :
    (∑ k : Keys b n L, f (x + sums k)) * (Fintype.card (Keys b n L) : ℂ)⁻¹ =
    (∑ z, f z) * (Fintype.card (Words b n) : ℂ)⁻¹ := by
  have uniform (y : Words b n) :
      (∑ k : Keys b n L, f (y + sums k)) = ∑ k : Keys b n L, f (x + sums k) := by
    let i : Fin (2*L) := ⟨0, by omega⟩
    let d : Keys b n L := fun t a => if i = a then y t - x t else 0
    have hs : sums d = y - x := by
      funext t
      simp [sums, d]
    have hadd (k : Keys b n L) : sums (k + d) = sums k + sums d := by
      funext t
      simp [sums, Finset.sum_add_distrib]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight d) (fun k => f (x + sums k)))
    refine Finset.sum_congr rfl fun k _ => congrArg f ?_
    change y + sums k = x + sums (k + d)
    rw [hadd, hs]
    abel
  have hs : (Fintype.card (Words b n) : ℂ) * (∑ k : Keys b n L, f (x + sums k)) =
      (Fintype.card (Keys b n L) : ℂ) * ∑ z, f z := by
    calc
      _ = ∑ y : Words b n, ∑ k : Keys b n L, f (y + sums k) := by
        simp_rw [uniform]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = _ := by
        rw [Finset.sum_comm]
        have he (k : Keys b n L) : (∑ y, f (y + sums k)) = ∑ z, f z :=
          Equiv.sum_comp (Equiv.addRight (sums k)) f
        simp_rw [he]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff
    (by exact_mod_cast Fintype.card_ne_zero) (by exact_mod_cast Fintype.card_ne_zero)]
  simpa only [mul_comm] using hs

/-- Trace out the retained words. The omitted block is maximally mixed
and independent of the reference, provided the retained block is nonempty per use. -/
theorem trace_kept (hL : 0 < L) :
    QIT.partialTraceB (joint j ρ) = QIT.partialTraceB ρ ⊗ₖ (maximallyMixed (Words b n)).matrix := by
  ext ⟨r,x⟩ ⟨s,y⟩
  change (∑ k, joint j ρ ((r,x),k) ((s,y),k)) = (∑ z, ρ (r,z) (s,z)) *
    (maximallyMixed (Words b n)).matrix x y
  simp only [joint_apply, key_eq_of_kept j hL, mixed_apply]
  by_cases h : x = y
  · subst y
    simp only [if_true, ← Finset.sum_mul]
    exact sum_translates (L := L) hL (fun z => ρ (r,z) (s,z)) x
  · simp [h]

end
end Noncomputability.Sharing
end

/- Noncomputability.SharingBranch -/
section
/-!
# Coherent information on one branch of the sharing construction

A whole block of the input is fed through an arbitrary Stinespring
isometry, and the auxiliary register through any unitary. The coherent
information of this branch is expressed in terms of the entropy of the
original output. No tensor-product assumption on the input is used.
-/

namespace Noncomputability.Sharing

open Nonadditivity Entropy Channels QIT
open scoped Kronecker
noncomputable section

section Split

variable {I E B : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype B]
  (V : KrausChannel I (E × B) (Unit × Unit))

/-- Send E to the environment and B to the receiver. -/
def discardFirst : KrausChannel I B E where
  kraus := fun e => Matrix.of fun b a => V.kraus ((),()) (e,b) a
  complete := by
    ext i j
    have h := congrArg (fun M : CMatrix I => M i j) V.complete
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply] at h ⊢
    exact h

theorem discardFirst_map (ρ : CMatrix I) :
    (discardFirst V).map ρ = QIT.partialTraceA (V.map ρ) := by
  ext b c
  simp only [discardFirst, KrausChannel.map, QIT.partialTraceA, Fintype.sum_prod_type,
    Fintype.sum_unique, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]

theorem discardFirst_complementary (ρ : CMatrix I) :
    (discardFirst V).complementary.map ρ = QIT.partialTraceB (V.map ρ) := by
  ext e f
  simp only [discardFirst, KrausChannel.complementary, KrausChannel.map, QIT.partialTraceB,
    Fintype.sum_prod_type, Fintype.sum_unique, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply]

end Split

variable {b n L : ℕ} {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  (N : KrausChannel I E (Words b n)) (j : Fin n → Fin (2 * L + 1))
  (U : unitary (CMatrix (Keys b n L))) (ρ : DensityMatrix I)

/-- First apply the two isometries, then permute the basis to expose the omitted words. -/
def encodeChannel :
    KrausChannel (I × Keys b n L) ((E × Words b n) × Keys b n L) (Unit × Unit) :=
  (N.stinespringChannel.tensor (KrausChannel.unitaryChannel U)).reindex
    (Equiv.refl _) (withRef E b j)

/-- The physical receiver channel in a fixed branch. -/
def receiver : KrausChannel (I × Keys b n L) (Keys b n L) (E × Words b n) :=
  discardFirst (encodeChannel N j U)

omit [DecidableEq E] in
theorem encodeChannel_output :
    (encodeChannel N j U).map (ρ.tensor (maximallyMixed (Keys b n L))).matrix =
      joint j (N.stinespringChannel.map ρ.matrix) := by
  unfold encodeChannel joint
  rw [DensityMatrix.tensor_matrix]
  refine (KrausChannel.reindex_map _ (Equiv.refl _) (withRef E b j)
    (ρ.matrix ⊗ₖ (maximallyMixed (Keys b n L)).matrix)).trans ?_
  rw [KrausChannel.tensor_map, KrausChannel.unitaryChannel_map, mixed_unitary]
  simp [← Matrix.star_eq_conjTranspose]

omit [DecidableEq E] in
theorem receiver_output :
    (receiver N j U).output (ρ.tensor (maximallyMixed (Keys b n L))) =
      maximallyMixed (Keys b n L) := by
  apply DensityMatrix.ext
  rw [KrausChannel.output_matrix, receiver, discardFirst_map, encodeChannel_output,
    trace_reference, KrausChannel.trace_map, ρ.normalized, one_smul]

theorem environment_output (hL : 0 < L) :
    (receiver N j U).complementary.output (ρ.tensor (maximallyMixed (Keys b n L))) =
      (N.output ρ).tensor (maximallyMixed (Words b n)) := by
  apply DensityMatrix.ext
  rw [KrausChannel.output_matrix, receiver, discardFirst_complementary, encodeChannel_output,
    trace_kept j _ hL, DensityMatrix.tensor_matrix, KrausChannel.output_matrix]
  have h : QIT.partialTraceB (N.stinespringChannel.map ρ.matrix) = N.map ρ.matrix :=
    Matrix.ext (N.stinespring_partialTrace_environment ρ.matrix)
  rw [h]

theorem coherent_receiver (hL : 0 < L) :
    Channel.coherent (receiver N j U) (ρ.tensor (maximallyMixed (Keys b n L))) =
      (n : ℝ) * (2 * L - 1 : ℝ) * b * Real.log 2 - (N.output ρ).vonNeumann := by
  rw [Channel.coherent, receiver_output, environment_output N j U ρ hL,
    DensityMatrix.tensor_entropy, maximallyMixed_entropy, maximallyMixed_entropy]
  simp only [Keys, Words, Key, Word, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Optimize over all inputs, without needing attainment of minimum entropy. -/
theorem receiver_lower [Nonempty I] (hL : 0 < L) :
    (n : ℝ) * (2 * L - 1 : ℝ) * b * Real.log 2 - N.minimumEntropy ≤
      Channel.quantumInfo (receiver N j U) := by
  apply sub_le_comm.mp
  apply le_csInf (N.outputs_nonempty.image _)
  rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
  apply sub_le_comm.mp
  rw [← coherent_receiver N j U σ hL]
  exact Channel.coherent_le_quantumInfo _ _

section Pad

variable {K : Type} [Fintype K] (T : KrausChannel I E K) (e : K ↪ Words b n)

/-- Zero Kraus operators embed an arbitrary environment into binary words. -/
def padEnvironment : KrausChannel I E (Words b n) where
  kraus := Function.extend e T.kraus 0
  complete := by
    refine Eq.trans ?_ T.complete
    symm
    refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
    · intro w hw
      rw [Function.extend_apply' _ _ _ hw]
      simp
    · intro a
      rw [e.injective.extend_apply]

omit [DecidableEq E] in
theorem padEnvironment_map (X : CMatrix I) : (padEnvironment T e).map X = T.map X := by
  unfold KrausChannel.map
  symm
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · intro w hw
    simp only [padEnvironment, Function.extend_apply' _ _ _ hw]
    simp
  · intro a
    simp only [padEnvironment, e.injective.extend_apply]

theorem padEnvironment_minimum :
    (padEnvironment T e).minimumEntropy = T.minimumEntropy := by
  have h : (padEnvironment T e).output = T.output :=
    funext fun σ => DensityMatrix.ext (padEnvironment_map T e σ.matrix)
  unfold KrausChannel.minimumEntropy KrausChannel.outputs
  rw [h]

theorem padded_lower [Nonempty I] (hL : 0 < L) :
    (n : ℝ) * (2 * L - 1 : ℝ) * b * Real.log 2 - T.minimumEntropy ≤
      Channel.quantumInfo (receiver (padEnvironment T e) j U) := by
  rw [← padEnvironment_minimum T e]
  exact receiver_lower _ _ _ hL

end Pad

end
end Noncomputability.Sharing
end


