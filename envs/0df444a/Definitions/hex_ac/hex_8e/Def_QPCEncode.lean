-- Prove2me | Definitions.hex_ac.hex_8e.Def_QPCEncode
-- name    : QPCEncode
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T16:42:31.846915+00:00
-- url     : https://prove2.me/theorems/ac8e6d9b-c071-523c-8147-88cec37d5890
-- title:
--   Rational tables for signed matrix pencils
-- statement:
--   Finite signed sums of normalized pencils are encoded by matrix tables. Rational scaling and flag weights ensure valid channel data and preserve the comparison between the two signs.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11). Supporting Lean modules include Positivity.Parameters, Positivity.TabulateSets, Positivity.FlagCode, Positivity.SignedWeights, Positivity.TabulateData.

import Definitions.hex_41.hex_91.Def_QPCCoding
import Definitions.hex_ba.hex_81.Def_QPCPencil
import Definitions.hex_21.hex_72.Def_QPCScore
import Definitions.hex_de.hex_8b.Def_QPCSeries
import Definitions.hex_50.hex_0b.Def_QPCCycles
import Definitions.hex_42.hex_9c.Def_QPCMemory
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.Sublists
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Block

/- Positivity.Parameters -/
section
/-!
# A single rational step size for a signed expression

The output size dominates every cycle length. The total coefficient
bound uses the two natural numerators of each fraction and ignores its
positive denominator. The reciprocal step size is an explicit integer.
-/

namespace CapacityPositivity.Readout

open Noncomputability CapacityPositivity.Cycle

abbrev Term := Fraction × Words.Atom

def width (a : ℕ) (e : Words.Expr) := 2 + (e.map fun p => (labels a p.2).length).sum

def magnitude (x : Fraction) := x.1 + x.2.1

def charge (a : ℕ) (p : Term) := magnitude p.1 * budget (labels a p.2).length

def mass (a : ℕ) (e : Words.Expr) := (e.map (charge a)).sum

def fine (m : ℕ) := 2 * (m + 2000*m^2 + 1)

def denom (a : ℕ) (e : Words.Expr) :=
  10000 * (width a e + 1) * (budget 2 + 1) * (mass a e + 1)

noncomputable def step (a : ℕ) (e : Words.Expr) : ℝ := (denom a e : ℝ)⁻¹

theorem width_ge (a : ℕ) (e : Words.Expr) : 2 ≤ width a e := Nat.le_add_right _ _

theorem width_bound (a : ℕ) (e : Words.Expr) (p : Term) (hp : p ∈ e) :
    (labels a p.2).length ≤ width a e := by
  unfold width
  exact le_trans (List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.mem_map_of_mem (f := fun p : Term => (labels a p.2).length) hp))
    (Nat.le_add_left _ _)

theorem magnitude_bound (x : Fraction) : |x.val| ≤ (magnitude x : ℝ) := by
  have hg : 1 ≤ (x.2.2 : ℝ) + 1 := by simp
  rw [Fraction.val_eq, abs_div, abs_of_pos (by linarith : 0 < (x.2.2 : ℝ)+1)]
  apply (div_le_self (abs_nonneg _) hg).trans
  rw [magnitude, Nat.cast_add]
  exact (abs_sub _ _).trans_eq (by simp)

theorem denom_pos (a : ℕ) (e : Words.Expr) : 0 < denom a e := by
  unfold denom
  positivity

theorem step_pos (a : ℕ) (e : Words.Expr) : 0 < step a e :=
  inv_pos.mpr (Nat.cast_pos.mpr (denom_pos _ _))

private theorem bounded (a : ℕ) (e : Words.Expr) :
    10000 * (width a e + 1) ≤ denom a e ∧
    10000 * (budget 2 + 1) ≤ denom a e ∧
    10000 * (mass a e + 1) ≤ denom a e := by
  unfold denom
  refine ⟨?_,?_,?_⟩
  · exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

theorem step_size (a : ℕ) (e : Words.Expr) {n : ℕ} (hn : n ≤ width a e) :
    step a e * (2*n) ≤ 1/2 := by
  have h : 4*n ≤ denom a e := (show 4*n ≤ 10000*(width a e + 1) by omega).trans (bounded a e).1
  have hp : 0 < (denom a e : ℝ) := Nat.cast_pos.mpr (denom_pos _ _)
  rw [step, inv_mul_le_iff₀ hp]
  have ht : 4 * (n : ℝ) ≤ denom a e := by exact_mod_cast h
  linarith

theorem step_cost (a : ℕ) (e : Words.Expr) :
    (budget 2 : ℝ) * step a e ≤ 1/2 := by
  have h : 2 * budget 2 ≤ denom a e :=
    (show 2 * budget 2 ≤ 10000*(budget 2 + 1) by omega).trans (bounded a e).2.1
  have hp : 0 < (denom a e : ℝ) := Nat.cast_pos.mpr (denom_pos _ _)
  rw [step, ← div_eq_mul_inv, div_le_iff₀ hp]
  have ht : 2 * (budget 2 : ℝ) ≤ denom a e := by exact_mod_cast h
  linarith

theorem step_mass (a : ℕ) (e : Words.Expr) :
    (mass a e : ℝ) * step a e ≤ 1/10000 := by
  have h : 10000 * mass a e ≤ denom a e :=
    (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (bounded a e).2.2
  have hp : 0 < (denom a e : ℝ) := Nat.cast_pos.mpr (denom_pos _ _)
  rw [step, ← div_eq_mul_inv, div_le_iff₀ hp]
  have ht : 10000 * (mass a e : ℝ) ≤ denom a e := by exact_mod_cast h
  linarith

theorem uniform_upper {m : ℕ} {h V R : ℝ}
    (hm : (m : ℝ) * h ≤ 1/10000) :
    (m : ℝ) * remainder h V R - fine m * (R^2/2) ≤ V^2 / 1000 := by
  have he := mul_le_mul_of_nonneg_right hm (add_nonneg (sq_nonneg V) (sq_nonneg R))
  have hq := sq_nonneg (V - 2000*(m:ℝ)*R)
  rw [fine, remainder]
  push_cast
  linarith only [he, hq, sq_nonneg V, sq_nonneg R, sq_nonneg ((m:ℝ)*R)]

end CapacityPositivity.Readout
end

/- Positivity.TabulateSets -/
section
/-!
# Enumerating the subsets of a cycle

A subset is stored as a sublist of the list of edge indices. All
sublists occur once, and their lengths are the subset cardinalities.
-/

namespace CapacityPositivity.Tabulate

def sets (n : ℕ) : List (List ℕ) := (List.range n).sublists

def edges (n : ℕ) (z : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val ∈ z

theorem mem_edges (n : ℕ) (z : List ℕ) (i : Fin n) :
    i ∈ edges n z ↔ i.val ∈ z := by simp [edges]

theorem edges_card {n : ℕ} {z : List ℕ} (hz : z ∈ sets n) :
    (edges n z).card = z.length := by
  have h := List.mem_sublists.mp hz
  have he : (edges n z).image Fin.val = z.toFinset := by
    ext i
    rw [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (mem_edges n z j).mp hj
    · intro hi
      let j : Fin n := ⟨i, List.mem_range.mp (h.subset hi)⟩
      exact ⟨j, (mem_edges n z j).mpr hi, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, he,
    List.toFinset_card_of_nodup (List.nodup_range.sublist h)]

theorem sets_surjective (n : ℕ) :
    Function.Surjective (fun u : Fin (sets n).length => edges n ((sets n).get u)) := by
  intro S
  let z := (List.range n).filter (fun k => decide (k ∈ S.image Fin.val))
  have hz : z ∈ sets n := List.mem_sublists.mpr List.filter_sublist
  obtain ⟨u,hu⟩ := List.get_of_mem hz
  refine ⟨u,?_⟩
  change edges n ((sets n).get u) = S
  rw [hu]
  ext i
  simp only [mem_edges, z, List.mem_filter, List.mem_range, Fin.isLt, true_and, decide_eq_true_eq]
  simp [Finset.mem_image, Fin.val_inj]

noncomputable def subsetEquiv (n : ℕ) : Fin (sets n).length ≃ Finset (Fin n) :=
  Equiv.ofBijective (fun u => edges n ((sets n).get u))
    ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨sets_surjective n, by simp [sets, List.length_sublists, Fintype.card_finset]⟩)

open Primrec in
theorem sets_rec : Primrec sets := by
  let step := fun (i : ℕ) (L : List (List ℕ)) => L ++ L.map (fun z => z ++ [i])
  have h : Primrec₂ step :=
    list_append.comp snd (list_map
      (g := fun (p : ℕ × List (List ℕ)) z => z ++ [p.1]) snd
      (list_append.comp snd (list_cons.comp (fst.comp fst) (const []))).to₂)
  refine (nat_rec₁ [[]] h).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change step n (Nat.rec [[]] step n) = _
    rw [ih]
    simp only [step, sets, List.range_succ, List.sublists_concat]

end CapacityPositivity.Tabulate
end

/- Positivity.FlagCode -/
section
/-!
# Computing Choi tables for publicly flagged preparation channels

The output index stores the flag as its high digit. The table supplies
only rational probabilities and prepared-state entries. The construction
needs no entries of a Kraus realization or of a matrix square root.
-/

namespace CapacityPositivity.FlagCode

open Noncomputability Noncomputability.Channel Noncomputability.Sharing
open Nonadditivity Entropy Channels

/-- Indices are flag, input letter, row, and column in that order. -/
abbrev Table := List (List (List (List Fraction)))

def state (s : Table) (u i x y : ℕ) : Fraction :=
  (((s.getD u []).getD i []).getD x []).getD y (0,0,0)

def entry (o : ℕ) (w : List Fraction) (s : Table) (i x j y : ℕ) : Fraction :=
  if i = j ∧ x / o = y / o then
    (w.getD (x / o) (0,0,0)).times (state s (x / o) i (x % o) (y % o))
  else (0,0,0)

def code (d o f : ℕ) (w : List Fraction) (s : Table) : MatrixCode :=
  MatrixCode.pack d (f*o) (entry o w s)

section Computation
open Primrec
variable {α : Type} [Primcodable α]

theorem state_rec {s : α → Table} {u i x y : α → ℕ}
    (hs : Primrec s) (hu : Primrec u) (hi : Primrec i) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun a => state (s a) (u a) (i a) (x a) (y a) :=
  (list_getD (0,0,0)).comp ((list_getD []).comp
    ((list_getD []).comp ((list_getD []).comp hs hu) hi) hx) hy

theorem entry_rec {o i x j y : α → ℕ} {w : α → List Fraction} {s : α → Table}
    (ho : Primrec o) (hw : Primrec w) (hs : Primrec s) (hi : Primrec i)
    (hx : Primrec x) (hj : Primrec j) (hy : Primrec y) :
    Primrec fun a => entry (o a) (w a) (s a) (i a) (x a) (j a) (y a) := by
  have hu := nat_div.comp hx ho
  exact Primrec.ite ((Primrec.eq.comp hi hj).and (Primrec.eq.comp hu (nat_div.comp hy ho)))
    (Fraction.times_rec.comp ((list_getD (0,0,0)).comp hw hu)
      (state_rec hs hu hi (nat_mod.comp hx ho) (nat_mod.comp hy ho))) (const (0,0,0))

theorem code_rec {d o f : α → ℕ} {w : α → List Fraction} {s : α → Table}
    (hd : Primrec d) (ho : Primrec o) (hf : Primrec f) (hw : Primrec w) (hs : Primrec s) :
    Primrec fun a => code (d a) (o a) (f a) (w a) (s a) := by
  refine MatrixCode.pack_rec hd (nat_mul.comp hf ho) ?_
  have proj : Primrec fun a : (((α × ℕ) × ℕ) × ℕ) × ℕ => a.1.1.1.1 :=
    fst.comp (fst.comp (fst.comp fst))
  exact entry_rec (ho.comp proj) (hw.comp proj) (hs.comp proj)
    (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)) (snd.comp fst) snd

theorem computable_code {d o f : α → ℕ} {w : α → List Fraction} {s : α → Table}
    (hd : Computable d) (ho : Computable o) (hf : Computable f)
    (hw : Computable w) (hs : Computable s) :
    Computable fun a => code (d a) (o a) (f a) (w a) (s a) := by
  have h : Primrec fun a : ℕ × ℕ × ℕ × List Fraction × Table =>
      code a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 :=
    code_rec fst (fst.comp snd) (fst.comp (snd.comp snd))
      (fst.comp (snd.comp (snd.comp snd))) (snd.comp (snd.comp (snd.comp snd)))
  exact h.to_comp.comp (hd.pair (ho.pair (hf.pair (hw.pair hs))))

end Computation
noncomputable section

variable {d o f : ℕ} (hd : 0 < d) (ho : 0 < o) (p : FlagLaw (Fin f))
    (S : Fin f → Fin d → DensityMatrix (Fin o))

def branches := flagged p fun u => Preparation.channel (S u)

/-- Number the flag and output in product order. The environment can be
numbered independently as it does not occur in the description. -/
def physical : Channel where
  input := d
  output := f * o
  env := Fintype.card (Fin f × Fin d × Fin o)
  input_pos := hd
  output_pos := Nat.mul_pos (by simpa using (Fintype.card_pos_iff.mpr p.nonempty)) ho
  kraus := ((branches p S).reindex (Equiv.refl _) finProdFinEquiv).reindexKraus
    (Fintype.equivFin _)

def labels : Relabel (physical hd ho p S).kraus (branches p S) where
  input := Equiv.refl _
  output := finProdFinEquiv.symm
  env := (Fintype.equivFin _).symm
  eq _ _ _ := rfl

theorem physical_map (X : Matrix (Fin d) (Fin d) ℂ) (a b : Fin f) (x y : Fin o) :
    (physical hd ho p S).kraus.map X (finProdFinEquiv (a,x)) (finProdFinEquiv (b,y)) =
      if a = b then (p.weight a : ℂ) * (Preparation.channel (S a)).map X x y else 0 := by
  let e := @finProdFinEquiv f o
  have he : ((branches p S).reindex (Equiv.refl _) e).map X =
      Matrix.reindex e e ((branches p S).map X) :=
    (branches p S).reindex_map (Equiv.refl _) e X
  change (((branches p S).reindex (Equiv.refl _) e).reindexKraus
    (Fintype.equivFin _)).map X (e (a,x)) (e (b,y)) = _
  rw [KrausChannel.reindexKraus_map, he, Matrix.reindex_apply, Matrix.submatrix_apply,
    e.symm_apply_apply, e.symm_apply_apply, branches, flagged_entry]

theorem kills : ClassicalCopy.Kills (physical hd ho p S).kraus := by
  intro i j hij
  change Fin d at i j
  ext x y : 1
  obtain ⟨⟨a,x⟩, rfl⟩ := (@finProdFinEquiv f o).surjective x
  obtain ⟨⟨b,y⟩, rfl⟩ := (@finProdFinEquiv f o).surjective y
  refine (physical_map hd ho p S (Matrix.single i j 1) a b x y).trans ?_
  rw [Preparation.kills (S a) i j hij]
  simp
  rfl

private theorem unit (S : Fin d → DensityMatrix (Fin o)) (i j : Fin d) :
    (Preparation.channel S).map (Matrix.single i j 1) = if i = j then (S i).matrix else 0 := by
  by_cases h : i = j
  · subst j
    rw [Preparation.map, if_pos rfl, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [Matrix.single_apply_same, one_smul]
    · intro j _ hj
      simp [Ne.symm hj]
  · rw [Preparation.kills S i j h, if_neg h]

/-- Every output entry, including coherences between flags or input
letters, agrees with the tabulated fraction. -/
theorem encodes (w : List Fraction) (s : Table)
    (hw : ∀ u, p.weight u = (w.getD u.val (0,0,0)).val)
    (hs : ∀ u i x y, (S u i).matrix x y = ((state s u i x y).rat : ℂ)) :
    Encodes (code d o f w s) (physical hd ho p S) := by
  refine ⟨fun i x j y => entry o w s i x j y, MatrixCode.pack_eq _ _ _, ?_⟩
  change ∀ (i : Fin d) (x : Fin (f*o)) (j : Fin d) (y : Fin (f*o)),
    (physical hd ho p S).kraus.map (Matrix.single i j 1) x y =
      ((entry o w s i x j y).rat : ℂ)
  intro i x j y
  obtain ⟨⟨a,x⟩, rfl⟩ := (@finProdFinEquiv f o).surjective x
  obtain ⟨⟨b,y⟩, rfl⟩ := (@finProdFinEquiv f o).surjective y
  have idx (u : Fin f) (z : Fin o) : (finProdFinEquiv (u,z)).val = z.val + o * u.val := rfl
  have zero : (Fraction.rat (0,0,0) : ℂ) = 0 := by simp [Fraction.rat]
  refine (physical_map hd ho p S (Matrix.single i j 1) a b x y).trans ?_
  rw [unit]
  simp only [entry, idx, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ ho,
    Nat.div_eq_of_lt (Fin.isLt _), Nat.mod_eq_of_lt (Fin.isLt _), zero_add,
    ← Fin.ext_iff]
  by_cases hab : a = b <;> by_cases hij : i = j <;>
    simp [hab, hij, zero, hw, hs, Fraction.rat_times, Fraction.val]

end
end CapacityPositivity.FlagCode
end

/- Positivity.SignedWeights -/
section
/-!
# Signed sums from two public flag distributions

Each signed fraction stores two natural numerators and a common positive
denominator. Use one numerator on each side and add one to every branch
mass. The extra baseline flag receives one plus the other side's total
ordinary mass. This equalizes the two totals, including for the empty batch.
-/

namespace CapacityPositivity.Signed

open Noncomputability Noncomputability.Sharing

abbrev Data := List (List (List Fraction))
abbrev Batch := List (Fraction × Data)
abbrev Input := ℕ × ℕ × Batch

def one : Fraction := (1,0,0)

def coeff (b : Batch) (i : ℕ) : Fraction := (b.getD i ((0,0,0),[])).1

def mass (side : Bool) (b : Batch) (i : ℕ) : Fraction :=
  let x := coeff b i
  one.plus (if side then x.1 else x.2.1, 0, x.2.2)

def subtotal (side : Bool) (b : Batch) := Fraction.sum b.length (mass side b)

def base (side : Bool) (b : Batch) := one.plus (subtotal (!side) b)

def total (b : Batch) := (base true b).plus (subtotal true b)

def inverse (x : Fraction) : Fraction := (x.2.2 + 1,0,x.1 - x.2.1 - 1)

def weights (side : Bool) (b : Batch) : List Fraction :=
  ((base side b).times (inverse (total b))) ::
    (List.range b.length).map fun u => (mass side b u).times (inverse (total b))

noncomputable section

theorem one_val : one.val = 1 := by norm_num [one,Fraction.val_eq]

theorem mass_val (side : Bool) (b : Batch) (i : ℕ) :
    (mass side b i).val =
    1 + ((if side then (coeff b i).1 else (coeff b i).2.1 : ℕ) : ℝ) /
      ((coeff b i).2.2 + 1 : ℝ) := by
  rw [mass,Fraction.val_plus,one_val]
  simp [Fraction.val_eq]

theorem mass_pos (side : Bool) (b : Batch) (i : ℕ) : 0 < (mass side b i).val := by
  rw [mass_val]
  positivity

theorem mass_diff (b : Batch) (i : ℕ) :
    (mass true b i).val - (mass false b i).val = (coeff b i).val := by
  rw [mass_val,mass_val,Fraction.val_eq]
  simp [sub_div]

theorem subtotal_val (side : Bool) (b : Batch) :
    (subtotal side b).val = ∑ u : Fin b.length, (mass side b u).val := by
  simp only [subtotal,Fraction.val,Fraction.rat_sum,Rat.cast_sum]

theorem subtotal_nonneg (side : Bool) (b : Batch) : 0 ≤ (subtotal side b).val := by
  rw [subtotal_val]
  exact Finset.sum_nonneg fun _ _ => (mass_pos _ _ _).le

theorem base_pos (side : Bool) (b : Batch) : 0 < (base side b).val := by
  rw [base,Fraction.val_plus,one_val]
  exact add_pos_of_pos_of_nonneg zero_lt_one (subtotal_nonneg _ _)

theorem total_val (side : Bool) (b : Batch) :
    (base side b).val + (subtotal side b).val = (total b).val := by
  cases side <;> simp [total,base,Fraction.val_plus,add_right_comm]

theorem total_pos (b : Batch) : 0 < (total b).val := by
  rw [← total_val true]
  exact add_pos_of_pos_of_nonneg (base_pos _ _) (subtotal_nonneg _ _)

theorem inverse_val (x : Fraction) (h : 0 < x.val) : (inverse x).val = x.val⁻¹ := by
  rw [Fraction.val_eq, Fraction.val_eq, inverse]
  rw [Fraction.val_eq, lt_div_iff₀ (by positivity), zero_mul, sub_pos] at h
  have hn : x.2.1 < x.1 := by exact_mod_cast h
  have he : (↑(x.1 - x.2.1 - 1) : ℝ) + 1 = x.1 - (x.2.1 : ℝ) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.sub_add_cancel (by omega),
      Nat.cast_sub hn.le]
  simp [he, inv_div]

def law (side : Bool) (b : Batch) : FlagLaw (Fin (b.length + 1)) where
  weight u := (Fin.cases (motive := fun _ => Fraction) (base side b)
    (fun i => mass side b i) u).val / (total b).val
  nonneg u := by
    apply div_nonneg _ (total_pos b).le
    cases u using Fin.cases
    · exact (base_pos _ _).le
    · exact (mass_pos _ _ _).le
  sum_one := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero,Fin.cases_succ,← Finset.sum_div,← add_div,
      ← subtotal_val,total_val,div_self (total_pos b).ne']

theorem law_pos (side : Bool) (b : Batch) (u : Fin (b.length + 1)) :
    0 < (law side b).weight u := by
  apply div_pos _ (total_pos b)
  cases u using Fin.cases
  · exact base_pos _ _
  · exact mass_pos _ _ _

theorem weights_val (side : Bool) (b : Batch) (u : Fin (b.length + 1)) :
    (law side b).weight u = ((weights side b).getD u (0,0,0)).val := by
  have hv (x : Fraction) : (x.times (inverse (total b))).val = x.val / (total b).val := by
    rw [div_eq_mul_inv, ← inverse_val _ (total_pos b)]
    simp [Fraction.val,Fraction.rat_times]
  cases u using Fin.cases with
  | zero => exact (hv _).symm
  | succ i =>
    simp [law,weights,List.getD_eq_getElem?_getD,i.isLt,hv]

theorem signed_sum (b : Batch) (f : Fin (b.length + 1) → ℝ) :
    (∑ u, (law true b).weight u * f u) - (∑ u, (law false b).weight u * f u) =
    (∑ u : Fin b.length, (coeff b u).val * (f u.succ - f 0)) / (total b).val := by
  have hb : (base true b).val - (base false b).val =
      -(∑ i : Fin b.length, (coeff b i).val) := by
    simp only [base,Fraction.val_plus,Bool.not_true,Bool.not_false,add_sub_add_left_eq_sub,
      subtotal_val, ← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mass_diff,neg_sub]
  rw [← Finset.sum_sub_distrib, Fin.sum_univ_succ]
  simp only [law,Fin.cases_zero,Fin.cases_succ,← sub_mul,← sub_div,hb,mass_diff,
    div_mul_eq_mul_div,← Finset.sum_div,← add_div]
  rw [neg_mul,Finset.sum_mul,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end
end CapacityPositivity.Signed
end

/- Positivity.TabulateData -/
section
/-!
# Primitive recursive tabulation of cycle states

A selected edge contributes one unit in each orientation. The two
indices of a padded entry are tested before the entry is tabulated.
-/

namespace CapacityPositivity.Tabulate

open Noncomputability

def orient (e f x y : ℕ) : Fraction :=
  if e = x ∧ f = y then (1,0,0) else (0,0,0)

def edge (l z : List ℕ) (i x y e : ℕ) : Fraction :=
  if e ∈ z ∧ (l.getD e 0 = 0 ∨ l.getD e 0 = i + 1) then
    (orient e ((e + 1) % l.length) x y).plus (orient ((e + 1) % l.length) e x y)
  else (0,0,0)

def inside (H : ℕ) (l z : List ℕ) (i x y : ℕ) : Fraction :=
  if x < l.length ∧ y < l.length then
    (Fraction.sum l.length (edge l z i x y)).over H
  else (0,0,0)

def entry (o H : ℕ) (l z : List ℕ) (i x y : ℕ) : Fraction :=
  ((if x = y then (1,0,0) else (0,0,0) : Fraction).plus (inside H l z i x y)).over o

def data (a o H : ℕ) (l z : List ℕ) : Signed.Data :=
  (List.range (a + 2)).map fun i => (List.range o).map fun x =>
    (List.range o).map fun y => entry o H l z i x y

private theorem lookup {α : Type} {n i : ℕ} (hi : i < n) (f : ℕ → α) (a : α) :
    ((List.range n).map f).getD i a = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem data_entry (a o H : ℕ) (l z : List ℕ) (i : Fin (a+2)) (x y : Fin o) :
    (((data a o H l z).getD i []).getD x []).getD y (0,0,0) = entry o H l z i x y := by
  rw [data, lookup i.isLt, lookup x.isLt, lookup y.isLt]

section Effective
open Primrec

variable {α : Type} [Primcodable α] {a o H i x y e f : α → ℕ} {l z : α → List ℕ}

theorem orient_rec (he : Primrec e) (hf : Primrec f) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun s => orient (e s) (f s) (x s) (y s) :=
  Primrec.ite ((Primrec.eq.comp he hx).and (Primrec.eq.comp hf hy)) (const (1,0,0)) (const (0,0,0))

theorem edge_rec (hl : Primrec l) (hz : Primrec z) (hi : Primrec i) (hx : Primrec x)
    (hy : Primrec y) (he : Primrec e) :
    Primrec fun s => edge (l s) (z s) (i s) (x s) (y s) (e s) := by
  have hm : PrimrecRel fun (L : List ℕ) a => a ∈ L :=
    Primrec.eq.exists_mem_list.of_eq fun L a => by simp
  have hv := (list_getD 0).comp hl he
  have hn := nat_mod.comp (succ.comp he) (list_length.comp hl)
  exact Primrec.ite ((hm.comp hz he).and
    ((Primrec.eq.comp hv (const 0)).or (Primrec.eq.comp hv (succ.comp hi))))
    (Fraction.plus_rec.comp (orient_rec he hn hx hy) (orient_rec hn he hx hy)) (const (0,0,0))

theorem inside_rec (hH : Primrec H) (hl : Primrec l) (hz : Primrec z)
    (hi : Primrec i) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun s => inside (H s) (l s) (z s) (i s) (x s) (y s) := by
  have hn := list_length.comp hl
  have h : Primrec₂ fun s => edge (l s) (z s) (i s) (x s) (y s) :=
    edge_rec (hl.comp fst) (hz.comp fst) (hi.comp fst) (hx.comp fst) (hy.comp fst) snd
  exact Primrec.ite ((nat_lt.comp hx hn).and (nat_lt.comp hy hn))
    (Fraction.over_rec.comp (Fraction.sum_rec hn h) hH) (const (0,0,0))

theorem entry_rec (ho : Primrec o) (hH : Primrec H) (hl : Primrec l) (hz : Primrec z)
    (hi : Primrec i) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun s => entry (o s) (H s) (l s) (z s) (i s) (x s) (y s) :=
  Fraction.over_rec.comp (Fraction.plus_rec.comp
    (Primrec.ite (Primrec.eq.comp hx hy) (const (1,0,0)) (const (0,0,0)))
    (inside_rec hH hl hz hi hx hy)) ho

theorem data_rec (ha : Primrec a) (ho : Primrec o) (hH : Primrec H) (hl : Primrec l)
    (hz : Primrec z) : Primrec fun s => data (a s) (o s) (H s) (l s) (z s) := by
  refine list_map (g := fun s j => (List.range (o s)).map fun u =>
    (List.range (o s)).map fun w => entry (o s) (H s) (l s) (z s) j u w)
    (list_range.comp (nat_add.comp ha (const 2))) ?_
  refine (list_map (g := fun (p : α × ℕ) u => (List.range (o p.1)).map fun w =>
    entry (o p.1) (H p.1) (l p.1) (z p.1) p.2 u w) (list_range.comp (ho.comp fst)) ?_).to₂
  refine (list_map (g := fun (p : (α × ℕ) × ℕ) w =>
    entry (o p.1.1) (H p.1.1) (l p.1.1) (z p.1.1) p.1.2 p.2 w)
    (list_range.comp (ho.comp (fst.comp fst))) ?_).to₂
  have hp : Primrec fun p : ((α × ℕ) × ℕ) × ℕ => p.1.1.1 := fst.comp (fst.comp fst)
  exact entry_rec (ho.comp hp) (hH.comp hp) (hl.comp hp) (hz.comp hp)
    (snd.comp (fst.comp fst)) (snd.comp fst) snd

end Effective

end CapacityPositivity.Tabulate
end

/- Positivity.Center -/
section
/-!
# Removing the unperturbed channel

After the pencil is normalized, the displacement has the form
`(1 + U) b + z`. A trace-zero perturbation makes both cross terms
vanish. The remainder is evaluated on any solution of
`(1 + U) r = z`, so this step needs no separate inverse construction.
-/

noncomputable section
namespace CapacityPositivity.Coordinates

open Matrix CapacityPositivity.Bundle FilterVector
open scoped ComplexOrder Kronecker

variable {I O L : Type} [Fintype I] [Fintype O] [DecidableEq O] [Fintype L] [DecidableEq L]

def U (C : Coordinates I L) (s : ℝ) (D : I → Matrix O O ℂ) :=
  ∑ i, (left (D i) ⊗ₖ C.A s i + right (D i) ⊗ₖ C.B s i)

def z (C : Coordinates I L) (s : ℝ) (D : I → Matrix O O ℂ) :=
  ∑ i, tensor (D i) (C.v s i)

def base (C : Coordinates I L) (s : ℝ) (O : Type) [DecidableEq O] :=
  tensor (1 : Matrix O O ℂ) (C.total s)

def rhs (C : Coordinates I L) (s : ℝ) (R : I → Matrix O O ℂ) :=
  ∑ i, tensor (R i) (C.raw s i)

variable (C : Coordinates I L) {s : ℝ} (D : I → Matrix O O ℂ)

omit [Fintype O] in
theorem U_hermitian (hs : s ∈ Set.Ioo (0:ℝ) 1) (hd : ∀ i, (D i).IsHermitian) :
    (C.U s D).IsHermitian := by
  rw [IsHermitian, U, conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker,
    (C.A_psd hs i).1.eq, (C.B_psd hs i).1.eq, left, right,
    conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
    (hd i).eq, (hd i).transpose.eq]

theorem U_base (s : ℝ) :
    C.U s D *ᵥ C.base s O = ∑ i, tensor (D i) ((C.A s i + C.B s i) *ᵥ C.total s) := by
  simp only [U, base, Matrix.sum_mulVec, add_mulVec, left_pure, right_pure,
    Matrix.mul_one, Matrix.one_mul, pure_add_right]

theorem center (s : ℝ) :
    C.rhs s (fun i => 1 + D i) = (1 + C.U s D) *ᵥ C.base s O + C.z s D := by
  rw [rhs, add_mulVec, one_mulVec, C.U_base, z]
  simp only [pure_add, Finset.sum_add_distrib, v, pure_sub_right, Finset.sum_sub_distrib]
  rw [← pure_sum]
  unfold base total
  abel

private theorem orthogonal {M : Type} [Fintype M] (hd : ∀ i, (D i).trace = 0)
    (v : M → ℂ) (w : I → M → ℂ) :
    star (tensor (1 : Matrix O O ℂ) v) ⬝ᵥ (∑ i, tensor (D i) (w i)) = 0 := by
  rw [dotProduct_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [pure_dot, conjTranspose_one, Matrix.one_mul, hd, zero_mul]

private theorem centered_dot {M : Type} [Fintype M] [DecidableEq M] {R : Matrix M M ℂ}
    (hR : R.IsHermitian) (b z y : M → ℂ)
    (hu : star b ⬝ᵥ R *ᵥ b = 0) (hz : star b ⬝ᵥ z = 0)
    (he : (1 + R) *ᵥ y = (1 + R) *ᵥ b + z) :
    star ((1 + R) *ᵥ b + z) ⬝ᵥ y = star b ⬝ᵥ b + star z ⬝ᵥ (y - b) := by
  have hz' : star z ⬝ᵥ b = 0 := by rw [star_dotProduct, hz, star_zero]
  rw [star_add, add_dotProduct, star_mulVec, conjTranspose_add, conjTranspose_one, hR.eq,
    ← dotProduct_mulVec, he, dotProduct_add, hz, add_zero, add_mulVec, one_mulVec,
    dotProduct_add, hu, add_zero, dotProduct_sub, hz', sub_zero]

private theorem self_dot {M : Type} [Fintype M] (v : M → ℂ) :
    star v ⬝ᵥ v = ((length v ^ 2 : ℝ) : ℂ) := by
  rw [length_sq, Complex.ofReal_sum, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]

theorem remove_base (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hd : ∀ i, (D i).IsHermitian) (ht : ∀ i, (D i).trace = 0)
    (y : (O × O) × L × L → ℂ)
    (he : (1 + C.U s D) *ᵥ y = C.rhs s (fun i => 1 + D i)) :
    ∃ r, (1 + C.U s D) *ᵥ r = C.z s D ∧
      pair (C.rhs s (fun i => 1 + D i)) y =
        (Fintype.card O : ℝ) * length (C.total s) ^ 2 + pair (C.z s D) r := by
  rw [C.center] at he ⊢
  refine ⟨y - C.base s O, ?_, ?_⟩
  · rw [Matrix.mulVec_sub, he, add_sub_cancel_left]
  · have hu : star (C.base s O) ⬝ᵥ C.U s D *ᵥ C.base s O = 0 := by
      rw [C.U_base]
      exact orthogonal D ht _ _
    have hz : star (C.base s O) ⬝ᵥ C.z s D = 0 := orthogonal D ht _ _
    rw [pair, centered_dot (C.U_hermitian D hs hd) _ _ y hu hz he, Complex.add_re]
    congr 1
    rw [base, pure_dot, conjTranspose_one, Matrix.one_mul, Matrix.trace_one, self_dot,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]

end CapacityPositivity.Coordinates
end
end

/- Positivity.CyclePad -/
section
/-!
# A common output dimension for different cycles

Extend each perturbation by zero on unused vertices. Adding the identity
then supplies an identity block on those vertices. In the resolvent
equation the old rows and columns form a closed subsystem, and the
centered vector vanishes on its complement.
-/

noncomputable section
namespace CapacityPositivity.Cycle

open Matrix CapacityPositivity.Bundle FilterVector
open scoped ComplexOrder Kronecker
variable {n d : ℕ} (hd : n ≤ d)

/-- Top-left inclusion, zero on the remaining rows and columns. -/
def pad (_hd : n ≤ d) (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if hi : i.val < n then
    if hj : j.val < n then X ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0 else 0

@[simp] theorem pad_entry (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    pad hd X (i.castLE hd) (j.castLE hd) = X i j := by
  simp [pad]

theorem pad_trace (X : Matrix (Fin n) (Fin n) ℂ) : (pad hd X).trace = X.trace := by
  symm
  refine Fintype.sum_of_injective (Fin.castLE hd) (Fin.castLE_injective hd) _ _ ?_ ?_
  · intro j hj
    have h : ¬j.val < n := fun he => hj ⟨⟨j.val,he⟩,rfl⟩
    simp [Matrix.diag, pad, h]
  · intro i
    exact (pad_entry hd X i i).symm

theorem pad_hermitian (X : Matrix (Fin n) (Fin n) ℂ) (hx : X.IsHermitian) :
    (pad hd X).IsHermitian := by
  ext i j : 1
  by_cases hi : i.val < n <;> by_cases hj : j.val < n <;>
    simp [Matrix.conjTranspose_apply, pad, hi, hj, hx.apply]

private theorem two_blocks {I J : Type} [Fintype I] [Fintype J]
    {X : Matrix I I ℂ} {Y : Matrix J J ℂ} (hx : X.PosDef) (hy : Y.PosDef) :
    (Matrix.fromBlocks X 0 0 Y).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (hx.isHermitian.fromBlocks Matrix.conjTranspose_zero hy.isHermitian) fun v hv => ?_
  let u : I → ℂ := v ∘ Sum.inl
  let w : J → ℂ := v ∘ Sum.inr
  have he : star v ⬝ᵥ (Matrix.fromBlocks X 0 0 Y *ᵥ v) =
      star u ⬝ᵥ (X *ᵥ u) + star w ⬝ᵥ (Y *ᵥ w) := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, u, w]
  rw [he]
  by_cases hu : u = 0
  · have hw : w ≠ 0 := by
      intro h
      apply hv
      funext z
      cases z with
      | inl i => exact congrFun hu i
      | inr j => exact congrFun h j
    exact add_pos_of_nonneg_of_pos (hx.posSemidef.dotProduct_mulVec_nonneg u)
      (hy.dotProduct_mulVec_pos hw)
  · exact add_pos_of_pos_of_nonneg (hx.dotProduct_mulVec_pos hu)
      (hy.posSemidef.dotProduct_mulVec_nonneg w)

private def index (n : ℕ) (i : Fin d) : Fin n ⊕ Fin d :=
  if hi : i.val < n then Sum.inl ⟨i.val,hi⟩ else Sum.inr i

include hd in
private theorem index_injective : Function.Injective (index n (d := d)) := by
  have h : Function.LeftInverse (Sum.elim (Fin.castLE hd) id) (index n) := by
    intro i
    by_cases hi : i.val < n <;> simp [index, hi]
  exact h.injective

theorem pad_pos (X : Matrix (Fin n) (Fin n) ℂ) (hx : (1 + X).PosDef) :
    (1 + pad hd X).PosDef := by
  have he : 1 + pad hd X =
      (Matrix.fromBlocks (1 + X) 0 0 (1 : Matrix (Fin d) (Fin d) ℂ)).submatrix
        (index n) (index n) := by
    ext i j : 1
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · simp [index, pad, hi, hj, Matrix.one_apply, Fin.ext_iff]
    · have ne : i ≠ j := fun h => hj (h ▸ hi)
      simp [index, pad, hi, hj, ne]
    · have ne : i ≠ j := fun h => hi (h.symm ▸ hj)
      simp [index, pad, hi, hj, ne]
    · simp [index, pad, hi, hj]
  rw [he]
  exact (two_blocks hx Matrix.PosDef.one).submatrix (index_injective hd)

section Compression
variable {I M L : Type} [Fintype I] [Fintype M] [DecidableEq M] [Fintype L] [DecidableEq L]

private def includePos (p : (Fin n × Fin n) × M) : (Fin d × Fin d) × M :=
  ((p.1.1.castLE hd,p.1.2.castLE hd),p.2)

omit [Fintype M] [DecidableEq M] in
private theorem includePos_injective : Function.Injective (includePos (M := M) hd) := by
  rintro ⟨⟨i,j⟩,m⟩ ⟨⟨x,y⟩,t⟩
  simp [includePos]

def cut (r : (Fin d × Fin d) × M → ℂ) : (Fin n × Fin n) × M → ℂ :=
  fun p => r (includePos hd p)

omit [Fintype M] [DecidableEq M] in
private theorem cut_add (r t : (Fin d × Fin d) × M → ℂ) :
    cut hd (r+t) = cut hd r + cut hd t := rfl

omit [Fintype M] [DecidableEq M] in
private theorem cut_sum (r : I → (Fin d × Fin d) × M → ℂ) :
    cut hd (∑ i, r i) = ∑ i, cut hd (r i) := by
  funext p
  simp only [cut, Finset.sum_apply]

omit [Fintype M] [DecidableEq M] in
theorem cut_tensor (X : Matrix (Fin n) (Fin n) ℂ) (v : M → ℂ) :
    cut hd (tensor (pad hd X) v) = tensor X v := by
  funext p
  simp only [cut, includePos, tensor, flat, pad_entry]

omit [DecidableEq M] in
theorem cut_factor (X : Matrix (Fin n) (Fin n) ℂ) (A B : Matrix M M ℂ)
    (r : (Fin d × Fin d) × M → ℂ) :
    cut hd (((left (pad hd X) ⊗ₖ A) + (right (pad hd X) ⊗ₖ B)) *ᵥ r) =
      ((left X ⊗ₖ A) + (right X ⊗ₖ B)) *ᵥ cut hd r := by
  funext ⟨⟨i,j⟩,k⟩
  symm
  simp only [cut, mulVec, dotProduct]
  refine Fintype.sum_of_injective (includePos hd) (includePos_injective hd) _ _ ?_ ?_
  · rintro ⟨⟨x,y⟩,q⟩ h
    by_cases hx : x.val < n
    · have hy : ¬y.val < n := fun h' => h ⟨((⟨x.val,hx⟩,⟨y.val,h'⟩),q),rfl⟩
      have ne : j.castLE hd ≠ y := fun e => hy (e ▸ (show (j.castLE hd).val < n from j.isLt))
      simp [left, right, includePos, Matrix.kroneckerMap_apply, Matrix.one_apply, ne, pad, hy]
    · have ne : i.castLE hd ≠ x := fun e => hx (e ▸ (show (i.castLE hd).val < n from i.isLt))
      simp [left, right, includePos, Matrix.kroneckerMap_apply, Matrix.one_apply, ne, pad, hx]
  · rintro ⟨⟨x,y⟩,q⟩
    simp [left, right, includePos, Matrix.kroneckerMap_apply, Matrix.one_apply]

omit [DecidableEq M] in
theorem cut_pair (X : Matrix (Fin n) (Fin n) ℂ) (v : M → ℂ)
    (r : (Fin d × Fin d) × M → ℂ) :
    pair (tensor (pad hd X) v) r = pair (tensor X v) (cut hd r) := by
  unfold pair
  apply congrArg Complex.re
  symm
  refine Fintype.sum_of_injective (includePos hd) (includePos_injective hd) _ _ ?_ ?_
  · rintro ⟨⟨x,y⟩,q⟩ h
    by_cases hx : x.val < n
    · have hy : ¬y.val < n := fun h' => h ⟨((⟨x.val,hx⟩,⟨y.val,h'⟩),q),rfl⟩
      simp [tensor, flat, pad, hy]
    · simp [tensor, flat, pad, hx]
  · intro p
    simp only [Pi.star_apply, cut, tensor, flat, includePos, pad_entry]

omit [DecidableEq M] in
private theorem pair_sum (X : I → M → ℂ) (v : M → ℂ) :
    pair (∑ i, X i) v = ∑ i, pair (X i) v := by
  have he : star (∑ i, X i) = ∑ i, star (X i) := by
    funext p
    simp [Finset.sum_apply, star_sum]
  rw [pair, he, sum_dotProduct, Complex.re_sum]
  rfl

/-- Both left and right multiplication restrict to the original rows and
columns, even if the solution has other nonzero entries. -/
theorem cut_solution (D : I → Matrix (Fin n) (Fin n) ℂ) (A B : I → Matrix M M ℂ)
    (v : I → M → ℂ) (r : (Fin d × Fin d) × M → ℂ)
    (he : (1 + ∑ i, (left (pad hd (D i)) ⊗ₖ A i + right (pad hd (D i)) ⊗ₖ B i)) *ᵥ r =
      ∑ i, tensor (pad hd (D i)) (v i)) :
    (1 + ∑ i, (left (D i) ⊗ₖ A i + right (D i) ⊗ₖ B i)) *ᵥ cut hd r =
      (∑ i, tensor (D i) (v i)) ∧
    pair (∑ i, tensor (pad hd (D i)) (v i)) r = pair (∑ i, tensor (D i) (v i)) (cut hd r) := by
  constructor
  · rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec] at he ⊢
    have h := congrArg (cut hd) he
    simpa only [cut_add, cut_sum, cut_tensor, cut_factor] using h
  · rw [pair_sum, pair_sum]
    exact Finset.sum_congr rfl fun i _ => cut_pair hd (D i) (v i) r

/-- Restrict a solution from the common output space while preserving the
centered part of the normalized resolvent identity exactly. -/
theorem restrict_solution (C : Coordinates I L) (s : ℝ)
    (D : I → Matrix (Fin n) (Fin n) ℂ) (r : (Fin d × Fin d) × L × L → ℂ)
    (he : (1 + C.U s (fun i => pad hd (D i))) *ᵥ r = C.z s (fun i => pad hd (D i))) :
    ∃ u, (1 + C.U s D) *ᵥ u = C.z s D ∧
      pair (C.z s (fun i => pad hd (D i))) r = pair (C.z s D) u :=
  ⟨cut hd r, cut_solution hd D (C.A s) (C.B s) (C.v s) r he⟩

end Compression

end CapacityPositivity.Cycle
end
end

/- Positivity.TabulateMatrix -/
section
/-!
# Correctness of a tabulated cycle entry

The arithmetic on codes uses ordinary natural indices. On an actual
edge the successor is cyclic, so the two unit entries coincide with the
two oriented matrix units even for a two-vertex cycle.
-/

namespace CapacityPositivity.Tabulate

open Noncomputability
open scoped Matrix Fin.NatCast

private theorem plus_val (p q : Fraction) :
    ((p.plus q).rat : ℂ) = (p.rat : ℂ) + (q.rat : ℂ) := by
  have hr : (p.plus q).rat = p.rat + q.rat := by
    exact_mod_cast (show ((p.plus q).rat : ℝ) = (p.rat : ℝ) + q.rat from p.val_plus q)
  rw [hr, Rat.cast_add]

private theorem orient_val {n : ℕ} (e f x y : Fin n) :
    ((orient e f x y).rat : ℂ) = (Matrix.single e f (1 : ℂ)) x y := by
  rw [orient, Matrix.single_apply]
  simp only [Fin.val_inj]
  split <;> simp [Fraction.rat]

variable (l z : List ℕ) [NeZero l.length] (hn : 2 ≤ l.length)

include hn in
private theorem edge_val (i : ℕ) (x y e : Fin l.length) :
    ((edge l z i x y e).rat : ℂ) =
      if e.val ∈ z ∧ (l.get e = 0 ∨ l.get e = i + 1) then Cycle.adj e x y else 0 := by
  have hw : (e + 1).val = (e.val + 1) % l.length := by
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < l.length from hn)]
  have hg : l.getD e 0 = l.get e := by
    simp [List.getD_eq_getElem?_getD, e.isLt]
  rw [edge, hg, ← hw]
  split
  · rw [plus_val, orient_val, orient_val, Cycle.adj, Matrix.add_apply]
  · simp [Fraction.rat]

include hn in
private theorem sum_val (i : ℕ) (x y : Fin l.length) :
    ((Fraction.sum l.length (edge l z i x y)).rat : ℂ) =
      (∑ e ∈ edges l.length z with (l.get e = 0 ∨ l.get e = i + 1), Cycle.adj e) x y := by
  rw [Fraction.rat_sum, Rat.cast_sum, Matrix.sum_apply, edges, Finset.filter_filter,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun e _ => edge_val l z hn i x y e

include hn in
private theorem inside_val {o H : ℕ} (ho : l.length ≤ o) (hH : 0 < H) (i : ℕ) (x y : Fin o) :
    ((inside H l z i x y).rat : ℂ) =
      Cycle.pad ho ((H:ℝ)⁻¹ •
        ∑ e ∈ edges l.length z with (l.get e = 0 ∨ l.get e = i + 1), Cycle.adj e) x y := by
  rw [inside, Cycle.pad, Matrix.of_apply]
  by_cases hx : x.val < l.length
  · by_cases hy : y.val < l.length
    · rw [if_pos ⟨hx,hy⟩, dif_pos hx, dif_pos hy, Fraction.rat_over _ _ hH,
        Rat.cast_div, Rat.cast_natCast, Matrix.smul_apply, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]
      exact congrArg ((H:ℂ)⁻¹ * ·) (sum_val l z hn i ⟨x,hx⟩ ⟨y,hy⟩)
    · simp [hx, hy, Fraction.rat]
  · simp [hx, Fraction.rat]

include hn in
theorem matrix_entry {o H : ℕ} (ho : l.length ≤ o) (hH : 0 < H) (i : ℕ) (x y : Fin o) :
    ((entry o H l z i x y).rat : ℂ) =
      ((o:ℝ)⁻¹ • (1 + Cycle.pad ho ((H:ℝ)⁻¹ •
        ∑ e ∈ edges l.length z with (l.get e = 0 ∨ l.get e = i+1), Cycle.adj e))) x y := by
  have ho' : 0 < o := lt_of_lt_of_le (by omega) ho
  rw [entry, Fraction.rat_over _ _ ho', Rat.cast_div, Rat.cast_natCast, plus_val,
    inside_val l z hn ho hH i x y, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, div_eq_inv_mul, Matrix.add_apply, Matrix.one_apply]
  simp only [Fin.val_inj]
  split <;> simp [Fraction.rat]

end CapacityPositivity.Tabulate
end

/- Positivity.Tabulate -/
section
/-!
# Signed batch for one cycle

Each subset contributes one public flag. The coefficient includes the
output normalization, the inverse finite-difference step, and both signs.
The enumeration and all fractions are generated by primitive recursion.
-/

namespace CapacityPositivity.Tabulate

open Noncomputability
open scoped Matrix

def signs (c : Fraction) (r : ℕ) : Fraction :=
  Nat.rec (motive := fun _ => Fraction) c (fun _ p => p.flip) r

theorem signs_val (c : Fraction) (r : ℕ) :
    (signs c r).val = c.val * (-1) ^ r := by
  induction r with
  | zero => simp [signs]
  | succ n ih =>
    change (signs c n).flip.val = _
    rw [Fraction.val_flip, ih, pow_succ]
    ring

def coefficient (o H n k : ℕ) (c : Fraction) : Fraction :=
  signs (Fraction.scale (H ^ n) (signs (Fraction.scale o c) (n - 2))) (n - k)

theorem coefficient_val (o H n k : ℕ) (c : Fraction) :
    (coefficient o H n k c).val =
      c.val * o * (-1) ^ (n - 2) * (H:ℝ) ^ n * (-1) ^ (n - k) := by
  rw [coefficient, signs_val, Fraction.val_scale, signs_val, Fraction.val_scale, Nat.cast_pow]
  ring

def batch (a o H : ℕ) (l : List ℕ) (c : Fraction) : Signed.Batch :=
  (sets l.length).map fun z => (coefficient o H l.length z.length c, data a o H l z)

section Effective
open Primrec

theorem signs_rec : Primrec₂ signs :=
  (nat_rec' (h := fun (_ : Fraction × ℕ) (r : ℕ × Fraction) => r.2.flip)
    snd fst (Fraction.flip_rec.comp (snd.comp snd)).to₂).to₂

variable {α : Type} [Primcodable α] {a o H n k : α → ℕ} {l : α → List ℕ} {c : α → Fraction}

theorem coefficient_rec (ho : Primrec o) (hH : Primrec H) (hn : Primrec n)
    (hk : Primrec k) (hc : Primrec c) :
    Primrec fun s => coefficient (o s) (H s) (n s) (k s) (c s) :=
  signs_rec.comp (Fraction.scale_rec.comp (Words.natPow_rec.comp hH hn)
    (signs_rec.comp (Fraction.scale_rec.comp ho hc) (nat_sub.comp hn (const 2))))
    (nat_sub.comp hn hk)

theorem batch_rec (ha : Primrec a) (ho : Primrec o) (hH : Primrec H)
    (hl : Primrec l) (hc : Primrec c) :
    Primrec fun s => batch (a s) (o s) (H s) (l s) (c s) := by
  have hn := list_length.comp hl
  refine list_map (g := fun s (z : List ℕ) =>
    (coefficient (o s) (H s) (l s).length z.length (c s), data (a s) (o s) (H s) (l s) z))
    (sets_rec.comp hn) ?_
  exact ((coefficient_rec (ho.comp fst) (hH.comp fst) (hn.comp fst) (list_length.comp snd)
    (hc.comp fst)).pair (data_rec (ha.comp fst) (ho.comp fst) (hH.comp fst) (hl.comp fst) snd)).to₂

end Effective

variable (a o H : ℕ) (l : List ℕ) (c : Fraction)

theorem batch_length : (batch a o H l c).length = (sets l.length).length := List.length_map _

noncomputable def subset : Fin (batch a o H l c).length ≃ Finset (Fin l.length) :=
  (finCongr (batch_length a o H l c)).trans (subsetEquiv l.length)

def selection (u : Fin (batch a o H l c).length) : List ℕ :=
  (sets l.length).get (u.cast (batch_length a o H l c))

theorem selection_mem (u : Fin (batch a o H l c).length) :
    selection a o H l c u ∈ sets l.length := List.get_mem _ _

theorem subset_eq (u : Fin (batch a o H l c).length) :
    subset a o H l c u = edges l.length (selection a o H l c u) := rfl

theorem coeff_val (u : Fin (batch a o H l c).length) :
    (Signed.coeff (batch a o H l c) u).val =
      c.val * o * (-1) ^ (l.length - 2) * (H:ℝ) ^ l.length *
        (-1) ^ (l.length - (subset a o H l c u).card) := by
  rw [subset_eq, edges_card (selection_mem a o H l c u), ← coefficient_val]
  have hu : u.val < (sets l.length).length := (u.cast (batch_length a o H l c)).isLt
  simp [Signed.coeff, batch, List.getD_eq_getElem?_getD, hu, selection]
  rfl

theorem entry_val [NeZero l.length] (hn : 2 ≤ l.length) (ho : l.length ≤ o) (hH : 0 < H)
    (u : Fin (batch a o H l c).length) (i : Fin (a+2)) (x y : Fin o) :
    ((FlagCode.state ((batch a o H l c).map Prod.snd) u i x y).rat : ℂ) =
      ((o:ℝ)⁻¹ • (1 + Cycle.pad ho ((H:ℝ)⁻¹ •
        ∑ e ∈ subset a o H l c u with (l.get e = 0 ∨ l.get e = i.val + 1), Cycle.adj e))) x y := by
  have hu : u.val < (sets l.length).length := (u.cast (batch_length a o H l c)).isLt
  have ht : ((batch a o H l c).map Prod.snd).getD u [] = data a o H l (selection a o H l c u) := by
    simp [batch, List.getD_eq_getElem?_getD, hu, selection]
    rfl
  rw [FlagCode.state, ht, data_entry, subset_eq, matrix_entry _ _ hn ho hH]

end CapacityPositivity.Tabulate
end

/- Positivity.Packing -/
section
/-!
# Computing the complete list of signed preparations

Each term specifies a cycle, and the final list of two-edge tests
controls the squared norms of all ordinary letter displacements. The
same output dimension and rational step size work for the entire list.
-/

namespace CapacityPositivity.Readout

open Noncomputability CapacityPositivity.Cycle

def coefficient (p : Term) := p.1.times (Words.fraction 1 (divisor p.2))

def test (a : ℕ) (e : Words.Expr) (p : Term) :=
  Tabulate.batch a (width a e) (denom a e) (labels a p.2) (coefficient p)

def normTest (a : ℕ) (e : Words.Expr) (i : ℕ) :=
  Tabulate.batch a (width a e) (denom a e) [i+1,i+1] (0,fine (mass a e),3)

def batch (a : ℕ) (e : Words.Expr) : Signed.Batch :=
  e.flatMap (test a e) ++ (List.range a).flatMap (normTest a e)

theorem divisor_pos (p : Words.Atom) : 0 < divisor p := by
  cases p <;> simp [divisor]

theorem coefficient_val (p : Term) : (coefficient p).val = p.1.val / divisor p.2 := by
  rw [coefficient, RationalMatrix.val_times, Words.fraction_val _ _ (divisor_pos _),
    Nat.cast_one, mul_one_div]

section Computation
open Primrec

theorem factorial_rec : Primrec Nat.factorial := by
  let step := fun n r : ℕ => (n+1)*r
  have he : Primrec₂ step := nat_mul.comp (succ.comp fst) snd
  refine (nat_rec₁ 1 he).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change (n+1) * (Nat.rec 1 step n) = _
    rw [ih, Nat.factorial_succ]

theorem cost_rec : Primrec cost := by
  have two := nat_mul.comp (const 2) (Primrec.id (α := ℕ))
  exact nat_mul.comp (nat_mul.comp (nat_mul.comp
    (Words.natPow_rec.comp (const 2) .id) (const 2))
    (Words.natPow_rec.comp two (nat_sub.comp .id (const 1))))
    (Words.natPow_rec.comp two (const 2))

theorem budget_rec : Primrec budget :=
  nat_add.comp (nat_mul.comp factorial_rec (Words.natPow_rec.comp (const 2) .id))
    (nat_mul.comp (const 2) cost_rec)

private theorem sum_rec : Primrec (fun L : List ℕ => L.sum) := by
  refine (list_foldr (h := fun (_ : List ℕ) p => p.1 + p.2) Primrec.id (const 0)
    (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq ?_
  intro L
  induction L <;> simp_all

theorem safe_rec : Primrec₂ safe :=
  Primrec.ite (nat_le.comp snd fst) snd (const 0)

theorem word_rec : Primrec₂ word := by
  have h : Primrec fun z : ℕ × List ℕ => z.2.map (safe z.1) :=
    list_map (g := fun z i => safe z.1 i) snd (safe_rec.comp (fst.comp fst) snd).to₂
  exact list_cons.comp (succ.comp fst) (list_cons.comp (succ.comp fst) h)

theorem labels_rec : Primrec₂ labels := by
  let g := fun z : ℕ × Words.Atom => fun w : List ℕ => word z.1 w
  let f := fun z : ℕ × Words.Atom => fun p : ℕ × ℕ =>
    [z.1+1,safe z.1 p.1,z.1+1,safe z.1 p.2]
  have hg : Primrec₂ g := word_rec.comp (fst.comp fst) snd
  have hf : Primrec₂ f := list_cons.comp (succ.comp (fst.comp fst))
    (list_cons.comp (safe_rec.comp (fst.comp fst) (fst.comp snd))
      (list_cons.comp (succ.comp (fst.comp fst))
        (list_cons.comp (safe_rec.comp (fst.comp fst) (snd.comp snd)) (const []))))
  refine ((sumCasesOn (f := fun z : ℕ × Words.Atom => z.2) snd hg hf).of_eq
    (g := fun z : ℕ × Words.Atom => labels z.1 z.2) ?_).to₂
  rintro ⟨a,w|⟨i,j⟩⟩ <;> rfl

theorem divisor_rec : Primrec divisor := by
  refine (sumCasesOn (f := fun p : Words.Atom => p) .id (Primrec₂.const 2)
    (Primrec₂.const 8)).of_eq ?_
  rintro (w|⟨i,j⟩) <;> rfl

theorem magnitude_rec : Primrec magnitude := nat_add.comp fst (fst.comp snd)

theorem charge_rec : Primrec₂ charge :=
  nat_mul.comp (magnitude_rec.comp (fst.comp snd))
    (budget_rec.comp (list_length.comp (labels_rec.comp fst (snd.comp snd))))

theorem width_rec : Primrec₂ width := by
  have h : Primrec fun z : ℕ × Words.Expr => z.2.map fun p => (labels z.1 p.2).length :=
    list_map (g := fun z (p : Term) => (labels z.1 p.2).length) snd
      (list_length.comp (labels_rec.comp (fst.comp fst) (snd.comp snd))).to₂
  exact nat_add.comp (const 2) (sum_rec.comp h)

theorem mass_rec : Primrec₂ mass :=
  sum_rec.comp (list_map (g := fun z p => charge z.1 p) snd
    (charge_rec.comp (fst.comp fst) snd).to₂)

theorem fine_rec : Primrec fine :=
  nat_mul.comp (const 2) (succ.comp (nat_add.comp .id (nat_mul.comp (const 2000)
    (Words.natPow_rec.comp .id (const 2)))))

theorem denom_rec : Primrec₂ denom :=
  nat_mul.comp (nat_mul.comp (nat_mul.comp (const 10000) (succ.comp (width_rec.comp fst snd)))
    (const (budget 2+1))) (succ.comp (mass_rec.comp fst snd))

theorem coefficient_rec : Primrec coefficient :=
  Fraction.times_rec.comp fst (Words.fraction_rec.comp (const 1) (divisor_rec.comp snd))

theorem batch_rec : Primrec₂ batch := by
  let P := ℕ × Words.Expr
  have hw : Primrec fun z : P => width z.1 z.2 := width_rec.comp fst snd
  have hd : Primrec fun z : P => denom z.1 z.2 := denom_rec.comp fst snd
  have hm : Primrec fun z : P => mass z.1 z.2 := mass_rec.comp fst snd
  refine (list_append.comp
    (list_flatMap (g := fun (z : P) p => test z.1 z.2 p) snd ?_)
    (list_flatMap (g := fun (z : P) i => normTest z.1 z.2 i) (list_range.comp fst) ?_)).to₂
  · exact (Tabulate.batch_rec (fst.comp fst) (hw.comp fst) (hd.comp fst)
      (labels_rec.comp (fst.comp fst) (snd.comp snd)) (coefficient_rec.comp snd)).to₂
  · have hu : Primrec fun z : P × ℕ => [z.2+1,z.2+1] :=
      list_cons.comp (succ.comp snd) (list_cons.comp (succ.comp snd) (const []))
    exact (Tabulate.batch_rec (fst.comp fst) (hw.comp fst) (hd.comp fst) hu
      ((const 0).pair ((fine_rec.comp (hm.comp fst)).pair (const 3)))).to₂

end Computation
end CapacityPositivity.Readout
end

/- Positivity.CyclePrepareStates -/
section
/-!
# Density matrices for a labeled subset of cycle edges

A letter activates all edges bearing its label, as well as the edges
labeled zero. Unused output coordinates carry the unperturbed diagonal.
-/

noncomputable section
namespace CapacityPositivity.Cycle

open Nonadditivity Entropy
open scoped Matrix ComplexOrder MatrixOrder

variable {n o d : ℕ} [NeZero n] (hd : n ≤ o) (hn : 2 ≤ n)
  (label : Fin n → ℕ) (h : ℝ) (hh : |h| * n ≤ 1/2) (S : Finset (Fin n)) (i : Fin d)

def cycleD : Matrix (Fin n) (Fin n) ℂ :=
  h • ∑ e ∈ S with label e = 0 ∨ label e = i.val+1, adj e

include hd hn hh in
private theorem normalized_pd :
    ((1/(o:ℝ)) • (1 + pad hd (cycleD label h S i))).PosDef := by
  have ho : 0 < o := by omega
  exact (pad_pos hd _ (perturbation_pd hn h _ hh)).smul (by positivity)

def states : DensityMatrix (Fin o) where
  matrix := (1/(o:ℝ)) • (1 + pad hd (cycleD label h S i))
  positive := (normalized_pd hd hn label h hh S i).posSemidef
  normalized := by
    have ho : 0 < o := by omega
    rw [Matrix.trace_smul, Matrix.trace_add, pad_trace, cycleD, perturbation_trace hn, add_zero,
      Matrix.trace_one, Fintype.card_fin, Complex.real_smul, one_div, Complex.ofReal_inv,
      Complex.ofReal_natCast, inv_mul_cancel₀ (by exact_mod_cast ho.ne')]

theorem states_matrix : (states hd hn label h hh S i).matrix =
    (1/(o:ℝ)) • (1 + pad hd (h • ∑ e ∈ S with label e = 0 ∨ label e = i.val+1, adj e)) := rfl

theorem states_pd : (states hd hn label h hh S i).matrix.PosDef :=
  normalized_pd hd hn label h hh S i

theorem states_scaled : (Fintype.card (Fin o) : ℝ) • (states hd hn label h hh S i).matrix =
    1 + pad hd (cycleD label h S i) := by
  have ho : 0 < o := by omega
  rw [cycleD, Fintype.card_fin, states_matrix, smul_smul, one_div, mul_inv_cancel₀ (by positivity),one_smul]

end CapacityPositivity.Cycle
end
end

/- Positivity.SignedCode -/
section
/-!
# Computing the two signed comparison tables

The baseline is the same maximally mixed output for every input letter.
The other branches keep their input tables in the original order.
-/

namespace CapacityPositivity.Signed

open Noncomputability

def unitEntry (o x y : ℕ) : Fraction :=
  if x = y then (1,0,o-1) else (0,0,0)

def mixedTable (o : ℕ) : List (List Fraction) :=
  (List.range o).map fun x => (List.range o).map fun y => unitEntry o x y

def tables (d o : ℕ) (b : Batch) : FlagCode.Table :=
  ((List.range d).map fun _ => mixedTable o) :: b.map Prod.snd

def code (side : Bool) (w : Input) : MatrixCode :=
  FlagCode.code w.1 w.2.1 (w.2.2.length + 1) (weights side w.2.2) (tables w.1 w.2.1 w.2.2)

section
open Primrec

theorem coeff_rec : Primrec₂ coeff :=
  (fst.comp ((list_getD ((0,0,0),[])).comp fst snd)).to₂

theorem mass_rec (side : Bool) : Primrec₂ (mass side) := by
  cases side
  · exact Fraction.plus_rec.comp (const one)
      ((fst.comp (snd.comp coeff_rec)).pair ((const 0).pair (snd.comp (snd.comp coeff_rec))))
  · exact Fraction.plus_rec.comp (const one)
      ((fst.comp coeff_rec).pair ((const 0).pair (snd.comp (snd.comp coeff_rec))))

theorem subtotal_rec (side : Bool) : Primrec (subtotal side) :=
  Fraction.sum_rec list_length (mass_rec side)

theorem base_rec (side : Bool) : Primrec (base side) :=
  Fraction.plus_rec.comp (const one) (subtotal_rec (!side))

theorem total_rec : Primrec total :=
  Fraction.plus_rec.comp (base_rec true) (subtotal_rec true)

theorem inverse_rec : Primrec inverse :=
  (succ.comp (snd.comp snd)).pair ((const 0).pair
    (nat_sub.comp (nat_sub.comp fst (fst.comp snd)) (const 1)))

theorem weights_rec (side : Bool) : Primrec (weights side) := by
  have h := inverse_rec.comp total_rec
  exact list_cons.comp (Fraction.times_rec.comp (base_rec side) h)
    (list_map (g := fun b u => (mass side b u).times (inverse (total b)))
      (list_range.comp list_length) (Fraction.times_rec.comp (mass_rec side) (h.comp fst)).to₂)

theorem mixedTable_rec : Primrec mixedTable := by
  refine list_map (g := fun o x => (List.range o).map fun y => unitEntry o x y) list_range ?_
  refine (list_map (g := fun p y => unitEntry p.1 p.2 y) (list_range.comp fst) ?_).to₂
  exact Primrec.ite (Primrec.eq.comp (snd.comp fst) snd)
    ((const 1).pair ((const 0).pair (nat_sub.comp (fst.comp fst) (const 1)))) (const (0,0,0))

theorem tables_rec : Primrec fun w : Input => tables w.1 w.2.1 w.2.2 :=
  list_cons.comp
    (list_map (g := fun (w : Input) _ => mixedTable w.2.1) (list_range.comp fst)
      (mixedTable_rec.comp (fst.comp (snd.comp fst))).to₂)
    (list_map (g := fun (_ : Input) y => y.2) (snd.comp snd) (snd.comp snd).to₂)

theorem code_rec (side : Bool) : Primrec (code side) :=
  FlagCode.code_rec fst (fst.comp snd) (succ.comp (list_length.comp (snd.comp snd)))
    ((weights_rec side).comp (snd.comp snd)) tables_rec

theorem computable_code (side : Bool) : Computable (code side) :=
  (code_rec side).to_comp

end

private theorem lookup {α : Type} {n i : ℕ} (hi : i < n) (f : ℕ → α) (a : α) :
    ((List.range n).map f).getD i a = f i := by
  simp [List.getD_eq_getElem?_getD,hi]

theorem zero_entry {d o : ℕ} (b : Batch) (i : Fin d) (x y : Fin o) :
    FlagCode.state (tables d o b) 0 i x y = unitEntry o x y := by
  rw [FlagCode.state, tables]
  change ((((List.range d).map fun _ => mixedTable o).getD i []).getD x []).getD y _ = _
  rw [lookup i.isLt, mixedTable, lookup x.isLt, lookup y.isLt]

theorem succ_entry {d o : ℕ} (b : Batch) (u : Fin b.length) (i : Fin d) (x y : Fin o) :
    FlagCode.state (tables d o b) u.succ i x y =
      FlagCode.state (b.map Prod.snd) u i x y := rfl

end CapacityPositivity.Signed
end

/- Positivity.SignedPair -/
section
/-!
# Two classical-input channels for a signed batch

Every branch is a preparation channel. The two sides differ only in their
probability laws. In particular the flag numbering and the receiver size
are common to both sides.
-/

noncomputable section
namespace CapacityPositivity.Signed

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels
open scoped ComplexOrder

variable {d o : ℕ}

def mixed (ho : 0 < o) : DensityMatrix (Fin o) where
  matrix := (o : ℝ)⁻¹ • (1 : Matrix (Fin o) (Fin o) ℂ)
  positive := Matrix.PosSemidef.one.smul (by positivity)
  normalized := by
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast,inv_mul_cancel₀ (by exact_mod_cast ho.ne')]

theorem mixed_pd (ho : 0 < o) : (mixed ho).matrix.PosDef :=
  Matrix.PosDef.one.smul (by positivity : 0 < (o : ℝ)⁻¹)

theorem mixed_entry (ho : 0 < o) (x y : Fin o) :
    (mixed ho).matrix x y = ((unitEntry o x y).rat : ℂ) := by
  have hd : ((o-1 : ℕ) : ℚ) + 1 = o := by
    rw [← Nat.cast_one (R := ℚ),← Nat.cast_add,Nat.sub_add_cancel ho]
  by_cases h : x = y
  · subst y
    simp [mixed,Complex.real_smul,unitEntry,Fraction.rat,hd]
  · simp [mixed,unitEntry,Fraction.rat,h,Fin.val_inj]

abbrev Family (b : Batch) (d o : ℕ) :=
  Fin b.length → Fin d → DensityMatrix (Fin o)

def Reads (b : Batch) (S : Family b d o) : Prop :=
  ∀ u i x y, (S u i).matrix x y =
    ((FlagCode.state (b.map Prod.snd) u i x y).rat : ℂ)

def Positive (b : Batch) (S : Family b d o) : Prop :=
  ∀ u i, (S u i).matrix.PosDef

def states (ho : 0 < o) (b : Batch) (S : Family b d o) :
    Fin (b.length + 1) → Fin d → DensityMatrix (Fin o) :=
  Fin.cases (fun _ => mixed ho) S

theorem states_pd (ho : 0 < o) (b : Batch) (S : Family b d o) (hS : Positive b S)
    (u : Fin (b.length + 1)) (i : Fin d) : (states ho b S u i).matrix.PosDef := by
  cases u using Fin.cases
  · exact mixed_pd ho
  · exact hS _ _

variable (hd : 0 < d) (ho : 0 < o) (b : Batch) (S : Family b d o)

def side (z : Bool) : Channel :=
  FlagCode.physical hd ho (law z b) (states ho b S)

def pair : Pair where
  input := d
  output := (b.length + 1) * o
  leftEnv := (side hd ho b S true).env
  rightEnv := (side hd ho b S false).env
  input_pos := hd
  output_pos := Nat.mul_pos (Nat.succ_pos _) ho
  left := (side hd ho b S true).kraus
  right := (side hd ho b S false).kraus

theorem classicalInput : (pair hd ho b S).ClassicalInput :=
  fun i j hij => ⟨FlagCode.kills hd ho (law true b) (states ho b S) i j hij,
    FlagCode.kills hd ho (law false b) (states ho b S) i j hij⟩

theorem encodes (h : Reads b S) (z : Bool) :
    Encodes (code z (d,o,b)) (side hd ho b S z) := by
  refine FlagCode.encodes hd ho _ _ (weights z b) (tables d o b) (weights_val z b) ?_
  intro u i x y
  cases u using Fin.cases with
  | zero =>
    rw [Fin.val_zero,zero_entry]
    exact mixed_entry ho x y
  | succ u =>
    rw [succ_entry]
    exact h u i x y

theorem encodes_pair (h : Reads b S) :
    Encodes (code true (d,o,b)) (pair hd ho b S).first ∧
    Encodes (code false (d,o,b)) (pair hd ho b S).second :=
  ⟨encodes hd ho b S h true,encodes hd ho b S h false⟩

end CapacityPositivity.Signed
end
end


