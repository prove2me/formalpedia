-- Prove2me | Definitions.hex_01.hex_3d.Def_CB_23
-- name    : CB_23
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:57:13.316552+00:00
-- url     : https://prove2.me/theorems/013d268e-9296-5ee5-818b-489c98664691
-- title:
--   Coordinating Boundaries library, part 23
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.SMP.Poly`, `Solutions.SMP.Math`, `Stub:CoordBoundaries.Throughput.Smp.runSeq_polytime`, `Stub:CoordBoundaries.Throughput.Smp.runSeq_close` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_13.hex_55.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Length
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_53.hex_1d.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_PolyTimeLoops
import Definitions.hex_ea.hex_46.Def_CB_17

section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Smp
@[fun_prop] theorem sum_nat_poly {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List ℕ}
    (hf : ComputableInPolyTime f encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (f x).sum) encIn encNat :=
  (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.binary_sum).comp hf
abbrev encQ : List ℕ × ℕ × ℕ ↪ List Bool := encPair (encList encNat) (encPair encUnary encNat)
theorem pickTest_poly : ComputableInPolyTime
    (fun p : (List ℕ × ℕ × ℕ) × ℕ =>
      decide (p.1.2.2 * p.1.1.sum < 2 ^ p.1.2.1 * (p.1.1.take (p.2 + 1)).sum))
    (encPair encQ encUnary) encBool := by
  fun_prop
theorem pickIdx_poly : ComputableInPolyTime (fun q : List ℕ × ℕ × ℕ => pickIdx q.1 q.2.1 q.2.2)
    encQ encNat := by
  have hfind : ComputableInPolyTime
      (fun q : List ℕ × ℕ × ℕ => (List.range q.1.length).find?
        (fun i => decide (q.2.2 * q.1.sum < 2 ^ q.2.1 * (q.1.take (i + 1)).sum))) encQ
      (encOption encUnary) :=
    ComputableInPolyTime.findWithInput (by fun_prop) pickTest_poly
  have hg := ComputableInPolyTime.optionGetDWithInput hfind
    (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 0)
  unfold pickIdx
  exact (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.unary_to_binary).comp hg
theorem bitsVal_eq_ofBits (l : List Bool) : bitsVal l = ofBits l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [bitsVal, ofBits, List.foldr_cons] at ih ⊢
    rw [ih]
    cases c <;> simp [Nat.bit] <;> ring
section
variable {π : Type} (encP : π ↪ List Bool) (wt : π → List ℕ → List ℕ)
abbrev encX : π × (ℕ × ℕ) × List Bool ↪ List Bool :=
  encPair encP (encPair (encPair encUnary encUnary) encBits)
abbrev encSt : List ℕ × List Bool ↪ List Bool := encPair (encList encNat) encBits
def stepF (x : π × (ℕ × ℕ) × List Bool) (st : List ℕ × List Bool) : List ℕ × List Bool :=
  (st.1 ++ [pickIdx (wt x.1 st.1) x.2.1.1 (bitsVal (st.2.take x.2.1.1))], st.2.drop x.2.1.1)
theorem runSeq_eq_iter (x : π × (ℕ × ℕ) × List Bool) (T : ℕ) (hist : List ℕ) (cs : List Bool) :
    runSeq (wt x.1) x.2.1.1 T hist cs = ((stepF wt x)^[T] (hist, cs)).1 := by
  induction T generalizing hist cs with
  | zero => rfl
  | succ T ih => rw [Function.iterate_succ_apply]; exact ih _ _
theorem stepF_poly
    (hwt : ComputableInPolyTime (fun x : π × List ℕ => wt x.1 x.2) (encPair encP (encList encNat))
      (encList encNat)) :
    ComputableInPolyTime (fun p : (π × (ℕ × ℕ) × List Bool) × (List ℕ × List Bool) => stepF wt p.1 p.2)
      (encPair (encX encP) encSt) encSt := by
  have hw : ComputableInPolyTime (fun p : (π × (ℕ × ℕ) × List Bool) × (List ℕ × List Bool) =>
      wt p.1.1 p.2.1) (encPair (encX encP) encSt) (encList encNat) :=
    hwt.comp (ComputableInPolyTime.prod (by fun_prop) (by fun_prop))
  have hu : ComputableInPolyTime (fun p : (π × (ℕ × ℕ) × List Bool) × (List ℕ × List Bool) =>
      bitsVal (p.2.2.take p.1.2.1.1)) (encPair (encX encP) encSt) encNat := by
    simp only [bitsVal_eq_ofBits]
    exact (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.bitsToNat).comp (by fun_prop)
  have hp : ComputableInPolyTime (fun p : (π × (ℕ × ℕ) × List Bool) × (List ℕ × List Bool) =>
      pickIdx (wt p.1.1 p.2.1) p.1.2.1.1 (bitsVal (p.2.2.take p.1.2.1.1)))
      (encPair (encX encP) encSt) encNat :=
    pickIdx_poly.comp (hw.prod ((by fun_prop : ComputableInPolyTime
      (fun p : (π × (ℕ × ℕ) × List Bool) × (List ℕ × List Bool) => p.1.2.1.1) _ encUnary).prod hu))
  unfold stepF
  fun_prop
theorem pickIdx_le_length (w : List ℕ) (b u : ℕ) : pickIdx w b u ≤ w.length := by
  unfold pickIdx
  rcases hf : (List.range w.length).find?
      (fun i => decide (u * w.sum < 2 ^ b * (w.take (i + 1)).sum)) with _ | i
  · simp
  · have := (List.find?_range_eq_some.mp hf).2.1
    simp at this ⊢; omega
theorem encList_snoc_length (l : List ℕ) (a : ℕ) :
    (encList encNat (l ++ [a])).length = (encList encNat l).length + 2 * (encNat a).length + 1 := by
  show ((l ++ [a]).flatMap (frame ∘ encNat)).length = (l.flatMap (frame ∘ encNat)).length + _ + 1
  rw [List.flatMap_append, List.length_append]
  simp [length_frame]
  omega
theorem stepF_growth (x : π × (ℕ × ℕ) × List Bool) (st : List ℕ × List Bool) (L : ℕ)
    (hL : (wt x.1 st.1).length ≤ L) :
    (encSt (stepF wt x st)).length ≤ (encSt st).length + (4 * L + 4) := by
  unfold stepF
  simp only [encSt, length_encPair, encList_snoc_length]
  have h1 : (encNat (pickIdx (wt x.1 st.1) x.2.1.1 (bitsVal (st.2.take x.2.1.1)))).length ≤ L := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le.2 Nat.lt_two_pow_self).trans ((pickIdx_le_length _ _ _).trans hL)
  have h2 : (encBits (st.2.drop x.2.1.1)).length ≤ (encBits st.2).length := by
    simp [encBits]
  omega
end
theorem runSeq_polytime' {π : Type} (encP : π ↪ List Bool) (wt : π → List ℕ → List ℕ)
    (hwt : ComputableInPolyTime (fun x : π × List ℕ => wt x.1 x.2) (encPair encP (encList encNat))
      (encList encNat))
    (Lb : π → ℕ) (hLb : PolyBounded (fun p => (encP p).length) Lb)
    (hlen : ∀ p hist, (wt p hist).length ≤ Lb p) :
    ComputableInPolyTime (fun x : π × (ℕ × ℕ) × List Bool => runSeq (wt x.1) x.2.1.1 x.2.1.2 [] x.2.2)
      (encPair encP (encPair (encPair encUnary encUnary) encBits)) (encList encNat) := by
  have heq : (fun x : π × (ℕ × ℕ) × List Bool => runSeq (wt x.1) x.2.1.1 x.2.1.2 [] x.2.2) =
      fun x => ((stepF wt x)^[x.2.1.2] (([] : List ℕ), x.2.2)).1 := by
    funext x; exact runSeq_eq_iter wt x _ _ _
  rw [heq]
  obtain ⟨c, d, hcd⟩ := hLb.exists_le
  have hgrow : PolyBounded (fun x => (encX encP x).length) (fun x => 4 * Lb x.1 + 4) := by
    refine PolyBounded.of_forall_le (4 * c + 4) d fun x => ?_
    have h1 := hcd x.1
    have h2 : (encP x.1).length ≤ (encX encP x).length := length_le_encPair_left _ _ _
    have h3 : (encP x.1).length + 1 ≤ (encX encP x).length + 1 := by omega
    have h4 := Nat.pow_le_pow_left h3 d
    have h5 : 1 ≤ ((encX encP x).length + 1) ^ d := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hit := ComputableInPolyTime.iterateWithInput_of_bounded_growth
    (encIn := encX encP) (encState := encSt)
    (count := fun x : π × (ℕ × ℕ) × List Bool => x.2.1.2)
    (init := fun x : π × (ℕ × ℕ) × List Bool => (([] : List ℕ), x.2.2)) (step := stepF wt)
    (by fun_prop) (by fun_prop) (stepF_poly encP wt hwt)
    ⟨hgrow, fun x st => stepF_growth wt x st (Lb x.1) (hlen _ _)⟩
  exact (ComputableInPolyTime.fst _ _).comp hit
end CoordBoundaries.Throughput.Smp
end
section
open Classical
namespace CoordBoundaries.Throughput.Smp
theorem avgC_const (R : ℕ) (a : ℝ) : avgC R (fun _ => a) = a := by
  unfold avgC
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool]
theorem avgC_add (a c : ℕ) (f : List Bool → ℝ) :
    avgC (a + c) f = avgC a (fun x => avgC c (fun y => f (x ++ y))) := by
  unfold avgC
  have h : ∑ d : Fin (a + c) → Bool, f (List.ofFn d) =
      ∑ x : Fin a → Bool, ∑ y : Fin c → Bool, f (List.ofFn x ++ List.ofFn y) := by
    rw [← (Fin.appendEquiv a c).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [show (Fin.appendEquiv a c) (x, y) = Fin.append x y from rfl, List.ofFn_fin_append]
  rw [h, ← Finset.sum_div, div_div, pow_add, mul_comm]
theorem sum_range_two_mul (N : ℕ) (F : ℕ → ℝ) :
    ∑ u ∈ Finset.range (2 * N), F u =
      ∑ v ∈ Finset.range N, F (1 + 2 * v) + ∑ v ∈ Finset.range N, F (0 + 2 * v) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [zero_add]
    rw [show 2 * k + 1 = 1 + 2 * k by ring]
    ring
theorem bitsVal_cons (b : ℕ) (x : Fin b → Bool) (c : Bool) :
    bitsVal (List.ofFn (Fin.cons c x : Fin (b + 1) → Bool)) =
      (if c then 1 else 0) + 2 * bitsVal (List.ofFn x) := by
  simp [List.ofFn_succ, bitsVal]
theorem sum_bitsVal (b : ℕ) (F : ℕ → ℝ) :
    ∑ d : Fin b → Bool, F (bitsVal (List.ofFn d)) = ∑ u ∈ Finset.range (2 ^ b), F u := by
  induction b generalizing F with
  | zero => simp [bitsVal]
  | succ b ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (b + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    have hc : ∀ (x : Bool) (y : Fin b → Bool),
        bitsVal (List.ofFn ((Fin.consEquiv fun _ : Fin (b + 1) => Bool) (x, y))) =
          (if x then 1 else 0) + 2 * bitsVal (List.ofFn y) := fun x y => bitsVal_cons b y x
    simp only [hc, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
    have h1 := ih (fun v => F (1 + 2 * v))
    have h0 := ih (fun v => F (0 + 2 * v))
    rw [h1, h0, pow_succ, mul_comm, sum_range_two_mul]
def S (w : List ℕ) (k : ℕ) : ℕ := (w.take k).sum
theorem S_succ (w : List ℕ) (i : ℕ) : S w (i + 1) = S w i + w.getD i 0 := by
  unfold S
  rw [List.take_add_one, List.sum_append]
  congr 1
  rcases h : w[i]? with _ | a
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]
theorem S_zero (w : List ℕ) : S w 0 = 0 := by simp [S]
theorem S_mono (w : List ℕ) {i j : ℕ} (h : i ≤ j) : S w i ≤ S w j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [S_succ]; omega
theorem S_len (w : List ℕ) : S w w.length = w.sum := by simp [S]
theorem pick_spec (w : List ℕ) (b u : ℕ) (hW : 0 < w.sum) (hu : u < 2 ^ b) :
    pickIdx w b u < w.length ∧ 2 ^ b * S w (pickIdx w b u) ≤ u * w.sum ∧
      u * w.sum < 2 ^ b * S w (pickIdx w b u + 1) := by
  have hlen : 0 < w.length := by
    rcases w with _ | ⟨a, l⟩
    · simp at hW
    · simp
  have hlast : u * w.sum < 2 ^ b * S w (w.length - 1 + 1) := by
    rw [Nat.sub_add_cancel hlen, S_len]
    exact Nat.mul_lt_mul_of_pos_right hu hW
  unfold pickIdx
  rcases hf : (List.range w.length).find?
      (fun i => decide (u * w.sum < 2 ^ b * (w.take (i + 1)).sum)) with _ | i
  · rw [List.find?_range_eq_none] at hf
    have := hf (w.length - 1) (by omega)
    simp only [S] at hlast
    simp at this
    omega
  · obtain ⟨hpi, hi, hlt⟩ := List.find?_range_eq_some.mp hf
    simp only [Option.getD_some]
    simp only [decide_eq_true_eq] at hpi
    simp only [List.mem_range] at hi
    refine ⟨hi, ?_, hpi⟩
    rcases i with _ | i
    · simp [S_zero]
    · have := hlt i (by omega)
      simp at this
      exact this
theorem pick_eq_iff (w : List ℕ) (b u i : ℕ) (hW : 0 < w.sum) (hu : u < 2 ^ b) :
    pickIdx w b u = i ↔ (i < w.length ∧ 2 ^ b * S w i ≤ u * w.sum ∧ u * w.sum < 2 ^ b * S w (i + 1)) := by
  obtain ⟨h1, h2, h3⟩ := pick_spec w b u hW hu
  constructor
  · rintro rfl; exact ⟨h1, h2, h3⟩
  · rintro ⟨_, h5, h6⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := S_mono w (show pickIdx w b u + 1 ≤ i by omega)
      have := Nat.mul_le_mul_left (2 ^ b) this
      omega
    · have := S_mono w (show i + 1 ≤ pickIdx w b u by omega)
      have := Nat.mul_le_mul_left (2 ^ b) this
      omega
theorem card_lt (W X b : ℕ) (hW : 0 < W) (hX : X ≤ 2 ^ b * W) :
    (X : ℝ) / W ≤ ((Finset.range (2 ^ b)).filter (fun u => u * W < X)).card ∧
      (((Finset.range (2 ^ b)).filter (fun u => u * W < X)).card : ℝ) < X / W + 1 := by
  set K := (X + W - 1) / W with hK
  have key : ∀ u, u * W < X ↔ u < K := by
    intro u
    rw [hK, show u < (X + W - 1) / W ↔ u + 1 ≤ (X + W - 1) / W from Nat.lt_iff_add_one_le,
      Nat.le_div_iff_mul_le hW, Nat.add_mul, one_mul]
    omega
  have hset : (Finset.range (2 ^ b)).filter (fun u => u * W < X) = Finset.range K := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, key]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      have h1 := (key u).2 h
      exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 hX)
  rw [hset, Finset.card_range]
  have hKX : X ≤ K * W := by
    by_contra h
    exact (lt_irrefl K) ((key K).1 (by omega))
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  constructor
  · rw [div_le_iff₀ hWr]; exact_mod_cast hKX
  · rcases Nat.eq_zero_or_pos K with h0 | hpos
    · rw [h0]; push_cast; positivity
    · have h2 : (K - 1) * W < X := (key (K - 1)).2 (by omega)
      have h3 : K * W < X + W := by
        have : K * W = (K - 1) * W + W := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
        omega
      have h4 : (K : ℝ) * W < X + W := by exact_mod_cast h3
      rw [div_add_one hWr.ne', lt_div_iff₀ hWr]
      exact h4
theorem S_le (w : List ℕ) (k : ℕ) : S w k ≤ w.sum := by
  have h := S_mono w (Nat.le_add_right k w.length)
  have : S w (k + w.length) = w.sum := by
    unfold S; rw [List.take_of_length_le (by omega)]
  omega
theorem count_close (w : List ℕ) (b i : ℕ) (hW : 0 < w.sum) (hi : i < w.length) :
    |(((Finset.range (2 ^ b)).filter (fun u => pickIdx w b u = i)).card : ℝ) / 2 ^ b -
        (w.getD i 0 : ℝ) / w.sum| ≤ 1 / 2 ^ b := by
  set W := w.sum
  set D : ℕ → Finset ℕ := fun X => (Finset.range (2 ^ b)).filter (fun u => u * W < X) with hD
  have hset : (Finset.range (2 ^ b)).filter (fun u => pickIdx w b u = i) =
      D (2 ^ b * S w (i + 1)) \ D (2 ^ b * S w i) := by
    ext u
    simp only [hD, Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, not_and, not_lt]
    constructor
    · rintro ⟨hu, hp⟩
      obtain ⟨_, h2, h3⟩ := (pick_eq_iff w b u i hW hu).1 hp
      exact ⟨⟨hu, h3⟩, fun _ => h2⟩
    · rintro ⟨⟨hu, h3⟩, h2⟩
      exact ⟨hu, (pick_eq_iff w b u i hW hu).2 ⟨hi, h2 hu, h3⟩⟩
  have hsub : D (2 ^ b * S w i) ⊆ D (2 ^ b * S w (i + 1)) := by
    intro u
    simp only [hD, Finset.mem_filter, Finset.mem_range]
    rintro ⟨hu, h⟩
    refine ⟨hu, lt_of_lt_of_le h (Nat.mul_le_mul_left _ (S_mono w (Nat.le_succ i)))⟩
  rw [hset, Finset.card_sdiff_of_subset hsub]
  rw [Nat.cast_sub (Finset.card_le_card hsub)]
  have hb1 := card_lt W (2 ^ b * S w (i + 1)) b hW (Nat.mul_le_mul_left _ (S_le w _))
  have hb0 := card_lt W (2 ^ b * S w i) b hW (Nat.mul_le_mul_left _ (S_le w _))
  simp only [hD] at *
  have hs : (S w (i + 1) : ℝ) = S w i + w.getD i 0 := by exact_mod_cast S_succ w i
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hN : (0 : ℝ) < 2 ^ b := by positivity
  push_cast at hb1 hb0
  rw [hs] at hb1
  have e1 : (2 ^ b * ((S w i : ℝ) + w.getD i 0)) / W = 2 ^ b * S w i / W + 2 ^ b * (w.getD i 0 / W) := by
    field_simp
  rw [e1] at hb1
  generalize (({u ∈ Finset.range (2 ^ b) | u * W < 2 ^ b * S w (i + 1)}.card : ℕ) : ℝ) = A at *
  generalize (({u ∈ Finset.range (2 ^ b) | u * W < 2 ^ b * S w i}.card : ℕ) : ℝ) = B at *
  generalize (2 : ℝ) ^ b * S w i / W = x at *
  generalize ((w.getD i 0 : ℕ) : ℝ) / W = y at *
  have e2 : (A - B) / 2 ^ b - y = ((A - B) - 2 ^ b * y) / 2 ^ b := by field_simp
  rw [e2, abs_div, abs_of_pos hN]
  apply div_le_div_of_nonneg_right _ hN.le
  rw [abs_le]
  constructor <;> linarith [hb1.1, hb1.2, hb0.1, hb0.2]
theorem step_close (w : List ℕ) (b : ℕ) (g : ℕ → ℝ) (M : ℝ) (hW : 0 < w.sum)
    (hg : ∀ i, |g i| ≤ M) :
    |(∑ u ∈ Finset.range (2 ^ b), g (pickIdx w b u)) / 2 ^ b -
        ∑ i ∈ Finset.range w.length, (w.getD i 0 : ℝ) / w.sum * g i| ≤ w.length * M / 2 ^ b := by
  have hmap : ∀ u ∈ Finset.range (2 ^ b), pickIdx w b u ∈ Finset.range w.length := by
    intro u hu
    exact Finset.mem_range.2 (pick_spec w b u hW (Finset.mem_range.1 hu)).1
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hin : ∀ i ∈ Finset.range w.length,
      ∑ u ∈ (Finset.range (2 ^ b)).filter (fun u => pickIdx w b u = i), g (pickIdx w b u) =
        (((Finset.range (2 ^ b)).filter (fun u => pickIdx w b u = i)).card : ℝ) * g i := by
    intro i _
    rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.1 hu).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [Finset.sum_congr rfl hin, Finset.sum_div, ← Finset.sum_sub_distrib]
  have hN : (0 : ℝ) < 2 ^ b := by positivity
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hg 0)
  calc _ ≤ ∑ i ∈ Finset.range w.length, |(((Finset.range (2 ^ b)).filter
          (fun u => pickIdx w b u = i)).card : ℝ) * g i / 2 ^ b - (w.getD i 0 : ℝ) / w.sum * g i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range w.length, 1 / 2 ^ b * M := by
        apply Finset.sum_le_sum
        intro i hi
        rw [show (((Finset.range (2 ^ b)).filter (fun u => pickIdx w b u = i)).card : ℝ) * g i / 2 ^ b -
            (w.getD i 0 : ℝ) / w.sum * g i = ((((Finset.range (2 ^ b)).filter
              (fun u => pickIdx w b u = i)).card : ℝ) / 2 ^ b - (w.getD i 0 : ℝ) / w.sum) * g i by ring,
          abs_mul]
        exact mul_le_mul (count_close w b i hW (Finset.mem_range.1 hi)) (hg i) (abs_nonneg _)
          (by positivity)
    _ = w.length * M / 2 ^ b := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
theorem sum_getD (w : List ℕ) : ∑ i ∈ Finset.range w.length, (w.getD i 0 : ℝ) = w.sum := by
  induction w with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.sum_cons]
    push_cast; ring
theorem idealSeq_abs (wt : List ℕ → List ℕ) (h : List ℕ → ℝ) (M : ℝ)
    (hW : ∀ hist, 0 < (wt hist).sum) (hM : ∀ l, |h l| ≤ M) :
    ∀ T hist, |idealSeq wt h T hist| ≤ M := by
  intro T
  induction T with
  | zero => intro hist; exact hM hist
  | succ T ih =>
    intro hist
    simp only [idealSeq]
    have hWr : (0 : ℝ) < (wt hist).sum := by exact_mod_cast hW hist
    calc _ ≤ ∑ i ∈ Finset.range (wt hist).length,
          |((wt hist).getD i 0 : ℝ) / ((wt hist).sum : ℝ) * idealSeq wt h T (hist ++ [i])| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (wt hist).length, ((wt hist).getD i 0 : ℝ) / ((wt hist).sum : ℝ) * M := by
          apply Finset.sum_le_sum; intro i _
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (ih _) (by positivity)
      _ = M := by
          rw [← Finset.sum_mul, ← Finset.sum_div, sum_getD, div_self hWr.ne', one_mul]
theorem runSeq_close' (wt : List ℕ → List ℕ) (h : List ℕ → ℝ) (M : ℝ) (L b T R : ℕ)
    (hist0 : List ℕ) (hW : ∀ hist, 0 < (wt hist).sum ∧ (wt hist).length ≤ L)
    (hM : ∀ l, |h l| ≤ M) (hR : T * b ≤ R) :
    |avgC R (fun cs => h (runSeq wt b T hist0 cs)) - idealSeq wt h T hist0| ≤
      T * L * M / 2 ^ b := by
  induction T generalizing hist0 R with
  | zero =>
    simp only [runSeq, idealSeq, avgC_const, sub_self, abs_zero]
    simp
  | succ T ih =>
    obtain ⟨R', rfl⟩ : ∃ R', R = b + R' := ⟨R - b, by rw [Nat.succ_mul] at hR; omega⟩
    have hR' : T * b ≤ R' := by rw [Nat.succ_mul] at hR; omega
    set w := wt hist0
    set ψ : ℕ → ℝ := fun u => avgC R' (fun y => h (runSeq wt b T (hist0 ++ [pickIdx w b u]) y))
    set χ : ℕ → ℝ := fun i => idealSeq wt h T (hist0 ++ [i])
    have hA : avgC (b + R') (fun cs => h (runSeq wt b (T + 1) hist0 cs)) =
        (∑ u ∈ Finset.range (2 ^ b), ψ u) / 2 ^ b := by
      rw [avgC_add]
      unfold avgC
      rw [← sum_bitsVal b ψ]
      congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [ψ, runSeq]
      congr 1
      refine Finset.sum_congr rfl fun d1 _ => ?_
      have ht : List.take b (List.ofFn d ++ List.ofFn d1) = List.ofFn d := by simp
      have hd : List.drop b (List.ofFn d ++ List.ofFn d1) = List.ofFn d1 := by simp
      rw [ht, hd]
    have hN : (0 : ℝ) < 2 ^ b := by positivity
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM [])
    have h1 : |(∑ u ∈ Finset.range (2 ^ b), ψ u) / 2 ^ b -
        (∑ u ∈ Finset.range (2 ^ b), χ (pickIdx w b u)) / 2 ^ b| ≤ T * L * M / 2 ^ b := by
      rw [← sub_div, abs_div, abs_of_pos hN, ← Finset.sum_sub_distrib]
      apply div_le_div_of_nonneg_right _ hN.le
      calc _ ≤ ∑ u ∈ Finset.range (2 ^ b), |ψ u - χ (pickIdx w b u)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ Finset.range (2 ^ b), T * L * M / 2 ^ b :=
            Finset.sum_le_sum fun u _ => ih R' (hist0 ++ [pickIdx w b u]) hR'
        _ = T * L * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp; push_cast; ring
    have h2 := step_close w b χ M (hW hist0).1 (fun i => idealSeq_abs wt h M (fun hh => (hW hh).1) hM T _)
    have h3 : (w.length : ℝ) * M / 2 ^ b ≤ L * M / 2 ^ b := by
      apply div_le_div_of_nonneg_right _ hN.le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hW hist0).2) hM0
    rw [hA]
    have hI : idealSeq wt h (T + 1) hist0 =
        ∑ i ∈ Finset.range w.length, (w.getD i 0 : ℝ) / w.sum * χ i := rfl
    rw [hI]
    calc _ ≤ |(∑ u ∈ Finset.range (2 ^ b), ψ u) / 2 ^ b -
          (∑ u ∈ Finset.range (2 ^ b), χ (pickIdx w b u)) / 2 ^ b| +
          |(∑ u ∈ Finset.range (2 ^ b), χ (pickIdx w b u)) / 2 ^ b -
            ∑ i ∈ Finset.range w.length, (w.getD i 0 : ℝ) / w.sum * χ i| := abs_sub_le _ _ _
      _ ≤ T * L * M / 2 ^ b + L * M / 2 ^ b := add_le_add h1 (h2.trans h3)
      _ = ((T + 1 : ℕ) : ℝ) * L * M / 2 ^ b := by push_cast; ring
theorem pick_lt (w : List ℕ) (b u : ℕ) (hW : 0 < w.sum) : pickIdx w b u < w.length := by
  have hlen : 0 < w.length := by
    rcases w with _ | ⟨a, l⟩
    · simp at hW
    · simp
  unfold pickIdx
  rcases hf : (List.range w.length).find?
      (fun i => decide (u * w.sum < 2 ^ b * (w.take (i + 1)).sum)) with _ | i
  · simpa using hlen
  · simpa using (List.find?_range_eq_some.mp hf).2.1
theorem runSeq_spec' (wt : List ℕ → List ℕ) (b T : ℕ) (hist0 : List ℕ) (cs : List Bool) :
    ∃ l : List ℕ, runSeq wt b T hist0 cs = hist0 ++ l ∧ l.length = T ∧
      ∀ i (hi : i < l.length), 0 < (wt (hist0 ++ l.take i)).sum →
        l[i] < (wt (hist0 ++ l.take i)).length := by
  induction T generalizing hist0 cs with
  | zero => exact ⟨[], by simp [runSeq], rfl, fun i hi => by simp at hi⟩
  | succ T ih =>
    obtain ⟨l', h1, h2, h3⟩ := ih (hist0 ++ [pickIdx (wt hist0) b (bitsVal (cs.take b))]) (cs.drop b)
    refine ⟨pickIdx (wt hist0) b (bitsVal (cs.take b)) :: l', ?_, by simp [h2], ?_⟩
    · simp only [runSeq, h1, List.append_assoc, List.singleton_append]
    · intro i hi hpos
      rcases i with _ | i
      · simp only [List.take_zero, List.append_nil] at hpos ⊢
        exact pick_lt _ _ _ hpos
      · simp only [List.take_succ_cons, List.getElem_cons_succ] at hpos ⊢
        have := h3 i (by simp at hi; omega)
        simp only [List.append_assoc, List.singleton_append] at this
        exact this hpos
end CoordBoundaries.Throughput.Smp
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Smp
theorem runSeq_polytime {π : Type} (encP : π ↪ List Bool) (wt : π → List ℕ → List ℕ)
    (hwt : ComputableInPolyTime (fun x : π × List ℕ => wt x.1 x.2) (encPair encP (encList encNat))
      (encList encNat))
    (Lb : π → ℕ) (hLb : PolyBounded (fun p => (encP p).length) Lb)
    (hlen : ∀ p hist, (wt p hist).length ≤ Lb p) :
    ComputableInPolyTime (fun x : π × (ℕ × ℕ) × List Bool => runSeq (wt x.1) x.2.1.1 x.2.1.2 [] x.2.2)
      (encPair encP (encPair (encPair encUnary encUnary) encBits)) (encList encNat) := by
  first
  | exact @CoordBoundaries.Throughput.Smp.runSeq_polytime'
  | exact CoordBoundaries.Throughput.Smp.runSeq_polytime'
  | (apply CoordBoundaries.Throughput.Smp.runSeq_polytime' <;> assumption)
end CoordBoundaries.Throughput.Smp
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Smp
theorem runSeq_close (wt : List ℕ → List ℕ) (h : List ℕ → ℝ) (M : ℝ) (L b T R : ℕ)
    (hist0 : List ℕ) (hW : ∀ hist, 0 < (wt hist).sum ∧ (wt hist).length ≤ L)
    (hM : ∀ l, |h l| ≤ M) (hR : T * b ≤ R) :
    |avgC R (fun cs => h (runSeq wt b T hist0 cs)) - idealSeq wt h T hist0| ≤
      T * L * M / 2 ^ b := by
  first
  | exact @CoordBoundaries.Throughput.Smp.runSeq_close'
  | exact CoordBoundaries.Throughput.Smp.runSeq_close'
  | (apply CoordBoundaries.Throughput.Smp.runSeq_close' <;> assumption)
end CoordBoundaries.Throughput.Smp
end


