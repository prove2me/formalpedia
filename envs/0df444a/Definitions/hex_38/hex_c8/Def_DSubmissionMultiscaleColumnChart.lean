-- Prove2me | Definitions.hex_38.hex_c8.Def_DSubmissionMultiscaleColumnChart
-- name    : DSubmissionMultiscaleColumnChart
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T06:32:12.493288+00:00
-- url     : https://prove2.me/theorems/38c86fa9-d3f8-59aa-899c-a3dd2226e5a9
-- title:
--   D module Submission.Multiscale.ColumnChart
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_3b.hex_d6.Def_DSubmissionAdaptiveNativeChargedBundleSemantics

set_option autoImplicit false

/-! # Signed charts from one map per packed column

A physical address of `f` packed columns of `n` bits is a word of `f*n` bits,
column `c` occupying bits `c*n, …, c*n+n-1`. A permutation `e` of one column's
words together with a sign function `s` on column words defines a signed chart.
It applies `e` in every column, and its sign is the sum of the column signs.
`AdaptiveSignedRoutingRAM.liftColumns` materializes it from the one-column table. -/

namespace Multiscale.ColumnChart
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open AdaptiveDFT.ChargedBundleSemantics (Chart code wordAt)
noncomputable section

variable {f n : ℕ}

/-- Columns of a packed word. -/
def cols (f n : ℕ) : Bits (f*n) ≃ (Fin f → Bits n) where
  toFun x c i := x (finProdFinEquiv (c, i))
  invFun y k := y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv x := by
    funext k
    change x (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)) = x k
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv y := by funext c i; simp

/-- Apply a column map in every column. -/
def lift (e : Bits n → Bits n) (x : Bits (f*n)) : Bits (f*n) :=
  (cols f n).symm fun c => e (cols f n x c)

/-- Total sign. -/
def signOf (s : Bits n → F) (x : Bits (f*n)) : F := ∑ c, s (cols f n x c)

/-- The one-column table used by `liftColumns`. -/
def digits (e : Bits n ≃ Bits n) (s : Bits n → F) : Tape (ℕ × ℕ) :=
  Tape.tab (2^n) fun w =>
    let x := (bits n).atFin ⟨w % 2^n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
    ((bits n).loc (e x), (s x).val)

/-- Column decomposition of a packed address. -/
theorem loc_cols_sum (y : Bits (f*n)) :
    (bits (f*n)).loc y = ∑ c : Fin f, (bits n).loc (cols f n y c) * 2^(n*c.val) := by
  rw [bits_loc]
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun p : Fin f × Fin n => (y (finProdFinEquiv p)).val * 2^(finProdFinEquiv p).val) _
    (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [bits_loc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finProdFinEquiv_apply_val, pow_add, mul_assoc]
  rfl

/-- One column of a packed address. -/
theorem loc_cols (x : Bits (f*n)) (c : Fin f) :
    (bits n).loc (cols f n x c) = (bits (f*n)).loc x / 2^(n*c.val) % 2^n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < n
  · simp only [hj, decide_true, Bool.true_and]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have h1 := bits_div n (cols f n x c) ⟨j, hj⟩
    have h2 := bits_div (f*n) x (finProdFinEquiv (c, ⟨j, hj⟩))
    rw [finProdFinEquiv_apply_val] at h2
    simp only at h1 h2
    rw [h1, h2]
    rfl
  · simp only [hj, decide_false, Bool.false_and]
    apply Nat.testBit_eq_false_of_lt
    have hb : (bits n).loc (cols f n x c) < 2^n := (bits n).bd _
    exact hb.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem val_sum {ι : Type*} (t : Finset ι) (a : ι → F) :
    (∑ c ∈ t, a c).val = (∑ c ∈ t, (a c).val) % 2 := by
  rw [← ZMod.val_natCast, Nat.cast_sum]
  simp only [ZMod.natCast_val, ZMod.cast_id', id]

/-- Column word of a number. -/
def colWord (n i c : ℕ) : ℕ := i / 2^(n*c) % 2^n

/-- Image address of one column word. -/
def colImage (e : Bits n ≃ Bits n) (w : ℕ) : ℕ :=
  (bits n).loc (e ((bits n).atFin ⟨w % 2^n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩))

/-- Sign bit of one column word. -/
def colSign (s : Bits n → F) (w : ℕ) : ℕ :=
  (s ((bits n).atFin ⟨w % 2^n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩)).val

/-- Numeric form of the chart entries. -/
def entryNat (e : Bits n ≃ Bits n) (s : Bits n → F) (f i : ℕ) : ℕ × ℕ :=
  (∑ c ∈ range f, colImage e (colWord n i c) * 2^(n*c), (∑ c ∈ range f, colSign s (colWord n i c)) % 2)

theorem atFin_loc {k : ℕ} (x : Bits k) (h : (bits k).loc x < 2^k) :
    (bits k).atFin ⟨(bits k).loc x, h⟩ = x :=
  (bits k).inj (Layout.loc_atFin _ _)

theorem cols_atFin (i : ℕ) (hi : i < 2^(f*n)) (c : Fin f) :
    cols f n ((bits (f*n)).atFin ⟨i % 2^(f*n), Nat.mod_lt _ (Nat.two_pow_pos _)⟩) c =
      (bits n).atFin ⟨colWord n i c % 2^n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ := by
  apply (bits n).inj
  rw [loc_cols, Layout.loc_atFin, Layout.loc_atFin]
  simp only [colWord, Nat.mod_eq_of_lt hi, Nat.mod_mod]

theorem entry_eq (e : Bits n ≃ Bits n) (s : Bits n → F) (i : ℕ) (hi : i < 2^(f*n)) :
    (let x := (bits (f*n)).atFin ⟨i % 2^(f*n), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
     ((bits (f*n)).loc (lift e x), (signOf s x).val)) = entryNat e s f i := by
  simp only [entryNat]
  congr 1
  · rw [loc_cols_sum, ← Fin.sum_univ_eq_sum_range (fun c => colImage e (colWord n i c) * 2^(n*c))]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [lift, Equiv.apply_symm_apply, cols_atFin i hi c, colImage]
  · rw [signOf, val_sum, ← Fin.sum_univ_eq_sum_range (fun c => colSign s (colWord n i c))]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [cols_atFin i hi c, colSign]

theorem digits_len (e : Bits n ≃ Bits n) (s : Bits n → F) : (digits e s).len = 2^n := rfl

theorem digits_look (e : Bits n ≃ Bits n) (s : Bits n → F) (w : ℕ) (hw : w < 2^n) :
    (digits e s).look w (0, 0) = (colImage e w, colSign s w) := by
  rw [digits, Tape.look_tab, if_pos hw]
  rfl

theorem col_mod (i c f : ℕ) (hc : c < f) : colWord n (i % 2^(n*f)) c = colWord n i c := by
  unfold colWord
  have h : 2^(n*f) = 2^(n*c) * 2^(n*(f-c)) := by
    rw [← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hc.le]
  rw [h, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact pow_dvd_pow 2 (Nat.le_mul_of_pos_right n (by omega))

theorem liftColumns_look (e : Bits n ≃ Bits n) (s : Bits n → F) (f i : ℕ) (hi : i < 2^(n*f)) :
    (AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns (digits e s) f).look i (0, 0) =
      entryNat e s f i := by
  induction f generalizing i with
  | zero =>
    simp only [AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns, Tape.look_tab, entryNat, range_zero,
      sum_empty]
    split_ifs <;> rfl
  | succ f ih =>
    have hP : (AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns (digits e s) f).len = 2^(n*f) := by
      rw [AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns_len, digits_len, pow_mul]
    have hpos : 0 < 2^(n*f) := Nat.two_pow_pos _
    have hi' : i < 2^(n + n*f) := by rwa [Nat.mul_succ, add_comm] at hi
    have hlt : i < (digits e s).len * 2^(n*f) := by
      rw [digits_len, ← pow_add]; exact hi'
    have hdiv : i / 2^(n*f) < 2^n := by
      rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add]; exact hi'
    rw [AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns, Tape.look_tab, hP, if_pos hlt]
    simp only [AdaptiveDFT.AdaptiveSignedRoutingRAM.liftSpec, hP]
    rw [digits_look e s _ hdiv, ih _ (Nat.mod_lt _ hpos)]
    have hcol : colWord n i f = i / 2^(n*f) := Nat.mod_eq_of_lt hdiv
    have hsum1 : ∑ c ∈ range f, colImage e (colWord n (i % 2^(n*f)) c) * 2^(n*c) =
        ∑ c ∈ range f, colImage e (colWord n i c) * 2^(n*c) :=
      Finset.sum_congr rfl fun c hc => by rw [col_mod i c f (Finset.mem_range.mp hc)]
    have hsum2 : ∑ c ∈ range f, colSign s (colWord n (i % 2^(n*f)) c) =
        ∑ c ∈ range f, colSign s (colWord n i c) :=
      Finset.sum_congr rfl fun c hc => by rw [col_mod i c f (Finset.mem_range.mp hc)]
    simp only [entryNat, Finset.sum_range_succ, hsum1, hsum2, hcol]
    ext
    · simp only; ring
    · simp only; omega

theorem tape_eq (e : Bits n ≃ Bits n) (s : Bits n → F) :
    AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns (digits e s) f =
      Tape.tab (2^(f*n)) fun i =>
        let x := (bits (f*n)).atFin ⟨i % 2^(f*n), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
        ((bits (f*n)).loc (lift e x), (signOf s x).val) := by
  have hlen : (AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns (digits e s) f).len = 2^(f*n) := by
    rw [AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns_len, digits_len, ← pow_mul, mul_comm]
  refine Tape.ext_look (by rw [hlen, Tape.len_tab]) (0, 0) fun i hi => ?_
  rw [hlen] at hi
  rw [Tape.look_tab, if_pos hi, liftColumns_look e s f i (by rwa [mul_comm]), entry_eq e s i hi]

theorem digits_bounded (e : Bits n ≃ Bits n) (s : Bits n → F) :
    AdaptiveDFT.AdaptiveSignedRoutingRAM.bounded (digits e s) := by
  intro i hi
  rw [digits_len] at hi
  simp only [digits_look e s i hi, digits_len, colImage, colSign]
  exact ⟨(bits n).bd _, ZMod.val_lt _⟩

theorem digits_injective (e : Bits n ≃ Bits n) (s : Bits n → F) :
    AdaptiveDFT.AdaptiveSignedRoutingRAM.injectiveAddress (digits e s) := by
  intro i hi j hj h
  rw [digits_len] at hi hj
  rw [digits_look e s i hi, digits_look e s j hj] at h
  simp only [colImage] at h
  have := congrArg (fun x => (bits n).loc x) (e.injective ((bits n).inj h))
  simp only [Layout.loc_atFin] at this
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

/-- The signed chart. -/
def chart (e : Bits n ≃ Bits n) (s : Bits n → F) : Chart (f*n) where
  tape := Tape.tab (2^(f*n)) fun i =>
    let x := (bits (f*n)).atFin ⟨i % 2^(f*n), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    ((bits (f*n)).loc (lift e x), (signOf s x).val)
  length := by simp
  bounded := tape_eq (f := f) e s ▸
    AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns_bounded _ (Nat.two_pow_pos n)
      (digits_bounded e s) f
  injective := tape_eq (f := f) e s ▸
    AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns_injective _ (Nat.two_pow_pos n)
      (digits_bounded e s) (digits_injective e s) f

theorem code_chart (e : Bits n ≃ Bits n) (s : Bits n → F) (x : Bits (f*n)) :
    code (chart (f := f) e s) x = ((bits (f*n)).loc (lift e x), (signOf s x).val) := by
  have hx : (bits (f*n)).loc x < 2^(f*n) := (bits (f*n)).bd x
  simp only [code, chart, Tape.look_tab, if_pos hx, Nat.mod_eq_of_lt hx, atFin_loc x hx]

theorem wordAt_chart (e : Bits n ≃ Bits n) (s : Bits n → F) (x : Bits (f*n)) :
    wordAt (chart (f := f) e s) x = lift e x := by
  apply (bits (f*n)).inj
  rw [AdaptiveDFT.ChargedBundleSemantics.wordAt_loc, code_chart]

/-- The planner's lift of the one-column table is the chart's tape. -/
theorem liftColumns_digits (e : Bits n ≃ Bits n) (s : Bits n → F) :
    AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns (digits e s) f = (chart (f := f) e s).tape :=
  tape_eq e s

end
end Multiscale.ColumnChart


