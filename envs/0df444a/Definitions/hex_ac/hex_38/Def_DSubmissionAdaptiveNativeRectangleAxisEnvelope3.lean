-- Prove2me | Definitions.hex_ac.hex_38.Def_DSubmissionAdaptiveNativeRectangleAxisEnvelope3
-- name    : DSubmissionAdaptiveNativeRectangleAxisEnvelope3
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T11:57:13.270112+00:00
-- url     : https://prove2.me/theorems/ac38ee29-6b1b-5c07-a0dc-db9766b7040b
-- title:
--   D module Submission.AdaptiveNative.RectangleAxisEnvelope
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_6b.hex_82.Def_DSubmissionAdaptiveNativeGradeBankLedger
import Definitions.hex_61.hex_3c.Def_DSubmissionAdaptiveNativeLinearBundleLedger
import Definitions.hex_a8.hex_28.Def_DSubmissionAdaptiveNativeLinearMiddleEnvelope2
import Definitions.hex_cb.hex_70.Def_DSubmissionAdaptiveNativeLinearMiddleWidth2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Child-axis envelope of prepared grade banks

The fiber index in every actual row is bounded by the RAM program's
`childCount`. Empty bundles have no such indices. Padded middle banks
share one global parent-volume allowance. -/

namespace AdaptiveDFT.RectangleAxisEnvelope

open GradeBankLedger AdaptiveWalshRecurrence Finset Filter OAI.PowerSaving
open LinearBundleRAM (childCount)
noncomputable section

/-- One fiber index per genuine recursive child of the selected physical row. -/
abbrev RowVisit {A : ℕ} (f n : ℕ) (rows : List (Mask A)) :=
  (i : Fin rows.length) × (Fin n × Fin (childCount rows[i].val f))

abbrev Visit {m A : ℕ} (s : Schedule m A) (t f : ℕ) :=
  ((j : Fin m) × RowVisit f (2^(2*t-1)) (s.charged j)) ⊕
    RowVisit f (2^(2*t)-1) (s.source ++ s.target)

def visitWidth {m A : ℕ} (s : Schedule m A) (t f : ℕ) : Visit s t f → ℕ
  | .inl ⟨j,i,_⟩ => width f (s.charged j)[i]
  | .inr ⟨i,_⟩ => width f (s.source ++ s.target)[i]

theorem list_sum {α : Type*} (l : List α) (g : α → ℕ) :
    (∑ i : Fin l.length, g l[i]) = (l.map g).sum := by
  rw [←List.sum_ofFn]
  have h : (List.ofFn fun i : Fin l.length => g l[i]) = l.map g := by
    apply List.ext_getElem <;> simp
  rw [h]

theorem row_sum {A : ℕ} (f n : ℕ) (rows : List (Mask A)) (v : Tape ℂ) (hA : 0 < A) :
    (∑ p : RowVisit f n rows, (2 : ℕ)^width f rows[p.1]) = (rows.map (cells f v)).sum * n := by
  have hc (i : Fin rows.length) :
      childCount rows[i].val f * 2^width f rows[i] = cells f v rows[i] := by
    have ha : 0 < rows[i].val.len := by rw [rows[i].property]; exact hA
    have hh := LinearBundleRAM.recursiveVolume rows[i].val f ha
    rw [rows[i].property] at hh
    rw [row_cells hA]
    by_cases h : f*(LinearBundleRAM.axes rows[i].val).card = 0 <;> simpa [width,h] using hh
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ i : Fin rows.length, cells f v rows[i] * n := by
      apply sum_congr rfl
      intro i _
      rw [Fintype.sum_prod_type]
      change (∑ _ : Fin n, ∑ _ : Fin (childCount rows[i].val f), (2:ℕ)^width f rows[i]) = _
      simp [Nat.mul_comm _ n]
      exact Or.inl (hc i)
    _ = _ := by rw [←sum_mul,list_sum]

/-- The typed visit sum recovers the complete scheduled recursive volume in both directions. -/
theorem visit_volume {m A : ℕ} (s : Schedule m A) (t f : ℕ) (ht : 0 < t)
    (hm : m ≤ 2*t) (hA : 0 < A) :
    (∑ z : Visit s t f, (2:ℕ)^visitWidth s t f z) = scheduleCost s t (cells f (Tape.empty _)) := by
  rw [scheduleCost_eq s ht hm, Fintype.sum_sum_type, Fintype.sum_sigma]
  change (∑ j : Fin m, ∑ p : RowVisit f (2^(2*t-1)) (s.charged j), 2^width f (s.charged j)[p.1]) +
    (∑ p : RowVisit f (2^(2*t)-1) (s.source++s.target), 2^width f (s.source++s.target)[p.1]) = _
  simp_rw [row_sum f _ _ (Tape.empty _) hA]
  rw [←sum_mul,List.map_append,List.sum_append]

def weight (k u : ℕ) : ℝ := (2:ℝ)^u * Real.sqrt ((u:ℝ)+1) / ((2:ℝ)^k * Real.sqrt ((k:ℝ)+1))

theorem finite_axis {ι : Type*} [Fintype ι] {k f m d : ℕ} (u : ι → ℕ)
    (hf : 0 < f) (hd : 0 < d) (hpack : 2*m*f ≤ k) (hw : ∀ i, u i ≤ 2*d*f)
    {budget : ℝ} (hb : 0 ≤ budget)
    (hvol : (∑ i, (2:ℝ)^u i) ≤ (2:ℝ)^k * (budget * Real.sqrt m)) :
    (∑ i, weight k (u i)) ≤ budget * Real.sqrt (2*(d:ℝ)) := by
  classical
  let e := Fintype.equivFin ι
  let a (j : ℕ) := if h : j < Fintype.card ι then u (e.symm ⟨j,h⟩) else 0
  have reindex (g : ℕ → ℝ) :
      (∑ i, g (u i)) = ∑ j ∈ range (Fintype.card ι), g (a j) := by
    rw [sum_range]
    simpa only [a,dif_pos (Fin.isLt _)] using (e.symm.sum_comp fun x => g (u x)).symm
  have hwidth (j : ℕ) (hj : j ∈ range (Fintype.card ι)) : a j ≤ 2*d*f := by
    simpa [a,mem_range.mp hj] using hw (e.symm ⟨j,mem_range.mp hj⟩)
  rw [reindex (weight k)]
  apply LinearBundleLedger.bundled_axis_sum_le a hf hd hpack hwidth hb
  rw [← reindex (fun u => (2:ℝ)^u)]
  exact hvol

theorem grade_factor (t m : ℕ) (ht : 0 < t) (htm : t ≤ m) :
    (2:ℝ)^(2*t) ≤ 4*Real.sqrt m*Nat.centralBinom t := by
  have hp := MiddleLayer.paddedRows_le t ht
  have he : (MiddleLayer.paddedRows t:ℝ)+2 = (4:ℝ)^t+Nat.centralBinom t := by
    exact_mod_cast MiddleLayer.paddedRows_eq t
  have hroot : Real.sqrt t ≤ Real.sqrt m := Real.sqrt_le_sqrt (by exact_mod_cast htm)
  have hm : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ t by exact_mod_cast ht)
  have hB : (1:ℝ) ≤ Nat.centralBinom t := by exact_mod_cast Nat.centralBinom_pos t
  have htB := mul_le_mul hm hB (by norm_num) (Real.sqrt_nonneg _)
  have hmono := mul_le_mul_of_nonneg_right hroot (by positivity : 0 ≤ (Nat.centralBinom t : ℝ))
  rw [pow_mul]
  norm_num
  nlinarith only [hp,he,htB,hmono]

/-- Factor-two global padding when a group of slots is split into whole
middle banks and at most one final partial bank. -/
theorem padded_slots_le {B slots : ℕ} (hB : B ≤ slots) :
    ((slots+B-1)/B)*B ≤ 2*slots :=
  (Nat.div_mul_le_self _ _).trans (by omega)

/-- Free endpoint incidence per label in the implemented coset cover. -/
def incidence (m : ℕ) := 3^(linearLabelWidth m) * (1+linearLabelWidth m*linearAlphabetBits m)

def coverFactor (m : ℕ) := 2^(linearLabelWidth m-1)+2*incidence m

theorem log_width_nonneg__m75dd2a (k : ℕ) : 0 ≤ logWidth k :=
  Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) k])

theorem label_size__m75dd2a (k : ℕ) :
    let m := linearQueryCount k
    1+(linearLabelWidth m:ℝ)+linearAlphabetBits m ≤ 50*(1+logWidth k) := by
  intro m
  let x := logWidth k
  have hx : 0 ≤ x := log_width_nonneg__m75dd2a k
  let L := (linearLabelWidth m:ℝ)
  let b := (linearAlphabetBits m:ℝ)
  have hl : 0 ≤ L := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hc : Real.sqrt (Real.log 3/3) ≤ 1 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by linarith [Real.log_three_lt_d9]⟩
  have hs : Real.sqrt x ≤ 1+x := (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith [sq_nonneg x]⟩
  have h1 := mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ Real.log 3 by linarith [Real.log_three_gt_d9]) hl
  have h2 := mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) hb
  have h3 := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg x)
  have h := linearQuery_label_balance k
  change L*Real.log 3+b*Real.log 2/2 ≤ 2*Real.sqrt (Real.log 3/3)*Real.sqrt x+9 at h
  change 1+L+b ≤ 50*(1+x)
  nlinarith only [h,h1,h2,h3,hs,hl,hx]

/-- The grade normalization and the factor-two bank padding leave this
dimension and incidence multiplier. Its logarithmic coefficient is unchanged. -/
theorem covering_axis_envelope : ∀ᶠ k in atTop,
    let m := linearQueryCount k
    8 * (coverFactor m:ℝ) * Real.sqrt (2*(linearMiddleDimension m:ℝ)) ≤ squareRootEnvelope (39/32) k := by
  filter_upwards [LinearMiddleEnvelope.axis_exp_budget (48*50^3) 3] with k hk
  intro m
  let L := linearLabelWidth m
  let b := linearAlphabetBits m
  let d := linearMiddleDimension m
  let P := 1+(L:ℝ)+(b:ℝ)
  let q := (2:ℝ)^b
  let T := (3:ℝ)^L
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hq : 1 ≤ q := one_le_pow₀ (by norm_num)
  have hT : 0 ≤ T := by positivity
  have hdim : d ≤ (L+2)*2^b := by
    have hl := Nat.mul_le_mul_left L (Nat.sub_le (2^b) 2)
    have hp : 1 ≤ (2:ℕ)^b := Nat.one_le_pow _ _ (by decide)
    change 2+L*(2^b-2) ≤ _
    rw [Nat.add_mul]
    omega
  have hd : (d:ℝ) ≤ ((L:ℝ)+2)*q := by dsimp only [q]; exact_mod_cast hdim
  have hs : Real.sqrt (2*(d:ℝ)) ≤ 2*P*Real.sqrt q := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    have hcoef : 2*((L:ℝ)+2) ≤ (2*P)^2 := by
      dsimp only [P]
      nlinarith only [Nat.cast_nonneg (α:=ℝ) L, Nat.cast_nonneg (α:=ℝ) b, sq_nonneg (L:ℝ),
        sq_nonneg (b:ℝ),mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (Nat.cast_nonneg b)]
    have hsq := mul_le_mul_of_nonneg_right hcoef (zero_le_one.trans hq)
    rw [mul_pow,Real.sq_sqrt (zero_le_one.trans hq)]
    nlinarith only [hd,hsq]
  have h2L : (2:ℕ)^(L-1) ≤ 3^L :=
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans (Nat.pow_le_pow_left (by decide) _)
  have hinc : (coverFactor m:ℝ) ≤ 3*T*P^2 := by
    have h2r : ((2:ℕ)^(L-1):ℝ) ≤ T := by dsimp only [T]; exact_mod_cast h2L
    have hpoly : 1+(L:ℝ)*b ≤ P^2 := by
      dsimp only [P]
      nlinarith only [Nat.cast_nonneg (α:=ℝ) L, Nat.cast_nonneg (α:=ℝ) b, sq_nonneg (L:ℝ),
        sq_nonneg (b:ℝ),mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (Nat.cast_nonneg b)]
    have hprod := mul_le_mul_of_nonneg_left hpoly hT
    have hpol1 : 1 ≤ P^2 := by
      dsimp only [P]
      nlinarith only [Nat.cast_nonneg (α:=ℝ) L, Nat.cast_nonneg (α:=ℝ) b, sq_nonneg (L:ℝ),
        sq_nonneg (b:ℝ),mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (Nat.cast_nonneg b)]
    have hprod1 := mul_le_mul_of_nonneg_left hpol1 hT
    change ((2^(L-1)+2*(3^L*(1+L*b)):ℕ):ℝ) ≤ _
    push_cast at h2r ⊢
    dsimp only [T] at *
    nlinarith only [hprod,hprod1,h2r]
  have hlabel := label_size__m75dd2a k
  change P ≤ 50*(1+logWidth k) at hlabel
  have hcube := pow_le_pow_left₀ hP hlabel 3
  have heq : T*Real.sqrt q = Real.exp ((L:ℝ)*Real.log 3 + (b:ℝ)*Real.log 2/2) := by
    rw [Real.exp_add, Real.exp_half,Real.exp_nat_mul,Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0:ℝ)<3),Real.exp_log (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 8*(3*T*P^2)*(2*P*Real.sqrt q) := by gcongr
    _ = 48*P^3*(T*Real.sqrt q) := by ring
    _ ≤ 48*(50*(1+logWidth k))^3*(T*Real.sqrt q) := by gcongr
    _ = (48*50^3)*(1+logWidth k)^3*Real.exp ((L:ℝ)*Real.log 3 + (b:ℝ)*Real.log 2/2) := by rw [←heq]; ring
    _ ≤ _ := hk

def arity (k : ℕ) :=
  let m := linearQueryCount k
  2*(m+linearMiddleDimension m-1)

theorem dimension_pos (m : ℕ) : 0 < linearMiddleDimension m := by
  unfold linearMiddleDimension
  omega

/-- The actual rounded column policy satisfies the packing inequality used
by the bundled-width comparison. The slot reserve is unrestricted. -/
theorem policy_pack (k r : ℕ) : 2*linearQueryCount k*linearMiddleColumns k r ≤ k := by
  let m := linearQueryCount k
  let d := linearMiddleDimension m
  let f := linearMiddleColumns k r
  have hd : 0 < d := dimension_pos _
  have ha : 2*m ≤ arity k := by change 2*m ≤ 2*(m+d-1); omega
  have hv : f*arity k ≤ k := (Nat.div_mul_le_self _ (arity k)).trans (Nat.sub_le ..)
  exact (Nat.mul_le_mul_right f ha).trans (by simpa [Nat.mul_comm] using hv)

/-- Ceil-log storage for the positive middle binomial row covers every slot. -/
theorem central_slots (t : ℕ) :
    Nat.centralBinom t ≤ 2^widthBits (Nat.centralBinom t-1) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.centralBinom t-1)
  unfold widthBits
  omega

/-- Exact high-bit grouping with the fixed packed column count. Each group
contains all labels and slots. Rounding its final bank up increases the
total allocated volume by at most a factor two. -/
theorem dyadic_packing (k t r : ℕ) (hslots : Nat.centralBinom t ≤ 2^r)
    (hfit : r+linearLabelWidth (linearQueryCount k)*linearAlphabetBits (linearQueryCount k) ≤ k) :
    let m := linearQueryCount k
    let l := linearLabelWidth m*linearAlphabetBits m
    let f := linearMiddleColumns k r
    let h := k-(r+l+f*arity k)
    let banks := (2^r+Nat.centralBinom t-1)/Nat.centralBinom t
    2^h * banks * (2^(f*arity k)*2^l*Nat.centralBinom t) ≤ 2*2^k := by
  intro m l f h banks
  have hc : f*arity k ≤ k-(r+l) := Nat.div_mul_le_self _ _
  change r+l ≤ k at hfit
  have hs : h+r+l+f*arity k = k := by dsimp only [h]; omega
  have full : (2:ℕ)^h*2^r*2^l*2^(f*arity k) = 2^k := by simp only [←pow_add,hs]
  have hp : banks * Nat.centralBinom t ≤ 2*2^r := padded_slots_le hslots
  calc
    _ = (2^h*2^l*2^(f*arity k))*(banks*Nat.centralBinom t) := by ring
    _ ≤ (2^h*2^l*2^(f*arity k))*(2*2^r) := Nat.mul_le_mul_left _ hp
    _ = 2*(2^h*2^r*2^l*2^(f*arity k)) := by ring
    _ = _ := by rw [full]

/-- A prepared schedule records the charged dimension and cover incidences
for its masks. Slot reservation determines its real packed column count. -/
structure PreparedBank (k : ℕ) where
  reserve : ℕ
  t : ℕ
  labels : ℕ
  rectangles : ℕ
  schedule : Schedule (linearQueryCount k) (arity k)
  grade_pos : 0 < t
  query_count : linearQueryCount k ≤ 2*t
  grade_le_query : t ≤ linearQueryCount k
  active : 0 < linearMiddleColumns k reserve
  charged_count : ∀ j, (schedule.charged j).length = rectangles
  charged_incidence : rectangles*linearQueryCount k ≤ labels*2^(linearLabelWidth (linearQueryCount k))
  source_incidence : schedule.source.length ≤ labels*incidence (linearQueryCount k)
  target_incidence : schedule.target.length ≤ labels*incidence (linearQueryCount k)
  charged_axes : ∀ j a, a ∈ schedule.charged j →
    (LinearBundleRAM.axes a.val).card ≤ 2*linearMiddleDimension (linearQueryCount k)
  free_axes : ∀ a ∈ schedule.source++schedule.target,
    (LinearBundleRAM.axes a.val).card ≤ 2*linearMiddleDimension (linearQueryCount k)

namespace PreparedBank

abbrev Callback {k : ℕ} (B : PreparedBank k) := Visit B.schedule B.t (linearMiddleColumns k B.reserve)
def bits {k : ℕ} (B : PreparedBank k) (z : B.Callback) := visitWidth B.schedule B.t _ z

/-- Full allocated cells of one physical middle bank. -/
def volume {k : ℕ} (B : PreparedBank k) := 2^(linearMiddleColumns k B.reserve*arity k) * B.labels * Nat.centralBinom B.t

theorem width_bound {k : ℕ} (B : PreparedBank k) (z : B.Callback) :
    B.bits z ≤ 2*linearMiddleDimension (linearQueryCount k)*linearMiddleColumns k B.reserve := by
  let f := linearMiddleColumns k B.reserve
  rcases z with ⟨j,i,p⟩ | ⟨i,p⟩
  · change f*(LinearBundleRAM.axes (B.schedule.charged j)[i].val).card ≤ _
    rw [Nat.mul_comm f]
    exact Nat.mul_le_mul_right f (B.charged_axes j _ (List.getElem_mem _))
  · change f*(LinearBundleRAM.axes (B.schedule.source++B.schedule.target)[i].val).card ≤ _
    rw [Nat.mul_comm f]
    exact Nat.mul_le_mul_right f (B.free_axes _ (List.getElem_mem _))

theorem reservation_fits {k : ℕ} (B : PreparedBank k) :
    B.reserve+linearLabelWidth (linearQueryCount k)*linearAlphabetBits (linearQueryCount k) ≤ k := by
  by_contra! h
  have hz := Nat.sub_eq_zero_of_le h.le
  have ha := B.active
  simp [linearMiddleColumns,hz] at ha

/-- The same callback width that contributes weight also has strict descent
and the contracted logarithm required by the repair-free recurrence. -/
theorem eventually_descent : ∀ᶠ k in atTop, ∀ (B : PreparedBank k) (z : B.Callback),
    0 ≤ weight k (B.bits z) ∧ B.bits z < k ∧ logWidth (B.bits z) ≤ (67/100 : ℝ)*logWidth k := by
  filter_upwards [eventually_linearMiddle_logWidth, eventually_ge_atTop 1] with k hk hkpos
  intro B z
  have h := hk B.reserve (B.bits z) (B.width_bound z)
  refine ⟨by unfold weight; positivity,?_,h⟩
  have hp : 0 < logWidth k := Real.log_pos (by
    have : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    linarith)
  by_contra! hn
  have hmono : logWidth k ≤ logWidth (B.bits z) := by
    unfold logWidth
    apply Real.log_le_log (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
    exact_mod_cast Nat.add_le_add_right hn 1
  linarith

/-- A complete or partially used bank contributes its volume fraction
times the grade-normalized axis multiplier. -/
theorem axis_contribution {k : ℕ} (B : PreparedBank k) (used : Finset B.Callback) :
    (∑ z ∈ used, weight k (B.bits z)) ≤
      ((B.volume:ℝ)/(2:ℝ)^k) *
        (4*(coverFactor (linearQueryCount k):ℝ)*Real.sqrt (2*(linearMiddleDimension (linearQueryCount k):ℝ))) := by
  classical
  let m := linearQueryCount k
  let f := linearMiddleColumns k B.reserve
  let d := linearMiddleDimension m
  let F := coverFactor m
  let P := (2:ℝ)^k
  have hP : 0 < P := by positivity
  have hm : 3 ≤ m := le_max_left _ _
  have hA : 0 < arity k := by
    change 0 < 2*(m+d-1)
    omega
  have hL : 0 < linearLabelWidth m := (by decide : 0 < 2).trans_le (le_max_left _ _)
  have hc := bank_volume_le B.schedule B.grade_pos B.query_count hA f (Tape.empty _)
    B.charged_count hL B.charged_incidence B.source_incidence B.target_incidence
  rw [←visit_volume B.schedule B.t f B.grade_pos B.query_count hA] at hc
  have hvol : (∑ z : B.Callback, (2:ℝ)^B.bits z) ≤
      (2:ℝ)^(f*arity k)*B.labels*2^(2*B.t)*(F:ℝ) := by exact_mod_cast hc
  have hgrade := grade_factor B.t m B.grade_pos B.grade_le_query
  have hvol' : (∑ z : B.Callback,(2:ℝ)^B.bits z) ≤
      P*(((B.volume:ℝ)/P*(4*(F:ℝ)))*Real.sqrt m) := by
    calc
      _ ≤ _ := hvol
      _ ≤ (2:ℝ)^(f*arity k)*B.labels*(4*Real.sqrt m*Nat.centralBinom B.t)*(F:ℝ) := by gcongr
      _ = _ := by
        dsimp only [volume]
        push_cast
        dsimp only [f]
        field_simp
  have hnon (z : B.Callback) : 0 ≤ weight k (B.bits z) := by unfold weight; positivity
  have hfull := finite_axis B.bits B.active (dimension_pos m) (policy_pack k B.reserve) B.width_bound
    (budget:=(B.volume:ℝ)/P*(4*(F:ℝ))) (by positivity) hvol'
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ used) (fun i _ _ => hnon i)).trans
    (hfull.trans_eq (by ring))

end PreparedBank

/-- One global volume cap allows different prepared schedules and arbitrary
subsets of their actual callbacks in the final partial banks. -/
theorem prepared_axis_envelope_sum :
    ∀ᶠ k in atTop, ∀ {N : ℕ} (banks : Fin N → PreparedBank k)
      (used : ∀ i, Finset (banks i).Callback),
      (∑ i, (banks i).volume) ≤ 2*2^k →
      (∑ i, ∑ z ∈ used i, weight k ((banks i).bits z)) ≤ squareRootEnvelope (39/32) k := by
  filter_upwards [covering_axis_envelope] with k hk
  intro N banks used halloc
  let F := (coverFactor (linearQueryCount k):ℝ)
  let D := Real.sqrt (2*(linearMiddleDimension (linearQueryCount k):ℝ))
  have hF : 0 ≤ F := Nat.cast_nonneg _
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have total : (∑ i, ((banks i).volume:ℝ)) ≤ 2*(2:ℝ)^k := by
    exact_mod_cast halloc
  have hdiv : (∑ i, ((banks i).volume:ℝ))/(2:ℝ)^k ≤ 2 :=
    (div_le_iff₀ (by positivity)).mpr total
  calc
    _ ≤ ∑ i, (((banks i).volume:ℝ)/(2:ℝ)^k)*(4*F*D) := sum_le_sum fun i _ => (banks i).axis_contribution (used i)
    _ = ((∑ i, ((banks i).volume:ℝ))/(2:ℝ)^k)*(4*F*D) := by rw [sum_div,sum_mul]
    _ ≤ 2*(4*F*D) := mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = 8*F*D := by ring
    _ ≤ _ := hk

/-- Separate receipts for padding and for the parent input volume, including
every high-bit batch. The threshold is uniform in the number of banks. -/
theorem prepared_axis_envelope :
    ∀ᶠ k in atTop, ∀ {N : ℕ} (banks : Fin N → PreparedBank k)
      (used : ∀ i, Finset (banks i).Callback) (occupied : Fin N → ℕ),
      (∑ i, (banks i).volume) ≤ 2*∑ i, occupied i →
      (∑ i, occupied i) ≤ 2^k →
      (∑ i, ∑ z ∈ used i, weight k ((banks i).bits z)) ≤ squareRootEnvelope (39/32) k := by
  filter_upwards [prepared_axis_envelope_sum] with k hk
  intro N banks used occupied hpad hpack
  exact hk banks used (hpad.trans (Nat.mul_le_mul_left 2 hpack))

/-- For the actual dyadic planner, the slot and label reservation discharges
the aggregate volume cap for all high blocks and rounded banks directly. -/
theorem dyadic_axis_envelope :
    ∀ᶠ k in atTop, ∀ B : PreparedBank k,
      let m := linearQueryCount k
      let l := linearLabelWidth m*linearAlphabetBits m
      let f := linearMiddleColumns k B.reserve
      let h := k-(B.reserve+l+f*arity k)
      let n := (2^B.reserve+Nat.centralBinom B.t-1)/Nat.centralBinom B.t
      B.labels = 2^l → Nat.centralBinom B.t ≤ 2^B.reserve →
      ∀ used : Fin (2^h*n) → Finset B.Callback,
        (∑ i, ∑ z ∈ used i, weight k (B.bits z)) ≤ squareRootEnvelope (39/32) k := by
  filter_upwards [prepared_axis_envelope_sum] with k hk
  intro B m l f h n hW hslots used
  apply hk (fun _ : Fin (2^h*n) => B) used
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,PreparedBank.volume,hW]
  exact dyadic_packing k B.t B.reserve hslots B.reservation_fits


end
end AdaptiveDFT.RectangleAxisEnvelope


