-- Prove2me | solution 1 for ImprovedSteinerForest.Main.bad_block_coefficients_finite
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T18:33:37.155531+00:00
-- url     : https://prove2.me/submissions/2a9e3c74-a577-4641-9ff0-ab71ee63844e

import Definitions.hex_79.hex_bf.Def_ImprovedSteinerForest_Main_Certificate
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000

/- Rational.lean -/
namespace P2MSteinerCertificate
open ImprovedSteinerForest.Main.Certificate (Rule MenuRow menuRows)

def rowWeight (i : MenuRow) : ℚ := (i.num : ℚ) / 10 ^ 14

def pos (x : ℚ) : ℚ := max x 0

def maxIcc (lo hi : ℕ) (f : ℕ → ℚ) : ℚ :=
  if h : (Finset.Icc lo hi).Nonempty then (Finset.Icc lo hi).sup' h f else 0

def g : ℚ := 1943 / 1000

def ε : ℚ := 6005367 / 10 ^ 8

def η : ℚ := 1 / 10 ^ 6

def b : ℚ := 2611195029 / 10 ^ 10

def aLo : ℚ := 2798113337 / 10 ^ 10

def aHi : ℚ := 2798113338 / 10 ^ 10

def omegaLo (n : ℕ) : ℚ :=
  (aLo - b) * pos (4 - n) + (aLo - b - b ^ 2 / 4) * (pos (8 - n) - 3 * pos (4 - n))

def ellF (v n k : ℕ) : ℚ :=
  maxIcc 1 (min v (n - 1)) (fun r => min (n : ℚ) (2 * r) - g * pos (2 * r + 2 - n - k))

def lam (n j : ℕ) : ℚ :=
  let d : ℤ := (n : ℤ) - 2 * j
  if d = 0 then 2 - 2 * g
  else if d % 2 = 0 then min (n : ℚ) (2 * d) else min (n : ℚ) (2 * d + 1 - g)

def ellS (v d0 n k : ℕ) : ℚ :=
  maxIcc 1 (min v (n - 1)) (fun r => min (n : ℚ) (2 * r) - g * pos (4 * r - 4 * d0 - n - k))

def zetaM (u v n j : ℕ) : ℚ :=
  if j ≤ u ∧ n - j ≤ v then g - 1
  else if j ≤ u then g * pos (2 * v + 2 - n) / n - min 1 (2 * v / (n : ℚ))
  else - ellF v n 0 / n

def zeta : Rule → ℕ → ℕ → ℕ → ℕ → ℚ
  | .M, u, v, n, j => zetaM u v n j
  | .H, u, v, n, j =>
    if j ≤ u then zetaM u v n j
    else if n - j ≤ v then - max 0 (lam n j) / n
    else - min 1 (2 * v / (n : ℚ))
  | .S d0, u, v, n, j =>
    if j ≤ u ∧ n - j ≤ v then g - 1
    else if n - j ≤ v ∧ (n : ℤ) - 2 * j ≤ d0 then - max 0 (lam n j) / n
    else - (1 / (n : ℚ)) *
      (if n - j ≤ v then max (max (ellF v n 0) (ellS v d0 n 0)) (lam n j)
       else max (ellF v n 0) (ellS v d0 n 0))

def wb : ℚ := 97657180068683 / 10 ^ 14

def ws : ℚ := 10000 / 10 ^ 14

def wr : ℚ := 66198579034854 / 10 ^ 14

def wp : ℚ := 5207525337555 / 10 ^ 14

def cG (n j : ℕ) : ℚ :=
  ws - 2 * ε * wb + (-aHi - η + b * (2 - 2 / (n : ℚ)) + omegaLo n / n) * wr
    + ((if n = 2 then g else 0) + (if n = 3 then g / 3 else 0) - 2 / (n : ℚ)) * wp
    + (menuRows.map (fun i => rowWeight i / (i.u : ℚ) * zeta i.rule i.u i.v n j)).sum

end P2MSteinerCertificate

/- Cast.lean -/
namespace P2MSteinerCertificate
open ImprovedSteinerForest.Main

@[simp] theorem pos_cast (q : ℚ) : (pos q : ℝ) = Certificate.pos (q : ℝ) := by
  simp [pos, Certificate.pos]

theorem maxIcc_cast (lo hi : ℕ) (f : ℕ → ℚ) :
    (maxIcc lo hi f : ℝ) = Certificate.maxIcc lo hi (fun n => (f n : ℝ)) := by
  unfold maxIcc Certificate.maxIcc
  split_ifs with h
  · exact Finset.apply_sup'_eq_sup'_comp h (fun q : ℚ => (q : ℝ))
      (by intro x y; exact Rat.cast_max x y)
  · simp

@[simp] theorem g_cast : (g : ℝ) = Certificate.g := by norm_num [g, Certificate.g]
@[simp] theorem ε_cast : (ε : ℝ) = Certificate.ε := by norm_num [ε, Certificate.ε]
@[simp] theorem η_cast : (η : ℝ) = Certificate.η := by norm_num [η, Certificate.η]
@[simp] theorem b_cast : (b : ℝ) = Certificate.b := by norm_num [b, Certificate.b]
@[simp] theorem aLo_cast : (aLo : ℝ) = Certificate.aLo := by norm_num [aLo, Certificate.aLo]
@[simp] theorem aHi_cast : (aHi : ℝ) = Certificate.aHi := by norm_num [aHi, Certificate.aHi]
@[simp] theorem wb_cast : (wb : ℝ) = Certificate.wb := by norm_num [wb, Certificate.wb]
@[simp] theorem ws_cast : (ws : ℝ) = Certificate.ws := by norm_num [ws, Certificate.ws]
@[simp] theorem wr_cast : (wr : ℝ) = Certificate.wr := by norm_num [wr, Certificate.wr]
@[simp] theorem wp_cast : (wp : ℝ) = Certificate.wp := by norm_num [wp, Certificate.wp]

@[simp] theorem rowWeight_cast (i : Certificate.MenuRow) :
    (rowWeight i : ℝ) = i.w := by
  simp [rowWeight, Certificate.MenuRow.w]

@[simp] theorem omegaLo_cast (n : ℕ) : (omegaLo n : ℝ) = Certificate.omegaLo n := by
  simp [omegaLo, Certificate.omegaLo]

@[simp] theorem ellF_cast (v n k : ℕ) : (ellF v n k : ℝ) = Certificate.ellF v n k := by
  simp [ellF, Certificate.ellF, maxIcc_cast]

@[simp] theorem lam_cast (n j : ℕ) : (lam n j : ℝ) = Certificate.lam n j := by
  unfold lam Certificate.lam
  dsimp only
  split_ifs <;> simp

@[simp] theorem ellS_cast (v d0 n k : ℕ) :
    (ellS v d0 n k : ℝ) = Certificate.ellS v d0 n k := by
  simp [ellS, Certificate.ellS, maxIcc_cast]

@[simp] theorem zetaM_cast (u v n j : ℕ) :
    (zetaM u v n j : ℝ) = Certificate.zetaM u v n j := by
  unfold zetaM Certificate.zetaM
  split_ifs <;> simp

@[simp] theorem zeta_cast (D : Certificate.Rule) (u v n j : ℕ) :
    (zeta D u v n j : ℝ) = Certificate.zeta D u v n j := by
  cases D <;> simp only [zeta, Certificate.zeta]
  all_goals try split_ifs
  all_goals simp

theorem list_sum_cast (l : List ℚ) :
    ((l.sum : ℚ) : ℝ) = (l.map (fun q : ℚ => (q : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons q qs ih => simp [ih]

@[simp] theorem cG_cast (n j : ℕ) : (cG n j : ℝ) = Certificate.cG n j := by
  unfold cG Certificate.cG
  by_cases h2 : n = 2 <;> by_cases h3 : n = 3 <;>
    simp only [h2, h3, if_true, if_false, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_div, Rat.cast_neg, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero,
      g_cast, ε_cast, η_cast, b_cast, aHi_cast, ws_cast, wb_cast, wr_cast, wp_cast,
      omegaLo_cast, zeta_cast, rowWeight_cast, list_sum_cast, List.map_map, Function.comp_def]
  all_goals norm_num

end P2MSteinerCertificate

/- BadRational.lean -/
namespace P2MSteinerCertificate
open ImprovedSteinerForest.Main.Certificate (Rule MenuRow menuRows)

def ellP (v n k : ℕ) : ℚ :=
  if n ≤ v + 1 then (n : ℚ) - g * ((n : ℚ) - k)
  else min (n : ℚ) (2 * v) - g * pos (2 * v + 2 - n - k)

def ell0 (v n k : ℕ) : ℚ :=
  if n = 2 then 2 - g * (2 - k) else if n = 3 then 3 - g * (1 - k)
  else min (n : ℚ) (2 * v)

def ellBigS (v d0 : ℕ) : ℕ → ℕ → ℚ
  | 0, k => ell0 v 0 k
  | n + 1, k =>
    if n + 1 ≤ 3 then ell0 v (n + 1) k
    else if 2 * v + 2 ≤ n + 1 then 2 * v
    else
      let base := max (max (ellF v (n + 1) k) (ellS v d0 (n + 1) k)) (ellBigS v d0 n k)
      if n + 1 ≤ 2 * v then
        max base (min (min ((n + 1 : ℕ) : ℚ) (2 * v))
          (lam (n + 1) (max 1 (n + 1 - v)) + g * k))
      else base

def beta1 : Rule → ℕ → ℕ → ℚ
  | .M, v, n =>
    max (max (max 0 (ellF v n 0)) (if 3 ≤ n then ellF v (n - 1) 1 else 0))
      (max (maxIcc 2 (min (2 * v + 1) (n - 2)) (fun a => ellP v a 0 + ellF v (n - a) 0))
        (maxIcc 2 (min (2 * v + 1) (n - 1)) (fun a => ellP v a 1 + ellF v (n + 1 - a) 1)))
  | .H, v, n =>
    max (max (max 0 (ell0 v n 0)) (if 3 ≤ n then ell0 v (n - 1) 1 else 0))
      (max (maxIcc 2 (min (2 * v + 1) (n - 2)) (fun a => ellP v a 0 + ell0 v (n - a) 0))
        (maxIcc 2 (min (2 * v + 1) (n - 1)) (fun a => ellP v a 1 + ell0 v (n + 1 - a) 1)))
  | .S d0, v, n =>
    if n ≤ 2 then 0 else max (max 0 (ellBigS v d0 n 0)) (2 - g + ellBigS v d0 (n - 1) 1)

def lamD : Rule → ℕ → ℚ
  | .M, v => 2 * v
  | .H, v => 2 * v
  | .S _, _ => 2

def beta1Inf : Rule → ℕ → ℚ
  | .M, v => 4 * v
  | .H, v => 4 * v
  | .S _, v => 2 * v + 2 - g

def peak (n : ℕ) (b l k : ℚ) : ℚ :=
  if l ≤ k then min ((n : ℚ) + 2) (l * 2 + b) - k * 2
  else let t := max 2 (((n : ℚ) - b) / (l - 1))
    min ((n : ℚ) + t) (l * t + b) - k * t

def beta (D : Rule) (v : ℕ) (κ : ℚ) (n : ℕ) : ℚ :=
  if n < 162 then max (beta1 D v n - κ) (peak n (2 * v) (lamD D v) κ)
  else if lamD D v ≤ κ then max (beta1Inf D v - κ) (2 * lamD D v + 2 * v - 2 * κ)
  else ((lamD D v - κ) * n + 2 * v * (κ - 1)) / (lamD D v - 1)

def cB (n : ℕ) : ℚ :=
  ws - 2 * ε * wb + (-aHi - η + b * (2 - 2 / (n : ℚ))) * wr
    + ((if n = 2 then g - 1 else 0) + (if n = 3 then 4 * (g - 1) / 3 else 0)
        + (if 4 ≤ n then (3 * g - 4) / n else 0)) * wp
    - (menuRows.map (fun i => rowWeight i * beta i.rule i.v i.κ n / ((i.u : ℚ) * n))).sum

end P2MSteinerCertificate

/- BadSup.lean -/
set_option autoImplicit false

namespace Prove2MeSteiner

private theorem sup_image_eq_at {f : ℝ → ℝ} {t : ℝ} (ht : 2 ≤ t)
    (hmax : ∀ s : ℝ, 2 ≤ s → f s ≤ f t) :
    sSup (f '' Set.Ici 2) = f t := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨t, ht, rfl⟩, ?_⟩
  rintro y ⟨s, hs, rfl⟩
  exact hmax s hs

theorem sup_min_affine_of_le (n b l k : ℝ) (hk : 1 ≤ k) (hlk : l ≤ k) :
    sSup ((fun s : ℝ => min (n + s) (l * s + b) - k * s) '' Set.Ici 2) =
      min (n + 2) (l * 2 + b) - k * 2 := by
  apply sup_image_eq_at (le_refl 2)
  intro s hs
  rw [← min_sub_sub_right, ← min_sub_sub_right]
  apply min_le_min
  · nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hs)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hlk) (sub_nonneg.mpr hs)]

theorem sup_min_affine_of_lt (n b l k : ℝ) (hl : 1 < l) (hk : 1 ≤ k)
    (hkl : k < l) :
    sSup ((fun s : ℝ => min (n + s) (l * s + b) - k * s) '' Set.Ici 2) =
      let t := max 2 ((n - b) / (l - 1))
      min (n + t) (l * t + b) - k * t := by
  let t : ℝ := (n - b) / (l - 1)
  have hden : l - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hl)
  have ht : (l - 1) * t = n - b := by
    dsimp [t]
    field_simp
  have ht_eq : n + t = l * t + b := by nlinarith [ht]
  change sSup ((fun s : ℝ => min (n + s) (l * s + b) - k * s) '' Set.Ici 2) =
    min (n + max 2 t) (l * max 2 t + b) - k * max 2 t
  apply sup_image_eq_at (le_max_left 2 t)
  intro s hs
  by_cases ht2 : t ≤ 2
  · rw [max_eq_left ht2]
    have hsbranch : n + s ≤ l * s + b := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr (ht2.trans hs))]
    have h2branch : n + 2 ≤ l * 2 + b := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr ht2)]
    rw [min_eq_left hsbranch, min_eq_left h2branch]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hs)]
  · have h2t : 2 ≤ t := le_of_not_ge ht2
    rw [max_eq_right h2t, min_eq_left ht_eq.le]
    by_cases hst : s ≤ t
    · have hmin := min_le_right (n + s) (l * s + b)
      nlinarith [mul_nonneg (sub_nonneg.mpr hkl.le) (sub_nonneg.mpr hst)]
    · have hts : t ≤ s := le_of_not_ge hst
      have hmin := min_le_left (n + s) (l * s + b)
      nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hts)]

theorem sup_min_affine (n b l k : ℝ) (hl : 1 < l) (hk : 1 ≤ k) :
    sSup ((fun s : ℝ => min (n + s) (l * s + b) - k * s) '' Set.Ici 2) =
      if l ≤ k then min (n + 2) (l * 2 + b) - k * 2
      else let t := max 2 ((n - b) / (l - 1))
        min (n + t) (l * t + b) - k * t := by
  by_cases h : l ≤ k
  · rw [if_pos h]
    exact sup_min_affine_of_le n b l k hk h
  · rw [if_neg h]
    exact sup_min_affine_of_lt n b l k hl hk (lt_of_not_ge h)

end Prove2MeSteiner

/- BadCast.lean -/
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace P2MSteinerCertificate
open ImprovedSteinerForest.Main

@[simp] theorem ellP_cast (v n k : ℕ) : (ellP v n k : ℝ) = Certificate.ellP v n k := by
  unfold ellP Certificate.ellP
  split_ifs <;> simp

@[simp] theorem ell0_cast (v n k : ℕ) : (ell0 v n k : ℝ) = Certificate.ell0 v n k := by
  unfold ell0 Certificate.ell0
  split_ifs <;> simp

@[simp] theorem ellBigS_cast (v d0 n k : ℕ) :
    (ellBigS v d0 n k : ℝ) = Certificate.ellBigS v d0 n k := by
  induction n with
  | zero => rw [ellBigS, Certificate.ellBigS]; simp
  | succ n ih =>
    rw [ellBigS, Certificate.ellBigS]
    dsimp only
    split_ifs <;> simp [ih]

@[simp] theorem beta1_cast (D : Certificate.Rule) (v n : ℕ) :
    (beta1 D v n : ℝ) = Certificate.beta1 D v n := by
  cases D <;> simp only [beta1, Certificate.beta1]
  all_goals try split_ifs
  all_goals simp [maxIcc_cast]

@[simp] theorem lamD_cast (D : Certificate.Rule) (v : ℕ) :
    (lamD D v : ℝ) = Certificate.lamD D v := by
  cases D <;> simp [lamD, Certificate.lamD]

@[simp] theorem beta1Inf_cast (D : Certificate.Rule) (v : ℕ) :
    (beta1Inf D v : ℝ) = Certificate.beta1Inf D v := by
  cases D <;> simp [beta1Inf, Certificate.beta1Inf]

theorem peak_cast (n : ℕ) (b l k : ℚ) (hl : 1 < l) (hk : 1 ≤ k) :
    (peak n b l k : ℝ) =
      sSup ((fun s : ℝ => min ((n : ℝ) + s) ((l : ℝ) * s + b) - (k : ℝ) * s) '' Set.Ici 2) := by
  rw [Prove2MeSteiner.sup_min_affine (n : ℝ) b l k
    (by exact_mod_cast hl) (by exact_mod_cast hk)]
  unfold peak
  by_cases h : l ≤ k
  · have h' : (l : ℝ) ≤ k := by exact_mod_cast h
    simp [h, h']
  · have h' : ¬(l : ℝ) ≤ k := by exact_mod_cast h
    simp [h, h']

theorem lamD_gt_one (D : Certificate.Rule) (v : ℕ) (hv : 1 ≤ v) : 1 < lamD D v := by
  cases D <;> simp only [lamD]
  all_goals have hv' : (1 : ℚ) ≤ v := by exact_mod_cast hv
  all_goals linarith

theorem beta_cast (D : Certificate.Rule) (v n : ℕ) (κ : ℚ) (hv : 1 ≤ v) (hk : 1 ≤ κ) :
    (beta D v κ n : ℝ) = Certificate.beta D v κ n := by
  unfold beta Certificate.beta
  by_cases hn : n < 162
  · rw [if_pos hn, if_pos hn, Rat.cast_max, Rat.cast_sub, beta1_cast]
    congr 1
    convert peak_cast n (2 * v) (lamD D v) κ (lamD_gt_one D v hv) hk using 1 <;> simp
  · rw [if_neg hn, if_neg hn]
    by_cases h : lamD D v ≤ κ
    · have h' : Certificate.lamD D v ≤ (κ : ℝ) := by
        rw [← lamD_cast]
        exact_mod_cast h
      simp [h, h']
    · have h' : ¬Certificate.lamD D v ≤ (κ : ℝ) := by
        rw [← lamD_cast]
        exact_mod_cast h
      simp [h, h']

theorem menu_bounds (i : Certificate.MenuRow) (hi : i ∈ Certificate.menuRows) :
    1 ≤ i.v ∧ 1 ≤ i.κ := by
  have h : Certificate.menuRows.all (fun i => decide (1 ≤ i.v ∧ 1 ≤ i.κ)) = true := by
    decide +kernel
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h i hi

@[simp] theorem cB_cast (n : ℕ) : (cB n : ℝ) = Certificate.cB n := by
  have hm (m : ℕ) :
      (Certificate.menuRows.map (fun i => i.w * (beta i.rule i.v i.κ m : ℝ) /
        ((i.u : ℝ) * m))).sum =
      (Certificate.menuRows.map (fun i => i.w * Certificate.beta i.rule i.v (i.κ : ℝ) m /
        ((i.u : ℝ) * m))).sum := by
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [beta_cast i.rule i.v m i.κ (menu_bounds i hi).1 (menu_bounds i hi).2]
  unfold cB Certificate.cB
  by_cases h2 : n = 2 <;> by_cases h3 : n = 3 <;> by_cases h4 : 4 ≤ n <;>
    simp only [h2, h3, h4, if_true, if_false, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_div, Rat.cast_neg, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero,
      g_cast, ε_cast, η_cast, b_cast, aHi_cast, ws_cast, wb_cast, wr_cast, wp_cast,
      rowWeight_cast, list_sum_cast, List.map_map, Function.comp_def, hm]
  all_goals norm_num


end P2MSteinerCertificate

/- BadInt.lean -/
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace P2MSteinerCertificate
open ImprovedSteinerForest.Main.Certificate (Rule MenuRow menuRows)

def toQ (z : ℤ) : ℚ := z / 1000

@[simp] theorem toQ_add (a b : ℤ) : toQ (a + b) = toQ a + toQ b := by
  simp [toQ, add_div]
@[simp] theorem toQ_sub (a b : ℤ) : toQ (a - b) = toQ a - toQ b := by
  simp [toQ, sub_div]
@[simp] theorem toQ_zero : toQ 0 = 0 := by norm_num [toQ]
@[simp] theorem toQ_max (a b : ℤ) : toQ (max a b) = max (toQ a) (toQ b) := by
  simp only [toQ, Int.cast_max]
  exact (max_div_div_right (by norm_num : (0 : ℚ) ≤ 1000) _ _).symm
@[simp] theorem toQ_min (a b : ℤ) : toQ (min a b) = min (toQ a) (toQ b) := by
  simp only [toQ, Int.cast_min]
  exact (min_div_div_right (by norm_num : (0 : ℚ) ≤ 1000) _ _).symm

def maxIccI (lo hi : ℕ) (f : ℕ → ℤ) : ℤ :=
  if h : (Finset.Icc lo hi).Nonempty then (Finset.Icc lo hi).sup' h f else 0

theorem maxIccI_correct (lo hi : ℕ) (f : ℕ → ℤ) :
    toQ (maxIccI lo hi f) = maxIcc lo hi (fun n => toQ (f n)) := by
  unfold maxIccI maxIcc
  split_ifs with h
  · exact Finset.apply_sup'_eq_sup'_comp h toQ toQ_max
  · exact toQ_zero

def ellFI (v n k : ℕ) : ℤ :=
  maxIccI 1 (min v (n - 1)) (fun r =>
    1000 * min (n : ℤ) (2 * r) - 1943 * max (2 * r + 2 - (n : ℤ) - k) 0)

def ellPI (v n k : ℕ) : ℤ :=
  if n ≤ v + 1 then 1000 * (n : ℤ) - 1943 * ((n : ℤ) - k)
  else 1000 * min (n : ℤ) (2 * v) - 1943 * max (2 * v + 2 - (n : ℤ) - k) 0

def ell0I (v n k : ℕ) : ℤ :=
  if n = 2 then 2000 - 1943 * (2 - (k : ℤ))
  else if n = 3 then 3000 - 1943 * (1 - (k : ℤ))
  else 1000 * min (n : ℤ) (2 * v)

def lamI (n j : ℕ) : ℤ :=
  let d : ℤ := (n : ℤ) - 2 * j
  if d = 0 then 2000 - 2 * 1943
  else if d % 2 = 0 then 1000 * min (n : ℤ) (2 * d)
  else min (1000 * (n : ℤ)) (2000 * d + 1000 - 1943)

def ellSI (v d0 n k : ℕ) : ℤ :=
  maxIccI 1 (min v (n - 1)) (fun r =>
    1000 * min (n : ℤ) (2 * r) - 1943 * max (4 * r - 4 * (d0 : ℤ) - n - k) 0)

def ellBigSI (v d0 : ℕ) : ℕ → ℕ → ℤ
  | 0, k => ell0I v 0 k
  | n + 1, k =>
    if n + 1 ≤ 3 then ell0I v (n + 1) k
    else if 2 * v + 2 ≤ n + 1 then 2000 * v
    else
      let base := max (max (ellFI v (n + 1) k) (ellSI v d0 (n + 1) k)) (ellBigSI v d0 n k)
      if n + 1 ≤ 2 * v then
        max base (min (min (1000 * ((n + 1 : ℕ) : ℤ)) (2000 * v))
          (lamI (n + 1) (max 1 (n + 1 - v)) + 1943 * k))
      else base

def beta1I : Rule → ℕ → ℕ → ℤ
  | .M, v, n =>
    max (max (max 0 (ellFI v n 0)) (if 3 ≤ n then ellFI v (n - 1) 1 else 0))
      (max (maxIccI 2 (min (2 * v + 1) (n - 2)) (fun a => ellPI v a 0 + ellFI v (n - a) 0))
        (maxIccI 2 (min (2 * v + 1) (n - 1)) (fun a => ellPI v a 1 + ellFI v (n + 1 - a) 1)))
  | .H, v, n =>
    max (max (max 0 (ell0I v n 0)) (if 3 ≤ n then ell0I v (n - 1) 1 else 0))
      (max (maxIccI 2 (min (2 * v + 1) (n - 2)) (fun a => ellPI v a 0 + ell0I v (n - a) 0))
        (maxIccI 2 (min (2 * v + 1) (n - 1)) (fun a => ellPI v a 1 + ell0I v (n + 1 - a) 1)))
  | .S d0, v, n =>
    if n ≤ 2 then 0 else max (max 0 (ellBigSI v d0 n 0)) (2000 - 1943 + ellBigSI v d0 (n - 1) 1)

@[simp] theorem ellFI_correct (v n k : ℕ) : toQ (ellFI v n k) = ellF v n k := by
  unfold ellFI ellF
  rw [maxIccI_correct]
  congr 1
  funext r
  simp only [toQ, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_min, Int.cast_natCast,
    Int.cast_max, Int.cast_add, Int.cast_zero, pos, g]
  ring

@[simp] theorem ellPI_correct (v n k : ℕ) : toQ (ellPI v n k) = ellP v n k := by
  unfold ellPI ellP
  split_ifs
  all_goals
    simp only [toQ, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_min, Int.cast_natCast,
      Int.cast_max, Int.cast_add, Int.cast_zero, pos, g]
    ring

@[simp] theorem ell0I_correct (v n k : ℕ) : toQ (ell0I v n k) = ell0 v n k := by
  unfold ell0I ell0
  split_ifs
  all_goals
    simp only [toQ, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_min, Int.cast_natCast,
      Int.cast_max, Int.cast_add, Int.cast_zero, pos, g]
    ring

@[simp] theorem lamI_correct (n j : ℕ) : toQ (lamI n j) = lam n j := by
  unfold lamI lam
  dsimp only
  split_ifs
  all_goals try rw [toQ_min]
  all_goals
    simp only [toQ, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_min, Int.cast_natCast,
      Int.cast_max, Int.cast_add, Int.cast_zero, pos, g]
  · norm_num
  · ring
  · congr 1 <;> ring

@[simp] theorem ellSI_correct (v d0 n k : ℕ) : toQ (ellSI v d0 n k) = ellS v d0 n k := by
  unfold ellSI ellS
  rw [maxIccI_correct]
  congr 1
  funext r
  simp only [toQ, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_min, Int.cast_natCast,
    Int.cast_max, Int.cast_add, Int.cast_zero, pos, g]
  ring

@[simp] theorem ellBigSI_correct (v d0 n k : ℕ) :
    toQ (ellBigSI v d0 n k) = ellBigS v d0 n k := by
  induction n with
  | zero => simp [ellBigSI, ellBigS]
  | succ n ih =>
    rw [ellBigSI, ellBigS]
    dsimp only
    split_ifs
    all_goals
      try simp only [toQ_max, toQ_min, toQ_add, ellFI_correct, ellSI_correct, ell0I_correct,
        lamI_correct, ih]
    all_goals
      simp only [toQ, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add]
    all_goals try rfl
    all_goals ring_nf
    all_goals norm_num [g]

@[simp] theorem beta1I_correct (D : Rule) (v n : ℕ) : toQ (beta1I D v n) = beta1 D v n := by
  cases D <;> simp only [beta1I, beta1]
  all_goals try split_ifs
  all_goals simp only [toQ_max, toQ_zero, toQ_add, ellFI_correct, ell0I_correct,
    ellPI_correct, ellBigSI_correct, maxIccI_correct]
  all_goals norm_num [toQ, g]

end P2MSteinerCertificate

/- FastMax.lean -/
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace P2MSteinerCertificate

def ellFArg (v n k : ℕ) : ℕ := min v (max 1 ((n + k - 1) / 2))

def ellFIFast (v n k : ℕ) : ℤ :=
  if k > 1 then ellFI v n k
  else if v = 0 ∨ n ≤ 1 then 0
  else let r := ellFArg v n k
    1000 * min (n : ℤ) (2 * r) - 1943 * max (2 * r + 2 - (n : ℤ) - k) 0

theorem ellFArg_mem (v n k : ℕ) (hv : 0 < v) (hn : 2 ≤ n) (hk : k ≤ 1) :
    ellFArg v n k ∈ Finset.Icc 1 (min v (n - 1)) := by
  simp only [Finset.mem_Icc, ellFArg]
  omega

theorem ellFArg_max (v n k r : ℕ) (hv : 0 < v) (hn : 2 ≤ n) (hk : k ≤ 1)
    (hr : r ∈ Finset.Icc 1 (min v (n - 1))) :
    1000 * min (n : ℤ) (2 * r) - 1943 * max (2 * r + 2 - (n : ℤ) - k) 0 ≤
      1000 * min (n : ℤ) (2 * ellFArg v n k) -
        1943 * max (2 * ellFArg v n k + 2 - (n : ℤ) - k) 0 := by
  simp only [Finset.mem_Icc] at hr
  dsimp only [ellFArg]
  omega

@[simp] theorem ellFIFast_correct (v n k : ℕ) : ellFIFast v n k = ellFI v n k := by
  unfold ellFIFast
  split_ifs with hk he
  · rfl
  · unfold ellFI maxIccI
    have h : ¬(Finset.Icc 1 (min v (n - 1))).Nonempty := by
      simp only [Finset.nonempty_Icc]
      omega
    simp [h]
  · have hv : 0 < v := by omega
    have hn : 2 ≤ n := by omega
    have hk' : k ≤ 1 := by omega
    have hmem := ellFArg_mem v n k hv hn hk'
    unfold ellFI maxIccI
    rw [dif_pos ⟨ellFArg v n k, hmem⟩]
    apply le_antisymm
    · exact Finset.le_sup' (fun r : ℕ =>
        1000 * min (n : ℤ) (2 * r) - 1943 * max (2 * r + 2 - (n : ℤ) - k) 0) hmem
    · exact Finset.sup'_le ⟨ellFArg v n k, hmem⟩ (fun r : ℕ =>
        1000 * min (n : ℤ) (2 * r) - 1943 * max (2 * r + 2 - (n : ℤ) - k) 0)
        (fun r hr => ellFArg_max v n k r hv hn hk' hr)

def ellSArgLo (v d0 n k : ℕ) : ℕ :=
  min (min v (n - 1)) (max 1 ((4 * d0 + n + k) / 4))

def ellSArgHi (v d0 n k : ℕ) : ℕ :=
  min (min v (n - 1)) (max 1 ((4 * d0 + n + k + 3) / 4))

def ellSITerm (d0 n k r : ℕ) : ℤ :=
  1000 * min (n : ℤ) (2 * r) - 1943 * max (4 * r - 4 * (d0 : ℤ) - n - k) 0

def ellSIFast (v d0 n k : ℕ) : ℤ :=
  if v = 0 ∨ n ≤ 1 then 0
  else max (ellSITerm d0 n k (ellSArgLo v d0 n k)) (ellSITerm d0 n k (ellSArgHi v d0 n k))

theorem ellSArgLo_mem (v d0 n k : ℕ) (hv : 0 < v) (hn : 2 ≤ n) :
    ellSArgLo v d0 n k ∈ Finset.Icc 1 (min v (n - 1)) := by
  simp only [Finset.mem_Icc, ellSArgLo]
  omega

theorem ellSArgHi_mem (v d0 n k : ℕ) (hv : 0 < v) (hn : 2 ≤ n) :
    ellSArgHi v d0 n k ∈ Finset.Icc 1 (min v (n - 1)) := by
  simp only [Finset.mem_Icc, ellSArgHi]
  omega

theorem ellSArg_max (v d0 n k r : ℕ) (hv : 0 < v) (hn : 2 ≤ n)
    (hr : r ∈ Finset.Icc 1 (min v (n - 1))) :
    ellSITerm d0 n k r ≤
      max (ellSITerm d0 n k (ellSArgLo v d0 n k)) (ellSITerm d0 n k (ellSArgHi v d0 n k)) := by
  simp only [Finset.mem_Icc] at hr
  by_cases h : r ≤ (4 * d0 + n + k) / 4
  · apply le_trans _ (le_max_left _ _)
    dsimp only [ellSITerm, ellSArgLo]
    omega
  · apply le_trans _ (le_max_right _ _)
    dsimp only [ellSITerm, ellSArgHi]
    omega

@[simp] theorem ellSIFast_correct (v d0 n k : ℕ) : ellSIFast v d0 n k = ellSI v d0 n k := by
  unfold ellSIFast
  split_ifs with he
  · unfold ellSI maxIccI
    have h : ¬(Finset.Icc 1 (min v (n - 1))).Nonempty := by
      simp only [Finset.nonempty_Icc]
      omega
    simp [h]
  · have hv : 0 < v := by omega
    have hn : 2 ≤ n := by omega
    have hlo := ellSArgLo_mem v d0 n k hv hn
    have hhi := ellSArgHi_mem v d0 n k hv hn
    unfold ellSI maxIccI
    rw [dif_pos ⟨ellSArgLo v d0 n k, hlo⟩]
    apply le_antisymm
    · exact max_le (Finset.le_sup' (ellSITerm d0 n k) hlo)
        (Finset.le_sup' (ellSITerm d0 n k) hhi)
    · exact Finset.sup'_le ⟨ellSArgLo v d0 n k, hlo⟩ (ellSITerm d0 n k)
        (fun r hr => ellSArg_max v d0 n k r hv hn hr)

end P2MSteinerCertificate

/- BadFaster.lean -/
namespace P2MSteinerCertificate
open ImprovedSteinerForest.Main.Certificate (Rule MenuRow menuRows)

def ellBigSIFast (v d0 : ℕ) : ℕ → ℕ → ℤ
  | 0, k => ell0I v 0 k
  | n + 1, k =>
    if n + 1 ≤ 3 then ell0I v (n + 1) k
    else if 2 * v + 2 ≤ n + 1 then 2000 * v
    else
      let base := max (max (ellFIFast v (n + 1) k) (ellSIFast v d0 (n + 1) k)) (ellBigSIFast v d0 n k)
      if n + 1 ≤ 2 * v then
        max base (min (min (1000 * ((n + 1 : ℕ) : ℤ)) (2000 * v))
          (lamI (n + 1) (max 1 (n + 1 - v)) + 1943 * k))
      else base

def beta1IFast : Rule → ℕ → ℕ → ℤ
  | .M, v, n =>
    max (max (max 0 (ellFIFast v n 0)) (if 3 ≤ n then ellFIFast v (n - 1) 1 else 0))
      (max (maxIccI 2 (min (2 * v + 1) (n - 2)) (fun a => ellPI v a 0 + ellFIFast v (n - a) 0))
        (maxIccI 2 (min (2 * v + 1) (n - 1)) (fun a => ellPI v a 1 + ellFIFast v (n + 1 - a) 1)))
  | .H, v, n =>
    max (max (max 0 (ell0I v n 0)) (if 3 ≤ n then ell0I v (n - 1) 1 else 0))
      (max (maxIccI 2 (min (2 * v + 1) (n - 2)) (fun a => ellPI v a 0 + ell0I v (n - a) 0))
        (maxIccI 2 (min (2 * v + 1) (n - 1)) (fun a => ellPI v a 1 + ell0I v (n + 1 - a) 1)))
  | .S d0, v, n =>
    if n ≤ 2 then 0 else max (max 0 (ellBigSIFast v d0 n 0)) (2000 - 1943 + ellBigSIFast v d0 (n - 1) 1)

@[simp] theorem ellBigSIFast_correct (v d0 n k : ℕ) :
    ellBigSIFast v d0 n k = ellBigSI v d0 n k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ellBigSIFast, ellBigSI]
    dsimp only
    split_ifs <;> simp [ih]

@[simp] theorem beta1IFast_correct (D : Rule) (v n : ℕ) :
    beta1IFast D v n = beta1I D v n := by
  cases D <;> simp [beta1IFast, beta1I]

def betaFaster (D : Rule) (v : ℕ) (κ : ℚ) (n : ℕ) : ℚ :=
  if n < 162 then max (toQ (beta1IFast D v n) - κ) (peak n (2 * v) (lamD D v) κ)
  else if lamD D v ≤ κ then max (beta1Inf D v - κ) (2 * lamD D v + 2 * v - 2 * κ)
  else ((lamD D v - κ) * n + 2 * v * (κ - 1)) / (lamD D v - 1)

@[simp] theorem betaFaster_correct (D : Rule) (v n : ℕ) (κ : ℚ) :
    betaFaster D v κ n = beta D v κ n := by
  simp [betaFaster, beta]

def cBFaster (n : ℕ) : ℚ :=
  ws - 2 * ε * wb + (-aHi - η + b * (2 - 2 / (n : ℚ))) * wr
    + ((if n = 2 then g - 1 else 0) + (if n = 3 then 4 * (g - 1) / 3 else 0)
        + (if 4 ≤ n then (3 * g - 4) / n else 0)) * wp
    - (menuRows.map (fun i => rowWeight i * betaFaster i.rule i.v i.κ n / ((i.u : ℚ) * n))).sum

@[simp] theorem cBFaster_correct (n : ℕ) : cBFaster n = cB n := by
  simp [cBFaster, cB]


end P2MSteinerCertificate

/- BadBound.lean -/
namespace P2MSteinerCertificate
open ImprovedSteinerForest.Main.Certificate (Rule MenuRow menuRows)

theorem maxIccI_le (lo hi : ℕ) (f : ℕ → ℤ) (B : ℤ) (hB : 0 ≤ B)
    (h : ∀ r ∈ Finset.Icc lo hi, f r ≤ B) : maxIccI lo hi f ≤ B := by
  unfold maxIccI
  split_ifs with he
  · exact Finset.sup'_le he f h
  · exact hB

theorem ellFI_le (v n k : ℕ) : ellFI v n k ≤ 2000 * v := by
  apply maxIccI_le
  · omega
  · intro r hr
    simp only [Finset.mem_Icc] at hr
    omega

theorem ellSI_le (v d0 n k : ℕ) : ellSI v d0 n k ≤ 2000 * v := by
  apply maxIccI_le
  · omega
  · intro r hr
    simp only [Finset.mem_Icc] at hr
    omega

theorem ellPI_le (v n k : ℕ) (hv : 1 ≤ v) (hk : k ≤ 1) : ellPI v n k ≤ 2000 * v := by
  unfold ellPI
  split_ifs <;> omega

theorem ell0I_le (v n k : ℕ) (hv : 2 ≤ v) (hk : k ≤ 1) : ell0I v n k ≤ 2000 * v := by
  unfold ell0I
  split_ifs <;> omega

theorem ellBigSI_le (v d0 n k : ℕ) (hv : 2 ≤ v) (hk : k ≤ 1) :
    ellBigSI v d0 n k ≤ 2000 * v := by
  induction n with
  | zero => exact ell0I_le v 0 k hv hk
  | succ n ih =>
    rw [ellBigSI]
    dsimp only
    split_ifs
    · exact ell0I_le v (n+1) k hv hk
    · exact le_rfl
    · have hF := ellFI_le v (n+1) k
      have hS := ellSI_le v d0 (n+1) k
      omega
    · have hF := ellFI_le v (n+1) k
      have hS := ellSI_le v d0 (n+1) k
      omega

def beta1TailI (D : Rule) (v : ℕ) : ℤ :=
  match D with
  | .M => 4000 * v
  | .H => 4000 * v
  | .S _ => 2000 * v + 57

theorem beta1I_le_tail (D : Rule) (v n : ℕ) (hv : 2 ≤ v) :
    beta1I D v n ≤ beta1TailI D v := by
  have hv1 : 1 ≤ v := by omega
  cases D with
  | M =>
    have hf0 := ellFI_le v n 0
    have hf1 := ellFI_le v (n-1) 1
    have h0 : maxIccI 2 (min (2*v+1) (n-2))
        (fun a => ellPI v a 0 + ellFI v (n-a) 0) ≤ 4000 * v := by
      apply maxIccI_le
      · omega
      · intro a ha
        have := ellPI_le v a 0 hv1 (by omega)
        have := ellFI_le v (n-a) 0
        omega
    have h1 : maxIccI 2 (min (2*v+1) (n-1))
        (fun a => ellPI v a 1 + ellFI v (n+1-a) 1) ≤ 4000 * v := by
      apply maxIccI_le
      · omega
      · intro a ha
        have := ellPI_le v a 1 hv1 (by omega)
        have := ellFI_le v (n+1-a) 1
        omega
    simp only [beta1I, beta1TailI]
    split_ifs <;> omega
  | H =>
    have hf0 := ell0I_le v n 0 hv (by omega)
    have hf1 := ell0I_le v (n-1) 1 hv (by omega)
    have h0 : maxIccI 2 (min (2*v+1) (n-2))
        (fun a => ellPI v a 0 + ell0I v (n-a) 0) ≤ 4000 * v := by
      apply maxIccI_le
      · omega
      · intro a ha
        have := ellPI_le v a 0 hv1 (by omega)
        have := ell0I_le v (n-a) 0 hv (by omega)
        omega
    have h1 : maxIccI 2 (min (2*v+1) (n-1))
        (fun a => ellPI v a 1 + ell0I v (n+1-a) 1) ≤ 4000 * v := by
      apply maxIccI_le
      · omega
      · intro a ha
        have := ellPI_le v a 1 hv1 (by omega)
        have := ell0I_le v (n+1-a) 1 hv (by omega)
        omega
    simp only [beta1I, beta1TailI]
    split_ifs <;> omega
  | S d0 =>
    have h0 := ellBigSI_le v d0 n 0 hv (by omega)
    have h1 := ellBigSI_le v d0 (n-1) 1 hv (by omega)
    simp only [beta1I, beta1TailI]
    split_ifs <;> omega

theorem toQ_mono {a b : ℤ} (h : a ≤ b) : toQ a ≤ toQ b := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num : (0:ℚ) ≤ 1000)

def betaFastest (D : Rule) (v : ℕ) (κ : ℚ) (n : ℕ) : ℚ :=
  if 2 ≤ v ∧ n < 162 then
    let p := peak n (2 * v) (lamD D v) κ
    if toQ (beta1TailI D v) - κ ≤ p then p
    else max (toQ (beta1IFast D v n) - κ) p
  else betaFaster D v κ n

@[simp] theorem betaFastest_correct (D : Rule) (v n : ℕ) (κ : ℚ) :
    betaFastest D v κ n = beta D v κ n := by
  unfold betaFastest
  split_ifs with h
  · dsimp only
    split_ifs with h'
    · have hbound := toQ_mono (beta1I_le_tail D v n h.1)
      simp only [beta1I_correct] at hbound
      rw [beta, if_pos h.2, max_eq_right]
      exact (sub_le_sub_right hbound κ).trans h'
    · simp [beta, h.2]
  · exact betaFaster_correct D v n κ

def cBFastest (n : ℕ) : ℚ :=
  ws - 2 * ε * wb + (-aHi - η + b * (2 - 2 / (n : ℚ))) * wr
    + ((if n = 2 then g - 1 else 0) + (if n = 3 then 4 * (g - 1) / 3 else 0)
        + (if 4 ≤ n then (3 * g - 4) / n else 0)) * wp
    - (menuRows.map (fun i => rowWeight i * betaFastest i.rule i.v i.κ n / ((i.u : ℚ) * n))).sum

@[simp] theorem cBFastest_correct (n : ℕ) : cBFastest n = cB n := by
  simp [cBFastest, cB]

end P2MSteinerCertificate

/- BadScaled.lean -/
namespace P2MSteinerCertificate
open ImprovedSteinerForest.Main.Certificate (Rule MenuRow menuRows)

def badL : ℕ := 182009496223059194317572945

def lamDN : Rule → ℕ → ℕ
  | .M, v => 2 * v
  | .H, v => 2 * v
  | .S _, _ => 2

@[simp] theorem lamDN_cast (D : Rule) (v : ℕ) : (lamDN D v : ℚ) = lamD D v := by
  cases D <;> simp [lamDN, lamD]

theorem lamDN_ge_two (D : Rule) (v : ℕ) (hv : 1 ≤ v) : 2 ≤ lamDN D v := by
  cases D <;> simp only [lamDN] <;> omega

def scaleQ (L : ℕ) (z : ℤ) : ℚ := z / (1000 * L)

@[simp] theorem scaleQ_max (L : ℕ) (a b : ℤ) :
    scaleQ L (max a b) = max (scaleQ L a) (scaleQ L b) := by
  simp only [scaleQ, Int.cast_max]
  exact (max_div_div_right (by positivity : (0 : ℚ) ≤ 1000 * L) _ _).symm

theorem scaleQ_mul (L : ℕ) (hL : 0 < L) (a : ℤ) : scaleQ L ((L : ℤ) * a) = toQ a := by
  have hLQ : (L : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hL
  simp only [scaleQ, toQ, Int.cast_mul, Int.cast_natCast]
  field_simp

theorem peak_closed (n : ℕ) (b l k : ℚ) (hl : 1 < l) :
    peak n b l k =
      if l ≤ k ∨ (n : ℚ) ≤ b + 2 * (l - 1) then min ((n : ℚ) + 2) (2*l+b) - 2*k
      else ((l-k)*(n:ℚ)+b*(k-1))/(l-1) := by
  have hd : 0 < l - 1 := sub_pos.mpr hl
  have hd0 : l - 1 ≠ 0 := ne_of_gt hd
  by_cases h : l ≤ k
  · simp [peak, h, mul_comm]
  · by_cases hn : (n : ℚ) ≤ b + 2 * (l - 1)
    · have ht : ((n : ℚ)-b)/(l-1) ≤ 2 := (div_le_iff₀ hd).mpr (by linarith)
      rw [if_pos (Or.inr hn)]
      simp [peak, h, max_eq_left ht, mul_comm]
    · have ht : 2 ≤ ((n : ℚ)-b)/(l-1) := (le_div_iff₀ hd).mpr (by linarith)
      have heq : (n : ℚ) + ((n : ℚ)-b)/(l-1) = l*(((n : ℚ)-b)/(l-1))+b := by
        field_simp
        ring
      simp only [peak, h, if_false, hn, or_self, max_eq_right ht, ← heq, min_self]
      field_simp
      ring

def peakScaledI (D : Rule) (v : ℕ) (k : ℤ) (n : ℕ) : ℤ :=
  let l := lamDN D v
  if 1000 * (l : ℤ) ≤ k ∨ n ≤ 2 * v + 2 * (l - 1) then
    (badL : ℤ) * (min (1000 * ((n : ℤ) + 2)) (2000 * l + 2000 * v) - 2 * k)
  else ((badL / (l - 1) : ℕ) : ℤ) *
    ((1000 * (l : ℤ) - k) * n + 2 * v * (k - 1000))

theorem peakScaledI_correct (D : Rule) (v n : ℕ) (k : ℤ)
    (hv : 1 ≤ v) (hdiv : lamDN D v - 1 ∣ badL) :
    scaleQ badL (peakScaledI D v k n) = peak n (2*v) (lamD D v) ((k : ℚ)/1000) := by
  have hl := lamDN_ge_two D v hv
  have hl0 : (lamDN D v : ℚ) - 1 ≠ 0 := by exact_mod_cast (by omega : (lamDN D v : ℤ) - 1 ≠ 0)
  have hcast : ((lamDN D v - 1 : ℕ) : ℚ) = (lamDN D v : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hden : ((lamDN D v - 1 : ℕ) : ℚ) ≠ 0 := by rw [hcast]; exact hl0
  have hkiff : (lamDN D v : ℚ) ≤ (k : ℚ)/1000 ↔ 1000*(lamDN D v : ℤ) ≤ k := by
    rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 1000)]
    norm_cast
    omega
  have hniff : (n : ℚ) ≤ 2*v+2*((lamDN D v : ℚ)-1) ↔ n ≤ 2*v+2*(lamDN D v-1) := by
    rw [← hcast]
    exact_mod_cast Iff.rfl
  rw [← lamDN_cast, peak_closed n (2*v) (lamDN D v) ((k : ℚ)/1000) (by exact_mod_cast (by omega : 1 < lamDN D v))]
  simp only [hkiff, hniff]
  unfold peakScaledI
  dsimp only
  split_ifs
  · rw [scaleQ_mul badL (by norm_num [badL])]
    simp only [toQ, Int.cast_sub, Int.cast_min, Int.cast_mul, Int.cast_add,
      Int.cast_ofNat, Int.cast_natCast]
    rw [sub_div, ← min_div_div_right (by norm_num : (0:ℚ) ≤ 1000)]
    congr 1
    · congr 1 <;> ring
    · ring
  · simp only [scaleQ, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
      Int.cast_add, Nat.cast_div hdiv hden, hcast]
    have hLQ : (badL : ℚ) ≠ 0 := by norm_num [badL]
    field_simp

@[simp] theorem beta1TailI_correct (D : Rule) (v : ℕ) : toQ (beta1TailI D v) = beta1Inf D v := by
  cases D <;> simp [beta1TailI, beta1Inf, toQ, g] <;> ring

def betaScaledI (D : Rule) (v : ℕ) (k : ℤ) (n : ℕ) : ℤ :=
  if n < 162 then
    let p := peakScaledI D v k n
    if 2 ≤ v ∧ (badL : ℤ) * (beta1TailI D v - k) ≤ p then p
    else max ((badL : ℤ) * (beta1IFast D v n - k)) p
  else if 1000 * (lamDN D v : ℤ) ≤ k then
    max ((badL : ℤ) * (beta1TailI D v - k))
      ((badL : ℤ) * (2000 * lamDN D v + 2000 * v - 2 * k))
  else ((badL / (lamDN D v - 1) : ℕ) : ℤ) *
    ((1000 * (lamDN D v : ℤ) - k) * n + 2 * v * (k - 1000))

theorem betaScaledI_small (D : Rule) (v n : ℕ) (k : ℤ) (hn : n < 162) :
    betaScaledI D v k n = max ((badL : ℤ) * (beta1IFast D v n - k)) (peakScaledI D v k n) := by
  rw [betaScaledI, if_pos hn]
  dsimp only
  split_ifs with h
  · symm
    apply max_eq_right
    calc
      (badL : ℤ) * (beta1IFast D v n - k) ≤ (badL : ℤ) * (beta1TailI D v - k) := by
        apply mul_le_mul_of_nonneg_left
        · rw [beta1IFast_correct]
          exact sub_le_sub_right (beta1I_le_tail D v n h.1) k
        · exact Nat.cast_nonneg badL
      _ ≤ peakScaledI D v k n := h.2
  · rfl

theorem betaScaledI_correct (D : Rule) (v n : ℕ) (k : ℤ)
    (hv : 1 ≤ v) (hdiv : lamDN D v - 1 ∣ badL) :
    scaleQ badL (betaScaledI D v k n) = beta D v ((k : ℚ)/1000) n := by
  have hL : 0 < badL := by norm_num [badL]
  have hl := lamDN_ge_two D v hv
  have hl0 : (lamDN D v : ℚ) - 1 ≠ 0 := by exact_mod_cast (by omega : (lamDN D v : ℤ) - 1 ≠ 0)
  have hcast : ((lamDN D v - 1 : ℕ) : ℚ) = (lamDN D v : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hden : ((lamDN D v - 1 : ℕ) : ℚ) ≠ 0 := by rw [hcast]; exact hl0
  have hkiff : (lamDN D v : ℚ) ≤ (k : ℚ)/1000 ↔ 1000*(lamDN D v : ℤ) ≤ k := by
    rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 1000)]
    norm_cast
    omega
  by_cases hn : n < 162
  · rw [betaScaledI_small D v n k hn, scaleQ_max, scaleQ_mul badL hL,
      toQ_sub, beta1IFast_correct, beta1I_correct, peakScaledI_correct D v n k hv hdiv]
    simp [beta, hn, toQ]
  · simp only [betaScaledI, beta, hn, if_false, ← lamDN_cast, hkiff]
    split_ifs
    · rw [scaleQ_max, scaleQ_mul badL hL, scaleQ_mul badL hL,
        toQ_sub, beta1TailI_correct]
      congr 1
      simp only [toQ, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
      ring
    · simp only [scaleQ, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
        Int.cast_add, Nat.cast_div hdiv hden, hcast]
      have hLQ : (badL : ℚ) ≠ 0 := by norm_num [badL]
      field_simp

def menuChargeI (i : MenuRow) : ℤ := i.κ.num * ((1000 / i.κ.den : ℕ) : ℤ)

theorem menu_scaled_valid (i : MenuRow) (hi : i ∈ menuRows) :
    1 ≤ i.v ∧ lamDN i.rule i.v - 1 ∣ badL ∧ (menuChargeI i : ℚ) / 1000 = i.κ := by
  have h : menuRows.all (fun i => decide (1 ≤ i.v ∧ lamDN i.rule i.v - 1 ∣ badL ∧
      (menuChargeI i : ℚ) / 1000 = i.κ)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h i hi)

def menuBetaI (i : MenuRow) (n : ℕ) : ℤ := betaScaledI i.rule i.v (menuChargeI i) n

theorem menuBetaI_correct (i : MenuRow) (hi : i ∈ menuRows) (n : ℕ) :
    (menuBetaI i n : ℚ) / (1000 * badL) = beta i.rule i.v i.κ n := by
  obtain ⟨hv, hd, hk⟩ := menu_scaled_valid i hi
  change scaleQ badL (betaScaledI i.rule i.v (menuChargeI i) n) = _
  rw [betaScaledI_correct i.rule i.v n (menuChargeI i) hv hd, hk]

end P2MSteinerCertificate

/- BadNumerator.lean -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace P2MSteinerCertificate
open ImprovedSteinerForest.Main.Certificate (Rule MenuRow menuRows)

def badLinearNum (n : ℕ) : ℤ := 2424266720 * (n : ℤ) - 5222390058

def badPairNum (n : ℕ) : ℤ :=
  (if n = 2 then 1886 else 0) + (if n = 3 then 3772 else 0) +
    (if 4 ≤ n then 1829 else 0)

def badMenuNum (betaInt : MenuRow → ℕ → ℤ) (i : MenuRow) (n : ℕ) : ℤ :=
  (i.num : ℤ) * ((360360 / i.u : ℕ) : ℤ) * betaInt i n

def badNum (L : ℕ) (betaInt : MenuRow → ℕ → ℤ) (n : ℕ) : ℤ :=
  100 * (L : ℤ) * 360360 * n * (10000 * 10 ^ 8 - 2 * 6005367 * 97657180068683) +
    (L : ℤ) * 360360 * 66198579034854 * badLinearNum n +
    10 ^ 7 * (L : ℤ) * 360360 * 5207525337555 * badPairNum n -
    10 ^ 7 * (menuRows.map (fun i => badMenuNum betaInt i n)).sum

def badDen (L n : ℕ) : ℚ := 10 ^ 24 * (L : ℚ) * 360360 * (n : ℚ)

theorem badLinearNum_correct (n : ℕ) (hn : 0 < n) :
    (badLinearNum n : ℚ) / (10 ^ 10 * (n : ℚ)) =
      -aHi - η + b * (2 - 2 / (n : ℚ)) := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp only [badLinearNum, aHi, η, b, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, Int.cast_ofNat]
  field_simp
  ring

theorem badPairNum_correct (n : ℕ) (hn : 0 < n) :
    (badPairNum n : ℚ) / (1000 * (n : ℚ)) =
      (if n = 2 then g - 1 else 0) + (if n = 3 then 4 * (g - 1) / 3 else 0) +
        (if 4 ≤ n then (3 * g - 4) / (n : ℚ) else 0) := by
  by_cases h2 : n = 2
  · subst n
    norm_num [badPairNum, g]
  · by_cases h3 : n = 3
    · subst n
      norm_num [badPairNum, g]
    · by_cases h4 : 4 ≤ n
      · simp only [badPairNum, h2, h3, h4, if_false, if_true, zero_add, Int.cast_ofNat]
        norm_num [g]
        ring
      · simp [badPairNum, h2, h3, h4]

theorem badMenu_u_valid (i : MenuRow) (hi : i ∈ menuRows) :
    0 < i.u ∧ i.u ∣ 360360 := by
  have h : menuRows.all (fun i => decide (0 < i.u ∧ i.u ∣ 360360)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h i hi)

theorem badMenuNum_correct (L : ℕ) (hL : 0 < L)
    (betaInt : MenuRow → ℕ → ℤ) (i : MenuRow) (hi : i ∈ menuRows)
    (n : ℕ) (hn : 0 < n)
    (hβ : (betaInt i n : ℚ) / (1000 * (L : ℚ)) = beta i.rule i.v i.κ n) :
    (badMenuNum betaInt i n : ℚ) =
      (10 ^ 17 * (L : ℚ) * 360360 * (n : ℚ)) *
        (rowWeight i * beta i.rule i.v i.κ n / ((i.u : ℚ) * n)) := by
  have hu := badMenu_u_valid i hi
  have huQ : (i.u : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hu.1)
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hLQ : (L : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
  rw [← hβ]
  simp only [badMenuNum, Int.cast_mul, Int.cast_natCast,
    Nat.cast_div hu.2 huQ, Nat.cast_ofNat, rowWeight]
  field_simp
  ring

theorem badMenuSumNum_correct (L : ℕ) (hL : 0 < L)
    (betaInt : MenuRow → ℕ → ℤ) (n : ℕ) (hn : 0 < n)
    (hβ : ∀ i ∈ menuRows,
      (betaInt i n : ℚ) / (1000 * (L : ℚ)) = beta i.rule i.v i.κ n) :
    ((menuRows.map (fun i => badMenuNum betaInt i n)).sum : ℚ) =
      (10 ^ 17 * (L : ℚ) * 360360 * (n : ℚ)) *
        (menuRows.map (fun i =>
          rowWeight i * beta i.rule i.v i.κ n / ((i.u : ℚ) * n))).sum := by
  simp only [Int.cast_list_sum, List.map_map, Function.comp_def]
  have hm : menuRows.map (fun i => (badMenuNum betaInt i n : ℚ)) =
      menuRows.map (fun i => (10 ^ 17 * (L : ℚ) * 360360 * (n : ℚ)) *
        (rowWeight i * beta i.rule i.v i.κ n / ((i.u : ℚ) * n))) := by
    apply List.map_congr_left
    intro i hi
    exact badMenuNum_correct L hL betaInt i hi n hn (hβ i hi)
  rw [hm, List.sum_map_mul_left]

theorem badNum_correct (L : ℕ) (hL : 0 < L)
    (betaInt : MenuRow → ℕ → ℤ) (n : ℕ) (hn : 0 < n)
    (hβ : ∀ i ∈ menuRows,
      (betaInt i n : ℚ) / (1000 * (L : ℚ)) = beta i.rule i.v i.κ n) :
    (badNum L betaInt n : ℚ) / badDen L n = cB n := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hLQ : (L : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
  simp only [badNum, badDen, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
  rw [badMenuSumNum_correct L hL betaInt n hn hβ]
  unfold cB
  rw [← badLinearNum_correct n hn, ← badPairNum_correct n hn]
  simp only [ws, ε, wb, wr, wp]
  field_simp
  ring

theorem badDen_pos (L n : ℕ) (hL : 0 < L) (hn : 0 < n) : 0 < badDen L n := by
  unfold badDen
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hLQ : (0 : ℚ) < L := by exact_mod_cast hL
  exact mul_pos (mul_pos (mul_pos (by norm_num) hLQ) (by norm_num)) hnQ

end P2MSteinerCertificate

/- BadSClosed.lean -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace P2MSteinerCertificate
open ImprovedSteinerForest.Main.Certificate (Rule MenuRow menuRows)

theorem ellFI_le_n (v n k : ℕ) : ellFI v n k ≤ 1000 * n := by
  apply maxIccI_le
  · omega
  · intro r hr
    omega

theorem ellSI_le_n (v d0 n k : ℕ) : ellSI v d0 n k ≤ 1000 * n := by
  apply maxIccI_le
  · omega
  · intro r hr
    omega

theorem ell0I_le_n (v n k : ℕ) (hk : k ≤ 1) : ell0I v n k ≤ 1000 * n := by
  unfold ell0I
  split_ifs <;> omega

theorem ellBigSI_le_n (v d0 n k : ℕ) (hk : k ≤ 1) :
    ellBigSI v d0 n k ≤ 1000 * n := by
  induction n with
  | zero => exact ell0I_le_n v 0 k hk
  | succ n ih =>
    rw [ellBigSI]
    dsimp only
    split_ifs
    · exact ell0I_le_n v (n + 1) k hk
    · omega
    · have hF := ellFI_le_n v (n + 1) k
      have hS := ellSI_le_n v d0 (n + 1) k
      omega
    · have hF := ellFI_le_n v (n + 1) k
      have hS := ellSI_le_n v d0 (n + 1) k
      omega

theorem ellSI_eq_cap (v d0 n k : ℕ) (hv : 2 ≤ v) (hd : v ≤ d0 + 1)
    (hn : 4 ≤ n) : ellSI v d0 n k = 1000 * min (n : ℤ) (2 * v) := by
  apply le_antisymm
  · have hN := ellSI_le_n v d0 n k
    have hV := ellSI_le v d0 n k
    omega
  · have hr : min v (n - 1) ∈ Finset.Icc 1 (min v (n - 1)) := by
      simp only [Finset.mem_Icc]
      omega
    have heval :
        1000 * min (n : ℤ) (2 * (min v (n - 1) : ℕ)) -
          1943 * max (4 * (min v (n - 1) : ℕ) - 4 * (d0 : ℤ) - n - k) 0 =
            1000 * min (n : ℤ) (2 * v) := by
      omega
    unfold ellSI maxIccI
    rw [dif_pos ⟨min v (n - 1), hr⟩]
    rw [← heval]
    exact Finset.le_sup' (fun r : ℕ =>
      1000 * min (n : ℤ) (2 * r) - 1943 * max (4 * r - 4 * (d0 : ℤ) - n - k) 0) hr

theorem ellBigSI_eq_cap (v d0 n k : ℕ) (hv : 2 ≤ v) (hd : v ≤ d0 + 1)
    (hn : 4 ≤ n) (hk : k ≤ 1) : ellBigSI v d0 n k = 1000 * min (n : ℤ) (2 * v) := by
  apply le_antisymm
  · have hN := ellBigSI_le_n v d0 n k hk
    have hV := ellBigSI_le v d0 n k hv hk
    omega
  · cases n with
    | zero => omega
    | succ n =>
      rw [ellBigSI]
      dsimp only
      split_ifs
      · omega
      · omega
      · have hS := ellSI_eq_cap v d0 (n + 1) k hv hd hn
        omega
      · have hS := ellSI_eq_cap v d0 (n + 1) k hv hd hn
        omega

def ellBigSIClosed (v d0 n k : ℕ) : ℤ :=
  if 2 ≤ v ∧ v ≤ d0 + 1 ∧ 4 ≤ n ∧ k ≤ 1 then 1000 * min (n : ℤ) (2 * v)
  else ellBigSIFast v d0 n k

@[simp] theorem ellBigSIClosed_correct (v d0 n k : ℕ) :
    ellBigSIClosed v d0 n k = ellBigSI v d0 n k := by
  unfold ellBigSIClosed
  split_ifs with h
  · exact (ellBigSI_eq_cap v d0 n k h.1 h.2.1 h.2.2.1 h.2.2.2).symm
  · exact ellBigSIFast_correct v d0 n k

def beta1IClosed : Rule → ℕ → ℕ → ℤ
  | .M, v, n => beta1IFast .M v n
  | .H, v, n => beta1IFast .H v n
  | .S d0, v, n =>
    if n ≤ 2 then 0 else max (max 0 (ellBigSIClosed v d0 n 0))
      (2000 - 1943 + ellBigSIClosed v d0 (n - 1) 1)

@[simp] theorem beta1IClosed_correct (D : Rule) (v n : ℕ) :
    beta1IClosed D v n = beta1I D v n := by
  cases D <;> simp only [beta1IClosed, beta1IFast_correct, beta1I, ellBigSIClosed_correct]

def betaScaledISClosed (D : Rule) (v : ℕ) (k : ℤ) (n : ℕ) : ℤ :=
  if n < 162 then
    let p := peakScaledI D v k n
    if 2 ≤ v ∧ (badL : ℤ) * (beta1TailI D v - k) ≤ p then p
    else max ((badL : ℤ) * (beta1IClosed D v n - k)) p
  else if 1000 * (lamDN D v : ℤ) ≤ k then
    max ((badL : ℤ) * (beta1TailI D v - k))
      ((badL : ℤ) * (2000 * lamDN D v + 2000 * v - 2 * k))
  else ((badL / (lamDN D v - 1) : ℕ) : ℤ) *
    ((1000 * (lamDN D v : ℤ) - k) * n + 2 * v * (k - 1000))

@[simp] theorem betaScaledISClosed_correct (D : Rule) (v n : ℕ) (k : ℤ) :
    betaScaledISClosed D v k n = betaScaledI D v k n := by
  simp only [betaScaledISClosed, betaScaledI, beta1IClosed_correct, beta1IFast_correct]

def menuBetaISClosed (i : MenuRow) (n : ℕ) : ℤ :=
  betaScaledISClosed i.rule i.v (menuChargeI i) n

@[simp] theorem menuBetaISClosed_correct (i : MenuRow) (n : ℕ) :
    menuBetaISClosed i n = menuBetaI i n := by
  simp only [menuBetaISClosed, menuBetaI, betaScaledISClosed_correct]

theorem menuBetaISClosed_cast (i : MenuRow) (hi : i ∈ menuRows) (n : ℕ) :
    (menuBetaISClosed i n : ℚ) / (1000 * badL) = beta i.rule i.v i.κ n := by
  rw [menuBetaISClosed_correct]
  exact menuBetaI_correct i hi n

end P2MSteinerCertificate


/- FastOuter.lean -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace P2MSteinerCertificate

theorem ellFIFast_zero_formula (v m : ℕ) (hv : 2 ≤ v) (hm : 2 ≤ m) :
    ellFIFast v m 0 = if m = 2 then -1886 else
      min (2000 * (v : ℤ)) (1000 * m - 2000 - 943 * (m % 2 : ℕ)) := by
  rw [ellFIFast, if_neg (by omega), if_neg (by omega)]
  dsimp only [ellFArg]
  split_ifs <;> omega

theorem ellFIFast_one_formula (v m : ℕ) (hv : 2 ≤ v) (hm : 2 ≤ m) :
    ellFIFast v m 1 = min (2000 * (v : ℤ))
      (1000 * m - 1943 + 943 * (m % 2 : ℕ)) := by
  rw [ellFIFast, if_neg (by omega), if_neg (by omega)]
  dsimp only [ellFArg]
  omega

theorem ellFIFast_mono (v m₀ m₁ k : ℕ) (hv : 2 ≤ v) (hm : 2 ≤ m₀)
    (hmm : m₀ ≤ m₁) (hk : k ≤ 1) : ellFIFast v m₀ k ≤ ellFIFast v m₁ k := by
  by_cases heq : m₀ = m₁
  · subst m₁
    exact le_rfl
  have hlt : m₀ < m₁ := by omega
  have hm₁ : 2 ≤ m₁ := by omega
  have hkk : k = 0 ∨ k = 1 := by omega
  rcases hkk with rfl | rfl
  · rw [ellFIFast_zero_formula v m₀ hv hm, ellFIFast_zero_formula v m₁ hv hm₁]
    split_ifs <;> omega
  · rw [ellFIFast_one_formula v m₀ hv hm, ellFIFast_one_formula v m₁ hv hm₁]
    omega

theorem ellFIFast_lipschitz (v m₀ m₁ k : ℕ) (hv : 2 ≤ v) (hm : 2 ≤ m₀)
    (hmm : m₀ ≤ m₁) (hk : k ≤ 1) :
    ellFIFast v m₁ k - ellFIFast v m₀ k ≤ 1943 * ((m₁ : ℤ) - m₀) := by
  have hm₁ : 2 ≤ m₁ := by omega
  have hkk : k = 0 ∨ k = 1 := by omega
  rcases hkk with rfl | rfl
  · rw [ellFIFast_zero_formula v m₀ hv hm, ellFIFast_zero_formula v m₁ hv hm₁]
    split_ifs <;> omega
  · rw [ellFIFast_one_formula v m₀ hv hm, ellFIFast_one_formula v m₁ hv hm₁]
    omega

theorem ell0I_mono (v m₀ m₁ k : ℕ) (hv : 2 ≤ v) (hm : 2 ≤ m₀)
    (hmm : m₀ ≤ m₁) (hk : k ≤ 1) : ell0I v m₀ k ≤ ell0I v m₁ k := by
  unfold ell0I
  split_ifs <;> omega

theorem ell0I_lipschitz (v m₀ m₁ k : ℕ) (hv : 2 ≤ v) (hm : 2 ≤ m₀)
    (hmm : m₀ ≤ m₁) (hk : k ≤ 1) :
    ell0I v m₁ k - ell0I v m₀ k ≤ 2943 * ((m₁ : ℤ) - m₀) := by
  unfold ell0I
  split_ifs <;> omega

theorem ellPI_small (v a k : ℕ) (hv : 2 ≤ v) (ha : 2 ≤ a) (ha' : a ≤ v + 1) :
    ellPI v a k ≤ ellPI v 2 k := by
  rw [ellPI, if_pos ha', ellPI, if_pos (by omega)]
  omega

theorem ellPI_slope_M (v a b k : ℕ) (hv : 2 ≤ v) (ha : v+1 < a)
    (hab : a ≤ b) (hb : b ≤ 2*v+1) (hk : k ≤ 1) :
    1943 * ((b : ℤ)-a) ≤ ellPI v b k - ellPI v a k := by
  rw [ellPI, if_neg (by omega), ellPI, if_neg (by omega)]
  omega

theorem ellPI_slope_H (v a b k : ℕ) (hv : 2 ≤ v) (ha : v+1 < a)
    (hab : a ≤ b) (hb : b ≤ 2*v) (hk : k ≤ 1) :
    2943 * ((b : ℤ)-a) ≤ ellPI v b k - ellPI v a k := by
  rw [ellPI, if_neg (by omega), ellPI, if_neg (by omega)]
  omega

theorem pairM_endpoints (v N k a A : ℕ) (hv : 2 ≤ v) (hN : 4 ≤ N)
    (hk : k ≤ 1) (hA : A = min (2*v+1) (N-2)) (ha : a ∈ Finset.Icc 2 A) :
    ellPI v a k + ellFIFast v (N-a) k ≤
      max (ellPI v 2 k + ellFIFast v (N-2) k) (ellPI v A k + ellFIFast v (N-A) k) := by
  simp only [Finset.mem_Icc] at ha
  have hA₂ : 2 ≤ A := by omega
  have hmA : 2 ≤ N-A := by omega
  have hma : 2 ≤ N-a := by omega
  by_cases has : a ≤ v+1
  · have hp := ellPI_small v a k hv ha.1 has
    have hf := ellFIFast_mono v (N-a) (N-2) k hv hma (by omega) hk
    apply le_trans ?_ (le_max_left _ _)
    omega
  · have hp := ellPI_slope_M v a A k hv (by omega) ha.2 (by omega) hk
    have hf := ellFIFast_lipschitz v (N-A) (N-a) k hv hmA (by omega) hk
    have heq : ((N-a : ℕ) : ℤ) - (N-A : ℕ) = (A : ℤ)-a := by omega
    rw [heq] at hf
    apply le_trans ?_ (le_max_right _ _)
    omega

theorem pairH_endpoints (v N k a A : ℕ) (hv : 2 ≤ v) (hN : 4 ≤ N)
    (hk : k ≤ 1) (hA : A = min (2*v+1) (N-2)) (ha : a ∈ Finset.Icc 2 A) :
    ellPI v a k + ell0I v (N-a) k ≤
      max (max (ellPI v 2 k + ell0I v (N-2) k)
        (ellPI v (min (2*v) A) k + ell0I v (N-min (2*v) A) k))
        (ellPI v A k + ell0I v (N-A) k) := by
  simp only [Finset.mem_Icc] at ha
  have hA₂ : 2 ≤ A := by omega
  have hmA : 2 ≤ N-A := by omega
  have hma : 2 ≤ N-a := by omega
  by_cases has : a ≤ v+1
  · have hp := ellPI_small v a k hv ha.1 has
    have hf := ell0I_mono v (N-a) (N-2) k hv hma (by omega) hk
    apply le_trans ?_ (le_trans (le_max_left _ _) (le_max_left _ _))
    omega
  · by_cases haV : a ≤ 2*v
    · have hp := ellPI_slope_H v a (min (2*v) A) k hv (by omega) (by omega) (by omega) hk
      have hf := ell0I_lipschitz v (N-min (2*v) A) (N-a) k hv (by omega) (by omega) hk
      have heq : ((N-a : ℕ) : ℤ) - (N-min (2*v) A : ℕ) = (min (2*v) A : ℕ)- (a : ℤ) := by omega
      rw [heq] at hf
      apply le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
      omega
    · have hae : a = A := by omega
      subst a
      exact le_max_right _ _

end P2MSteinerCertificate


/- BadEndpoints.lean -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace P2MSteinerCertificate
open ImprovedSteinerForest.Main.Certificate (Rule MenuRow menuRows)

def pairMaxM (v N k : ℕ) : ℤ :=
  let A := min (2*v+1) (N-2)
  if 2 ≤ v ∧ 4 ≤ N ∧ k ≤ 1 then
    max (ellPI v 2 k + ellFIFast v (N-2) k) (ellPI v A k + ellFIFast v (N-A) k)
  else maxIccI 2 A (fun a => ellPI v a k + ellFIFast v (N-a) k)

@[simp] theorem pairMaxM_correct (v N k : ℕ) :
    pairMaxM v N k = maxIccI 2 (min (2*v+1) (N-2))
      (fun a => ellPI v a k + ellFIFast v (N-a) k) := by
  unfold pairMaxM
  dsimp only
  split_ifs with h
  · have h₂ : 2 ∈ Finset.Icc 2 (min (2*v+1) (N-2)) := by
      simp only [Finset.mem_Icc]
      omega
    have hA : min (2*v+1) (N-2) ∈ Finset.Icc 2 (min (2*v+1) (N-2)) := by
      simp only [Finset.mem_Icc]
      omega
    unfold maxIccI
    rw [dif_pos ⟨2,h₂⟩]
    apply le_antisymm
    · exact max_le
        (Finset.le_sup' (fun a : ℕ => ellPI v a k + ellFIFast v (N-a) k) h₂)
        (Finset.le_sup' (fun a : ℕ => ellPI v a k + ellFIFast v (N-a) k) hA)
    · apply Finset.sup'_le
      intro a ha
      exact pairM_endpoints v N k a (min (2*v+1) (N-2)) h.1 h.2.1 h.2.2 rfl ha
  · rfl

def pairMaxH (v N k : ℕ) : ℤ :=
  let A := min (2*v+1) (N-2)
  if 2 ≤ v ∧ 4 ≤ N ∧ k ≤ 1 then
    max (max (ellPI v 2 k + ell0I v (N-2) k)
      (ellPI v (min (2*v) A) k + ell0I v (N-min (2*v) A) k))
      (ellPI v A k + ell0I v (N-A) k)
  else maxIccI 2 A (fun a => ellPI v a k + ell0I v (N-a) k)

@[simp] theorem pairMaxH_correct (v N k : ℕ) :
    pairMaxH v N k = maxIccI 2 (min (2*v+1) (N-2))
      (fun a => ellPI v a k + ell0I v (N-a) k) := by
  unfold pairMaxH
  dsimp only
  split_ifs with h
  · have h₂ : 2 ∈ Finset.Icc 2 (min (2*v+1) (N-2)) := by
      simp only [Finset.mem_Icc]
      omega
    have hA : min (2*v+1) (N-2) ∈ Finset.Icc 2 (min (2*v+1) (N-2)) := by
      simp only [Finset.mem_Icc]
      omega
    have hB : min (2*v) (min (2*v+1) (N-2)) ∈ Finset.Icc 2 (min (2*v+1) (N-2)) := by
      simp only [Finset.mem_Icc]
      omega
    unfold maxIccI
    rw [dif_pos ⟨2,h₂⟩]
    apply le_antisymm
    · exact max_le (max_le
        (Finset.le_sup' (fun a : ℕ => ellPI v a k + ell0I v (N-a) k) h₂)
        (Finset.le_sup' (fun a : ℕ => ellPI v a k + ell0I v (N-a) k) hB))
        (Finset.le_sup' (fun a : ℕ => ellPI v a k + ell0I v (N-a) k) hA)
    · apply Finset.sup'_le
      intro a ha
      exact pairH_endpoints v N k a (min (2*v+1) (N-2)) h.1 h.2.1 h.2.2 rfl ha
  · rfl

def beta1IEndpoints : Rule → ℕ → ℕ → ℤ
  | .M, v, n =>
    max (max (max 0 (ellFIFast v n 0)) (if 3 ≤ n then ellFIFast v (n-1) 1 else 0))
      (max (pairMaxM v n 0) (pairMaxM v (n+1) 1))
  | .H, v, n =>
    max (max (max 0 (ell0I v n 0)) (if 3 ≤ n then ell0I v (n-1) 1 else 0))
      (max (pairMaxH v n 0) (pairMaxH v (n+1) 1))
  | .S d0, v, n => beta1IClosed (.S d0) v n

@[simp] theorem beta1IEndpoints_correct (D : Rule) (v n : ℕ) :
    beta1IEndpoints D v n = beta1I D v n := by
  have hs : n+1-2 = n-1 := by omega
  cases D with
  | M =>
    rw [← beta1IFast_correct .M v n]
    simp only [beta1IEndpoints, beta1IFast, pairMaxM_correct, hs]
  | H =>
    rw [← beta1IFast_correct .H v n]
    simp only [beta1IEndpoints, beta1IFast, pairMaxH_correct, hs]
  | S d0 => exact beta1IClosed_correct (.S d0) v n

def betaScaledIEndpoints (D : Rule) (v : ℕ) (k : ℤ) (n : ℕ) : ℤ :=
  if n < 162 then
    let p := peakScaledI D v k n
    if 2 ≤ v ∧ (badL : ℤ) * (beta1TailI D v - k) ≤ p then p
    else max ((badL : ℤ) * (beta1IEndpoints D v n - k)) p
  else if 1000 * (lamDN D v : ℤ) ≤ k then
    max ((badL : ℤ) * (beta1TailI D v - k))
      ((badL : ℤ) * (2000 * lamDN D v + 2000 * v - 2 * k))
  else ((badL / (lamDN D v - 1) : ℕ) : ℤ) *
    ((1000 * (lamDN D v : ℤ) - k) * n + 2 * v * (k - 1000))

@[simp] theorem betaScaledIEndpoints_correct (D : Rule) (v n : ℕ) (k : ℤ) :
    betaScaledIEndpoints D v k n = betaScaledI D v k n := by
  simp only [betaScaledIEndpoints, betaScaledI, beta1IEndpoints_correct, beta1IFast_correct]

def menuBetaIEndpoints (i : MenuRow) (n : ℕ) : ℤ :=
  betaScaledIEndpoints i.rule i.v (menuChargeI i) n

@[simp] theorem menuBetaIEndpoints_correct (i : MenuRow) (n : ℕ) :
    menuBetaIEndpoints i n = menuBetaI i n := by
  simp only [menuBetaIEndpoints, menuBetaI, betaScaledIEndpoints_correct]

theorem menuBetaIEndpoints_cast (i : MenuRow) (hi : i ∈ menuRows) (n : ℕ) :
    (menuBetaIEndpoints i n : ℚ) / (1000 * badL) = beta i.rule i.v i.κ n := by
  rw [menuBetaIEndpoints_correct]
  exact menuBetaI_correct i hi n


end P2MSteinerCertificate

/- BadIntegerChecks.lean -/
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
set_option Elab.async false
namespace P2MSteinerCertificate

theorem bad_integer_size_002 : 0 ≤ badNum badL menuBetaIEndpoints 2 := by decide +kernel
theorem bad_integer_size_003 : 0 ≤ badNum badL menuBetaIEndpoints 3 := by decide +kernel
theorem bad_integer_size_004 : 0 ≤ badNum badL menuBetaIEndpoints 4 := by decide +kernel
theorem bad_integer_size_005 : 0 ≤ badNum badL menuBetaIEndpoints 5 := by decide +kernel
theorem bad_integer_size_006 : 0 ≤ badNum badL menuBetaIEndpoints 6 := by decide +kernel
theorem bad_integer_size_007 : 0 ≤ badNum badL menuBetaIEndpoints 7 := by decide +kernel
theorem bad_integer_size_008 : 0 ≤ badNum badL menuBetaIEndpoints 8 := by decide +kernel
theorem bad_integer_size_009 : 0 ≤ badNum badL menuBetaIEndpoints 9 := by decide +kernel
theorem bad_integer_size_010 : 0 ≤ badNum badL menuBetaIEndpoints 10 := by decide +kernel
theorem bad_integer_size_011 : 0 ≤ badNum badL menuBetaIEndpoints 11 := by decide +kernel
theorem bad_integer_size_012 : 0 ≤ badNum badL menuBetaIEndpoints 12 := by decide +kernel
theorem bad_integer_size_013 : 0 ≤ badNum badL menuBetaIEndpoints 13 := by decide +kernel
theorem bad_integer_size_014 : 0 ≤ badNum badL menuBetaIEndpoints 14 := by decide +kernel
theorem bad_integer_size_015 : 0 ≤ badNum badL menuBetaIEndpoints 15 := by decide +kernel
theorem bad_integer_size_016 : 0 ≤ badNum badL menuBetaIEndpoints 16 := by decide +kernel
theorem bad_integer_size_017 : 0 ≤ badNum badL menuBetaIEndpoints 17 := by decide +kernel
theorem bad_integer_size_018 : 0 ≤ badNum badL menuBetaIEndpoints 18 := by decide +kernel
theorem bad_integer_size_019 : 0 ≤ badNum badL menuBetaIEndpoints 19 := by decide +kernel
theorem bad_integer_size_020 : 0 ≤ badNum badL menuBetaIEndpoints 20 := by decide +kernel
theorem bad_integer_size_021 : 0 ≤ badNum badL menuBetaIEndpoints 21 := by decide +kernel
theorem bad_integer_size_022 : 0 ≤ badNum badL menuBetaIEndpoints 22 := by decide +kernel
theorem bad_integer_size_023 : 0 ≤ badNum badL menuBetaIEndpoints 23 := by decide +kernel
theorem bad_integer_size_024 : 0 ≤ badNum badL menuBetaIEndpoints 24 := by decide +kernel
theorem bad_integer_size_025 : 0 ≤ badNum badL menuBetaIEndpoints 25 := by decide +kernel
theorem bad_integer_size_026 : 0 ≤ badNum badL menuBetaIEndpoints 26 := by decide +kernel
theorem bad_integer_size_027 : 0 ≤ badNum badL menuBetaIEndpoints 27 := by decide +kernel
theorem bad_integer_size_028 : 0 ≤ badNum badL menuBetaIEndpoints 28 := by decide +kernel
theorem bad_integer_size_029 : 0 ≤ badNum badL menuBetaIEndpoints 29 := by decide +kernel
theorem bad_integer_size_030 : 0 ≤ badNum badL menuBetaIEndpoints 30 := by decide +kernel
theorem bad_integer_size_031 : 0 ≤ badNum badL menuBetaIEndpoints 31 := by decide +kernel
theorem bad_integer_size_032 : 0 ≤ badNum badL menuBetaIEndpoints 32 := by decide +kernel
theorem bad_integer_size_033 : 0 ≤ badNum badL menuBetaIEndpoints 33 := by decide +kernel
theorem bad_integer_size_034 : 0 ≤ badNum badL menuBetaIEndpoints 34 := by decide +kernel
theorem bad_integer_size_035 : 0 ≤ badNum badL menuBetaIEndpoints 35 := by decide +kernel
theorem bad_integer_size_036 : 0 ≤ badNum badL menuBetaIEndpoints 36 := by decide +kernel
theorem bad_integer_size_037 : 0 ≤ badNum badL menuBetaIEndpoints 37 := by decide +kernel
theorem bad_integer_size_038 : 0 ≤ badNum badL menuBetaIEndpoints 38 := by decide +kernel
theorem bad_integer_size_039 : 0 ≤ badNum badL menuBetaIEndpoints 39 := by decide +kernel
theorem bad_integer_size_040 : 0 ≤ badNum badL menuBetaIEndpoints 40 := by decide +kernel
theorem bad_integer_size_041 : 0 ≤ badNum badL menuBetaIEndpoints 41 := by decide +kernel
theorem bad_integer_size_042 : 0 ≤ badNum badL menuBetaIEndpoints 42 := by decide +kernel
theorem bad_integer_size_043 : 0 ≤ badNum badL menuBetaIEndpoints 43 := by decide +kernel
theorem bad_integer_size_044 : 0 ≤ badNum badL menuBetaIEndpoints 44 := by decide +kernel
theorem bad_integer_size_045 : 0 ≤ badNum badL menuBetaIEndpoints 45 := by decide +kernel
theorem bad_integer_size_046 : 0 ≤ badNum badL menuBetaIEndpoints 46 := by decide +kernel
theorem bad_integer_size_047 : 0 ≤ badNum badL menuBetaIEndpoints 47 := by decide +kernel
theorem bad_integer_size_048 : 0 ≤ badNum badL menuBetaIEndpoints 48 := by decide +kernel
theorem bad_integer_size_049 : 0 ≤ badNum badL menuBetaIEndpoints 49 := by decide +kernel
theorem bad_integer_size_050 : 0 ≤ badNum badL menuBetaIEndpoints 50 := by decide +kernel
theorem bad_integer_size_051 : 0 ≤ badNum badL menuBetaIEndpoints 51 := by decide +kernel
theorem bad_integer_size_052 : 0 ≤ badNum badL menuBetaIEndpoints 52 := by decide +kernel
theorem bad_integer_size_053 : 0 ≤ badNum badL menuBetaIEndpoints 53 := by decide +kernel
theorem bad_integer_size_054 : 0 ≤ badNum badL menuBetaIEndpoints 54 := by decide +kernel
theorem bad_integer_size_055 : 0 ≤ badNum badL menuBetaIEndpoints 55 := by decide +kernel
theorem bad_integer_size_056 : 0 ≤ badNum badL menuBetaIEndpoints 56 := by decide +kernel
theorem bad_integer_size_057 : 0 ≤ badNum badL menuBetaIEndpoints 57 := by decide +kernel
theorem bad_integer_size_058 : 0 ≤ badNum badL menuBetaIEndpoints 58 := by decide +kernel
theorem bad_integer_size_059 : 0 ≤ badNum badL menuBetaIEndpoints 59 := by decide +kernel
theorem bad_integer_size_060 : 0 ≤ badNum badL menuBetaIEndpoints 60 := by decide +kernel
theorem bad_integer_size_061 : 0 ≤ badNum badL menuBetaIEndpoints 61 := by decide +kernel
theorem bad_integer_size_062 : 0 ≤ badNum badL menuBetaIEndpoints 62 := by decide +kernel
theorem bad_integer_size_063 : 0 ≤ badNum badL menuBetaIEndpoints 63 := by decide +kernel
theorem bad_integer_size_064 : 0 ≤ badNum badL menuBetaIEndpoints 64 := by decide +kernel
theorem bad_integer_size_065 : 0 ≤ badNum badL menuBetaIEndpoints 65 := by decide +kernel
theorem bad_integer_size_066 : 0 ≤ badNum badL menuBetaIEndpoints 66 := by decide +kernel
theorem bad_integer_size_067 : 0 ≤ badNum badL menuBetaIEndpoints 67 := by decide +kernel
theorem bad_integer_size_068 : 0 ≤ badNum badL menuBetaIEndpoints 68 := by decide +kernel
theorem bad_integer_size_069 : 0 ≤ badNum badL menuBetaIEndpoints 69 := by decide +kernel
theorem bad_integer_size_070 : 0 ≤ badNum badL menuBetaIEndpoints 70 := by decide +kernel
theorem bad_integer_size_071 : 0 ≤ badNum badL menuBetaIEndpoints 71 := by decide +kernel
theorem bad_integer_size_072 : 0 ≤ badNum badL menuBetaIEndpoints 72 := by decide +kernel
theorem bad_integer_size_073 : 0 ≤ badNum badL menuBetaIEndpoints 73 := by decide +kernel
theorem bad_integer_size_074 : 0 ≤ badNum badL menuBetaIEndpoints 74 := by decide +kernel
theorem bad_integer_size_075 : 0 ≤ badNum badL menuBetaIEndpoints 75 := by decide +kernel
theorem bad_integer_size_076 : 0 ≤ badNum badL menuBetaIEndpoints 76 := by decide +kernel
theorem bad_integer_size_077 : 0 ≤ badNum badL menuBetaIEndpoints 77 := by decide +kernel
theorem bad_integer_size_078 : 0 ≤ badNum badL menuBetaIEndpoints 78 := by decide +kernel
theorem bad_integer_size_079 : 0 ≤ badNum badL menuBetaIEndpoints 79 := by decide +kernel
theorem bad_integer_size_080 : 0 ≤ badNum badL menuBetaIEndpoints 80 := by decide +kernel
theorem bad_integer_size_081 : 0 ≤ badNum badL menuBetaIEndpoints 81 := by decide +kernel
theorem bad_integer_size_082 : 0 ≤ badNum badL menuBetaIEndpoints 82 := by decide +kernel
theorem bad_integer_size_083 : 0 ≤ badNum badL menuBetaIEndpoints 83 := by decide +kernel
theorem bad_integer_size_084 : 0 ≤ badNum badL menuBetaIEndpoints 84 := by decide +kernel
theorem bad_integer_size_085 : 0 ≤ badNum badL menuBetaIEndpoints 85 := by decide +kernel
theorem bad_integer_size_086 : 0 ≤ badNum badL menuBetaIEndpoints 86 := by decide +kernel
theorem bad_integer_size_087 : 0 ≤ badNum badL menuBetaIEndpoints 87 := by decide +kernel
theorem bad_integer_size_088 : 0 ≤ badNum badL menuBetaIEndpoints 88 := by decide +kernel
theorem bad_integer_size_089 : 0 ≤ badNum badL menuBetaIEndpoints 89 := by decide +kernel
theorem bad_integer_size_090 : 0 ≤ badNum badL menuBetaIEndpoints 90 := by decide +kernel
theorem bad_integer_size_091 : 0 ≤ badNum badL menuBetaIEndpoints 91 := by decide +kernel
theorem bad_integer_size_092 : 0 ≤ badNum badL menuBetaIEndpoints 92 := by decide +kernel
theorem bad_integer_size_093 : 0 ≤ badNum badL menuBetaIEndpoints 93 := by decide +kernel
theorem bad_integer_size_094 : 0 ≤ badNum badL menuBetaIEndpoints 94 := by decide +kernel
theorem bad_integer_size_095 : 0 ≤ badNum badL menuBetaIEndpoints 95 := by decide +kernel
theorem bad_integer_size_096 : 0 ≤ badNum badL menuBetaIEndpoints 96 := by decide +kernel
theorem bad_integer_size_097 : 0 ≤ badNum badL menuBetaIEndpoints 97 := by decide +kernel
theorem bad_integer_size_098 : 0 ≤ badNum badL menuBetaIEndpoints 98 := by decide +kernel
theorem bad_integer_size_099 : 0 ≤ badNum badL menuBetaIEndpoints 99 := by decide +kernel
theorem bad_integer_size_100 : 0 ≤ badNum badL menuBetaIEndpoints 100 := by decide +kernel
theorem bad_integer_size_101 : 0 ≤ badNum badL menuBetaIEndpoints 101 := by decide +kernel
theorem bad_integer_size_102 : 0 ≤ badNum badL menuBetaIEndpoints 102 := by decide +kernel
theorem bad_integer_size_103 : 0 ≤ badNum badL menuBetaIEndpoints 103 := by decide +kernel
theorem bad_integer_size_104 : 0 ≤ badNum badL menuBetaIEndpoints 104 := by decide +kernel
theorem bad_integer_size_105 : 0 ≤ badNum badL menuBetaIEndpoints 105 := by decide +kernel
theorem bad_integer_size_106 : 0 ≤ badNum badL menuBetaIEndpoints 106 := by decide +kernel
theorem bad_integer_size_107 : 0 ≤ badNum badL menuBetaIEndpoints 107 := by decide +kernel
theorem bad_integer_size_108 : 0 ≤ badNum badL menuBetaIEndpoints 108 := by decide +kernel
theorem bad_integer_size_109 : 0 ≤ badNum badL menuBetaIEndpoints 109 := by decide +kernel
theorem bad_integer_size_110 : 0 ≤ badNum badL menuBetaIEndpoints 110 := by decide +kernel
theorem bad_integer_size_111 : 0 ≤ badNum badL menuBetaIEndpoints 111 := by decide +kernel
theorem bad_integer_size_112 : 0 ≤ badNum badL menuBetaIEndpoints 112 := by decide +kernel
theorem bad_integer_size_113 : 0 ≤ badNum badL menuBetaIEndpoints 113 := by decide +kernel
theorem bad_integer_size_114 : 0 ≤ badNum badL menuBetaIEndpoints 114 := by decide +kernel
theorem bad_integer_size_115 : 0 ≤ badNum badL menuBetaIEndpoints 115 := by decide +kernel
theorem bad_integer_size_116 : 0 ≤ badNum badL menuBetaIEndpoints 116 := by decide +kernel
theorem bad_integer_size_117 : 0 ≤ badNum badL menuBetaIEndpoints 117 := by decide +kernel
theorem bad_integer_size_118 : 0 ≤ badNum badL menuBetaIEndpoints 118 := by decide +kernel
theorem bad_integer_size_119 : 0 ≤ badNum badL menuBetaIEndpoints 119 := by decide +kernel
theorem bad_integer_size_120 : 0 ≤ badNum badL menuBetaIEndpoints 120 := by decide +kernel
theorem bad_integer_size_121 : 0 ≤ badNum badL menuBetaIEndpoints 121 := by decide +kernel
theorem bad_integer_size_122 : 0 ≤ badNum badL menuBetaIEndpoints 122 := by decide +kernel
theorem bad_integer_size_123 : 0 ≤ badNum badL menuBetaIEndpoints 123 := by decide +kernel
theorem bad_integer_size_124 : 0 ≤ badNum badL menuBetaIEndpoints 124 := by decide +kernel
theorem bad_integer_size_125 : 0 ≤ badNum badL menuBetaIEndpoints 125 := by decide +kernel
theorem bad_integer_size_126 : 0 ≤ badNum badL menuBetaIEndpoints 126 := by decide +kernel
theorem bad_integer_size_127 : 0 ≤ badNum badL menuBetaIEndpoints 127 := by decide +kernel
theorem bad_integer_size_128 : 0 ≤ badNum badL menuBetaIEndpoints 128 := by decide +kernel
theorem bad_integer_size_129 : 0 ≤ badNum badL menuBetaIEndpoints 129 := by decide +kernel
theorem bad_integer_size_130 : 0 ≤ badNum badL menuBetaIEndpoints 130 := by decide +kernel
theorem bad_integer_size_131 : 0 ≤ badNum badL menuBetaIEndpoints 131 := by decide +kernel
theorem bad_integer_size_132 : 0 ≤ badNum badL menuBetaIEndpoints 132 := by decide +kernel
theorem bad_integer_size_133 : 0 ≤ badNum badL menuBetaIEndpoints 133 := by decide +kernel
theorem bad_integer_size_134 : 0 ≤ badNum badL menuBetaIEndpoints 134 := by decide +kernel
theorem bad_integer_size_135 : 0 ≤ badNum badL menuBetaIEndpoints 135 := by decide +kernel
theorem bad_integer_size_136 : 0 ≤ badNum badL menuBetaIEndpoints 136 := by decide +kernel
theorem bad_integer_size_137 : 0 ≤ badNum badL menuBetaIEndpoints 137 := by decide +kernel
theorem bad_integer_size_138 : 0 ≤ badNum badL menuBetaIEndpoints 138 := by decide +kernel
theorem bad_integer_size_139 : 0 ≤ badNum badL menuBetaIEndpoints 139 := by decide +kernel
theorem bad_integer_size_140 : 0 ≤ badNum badL menuBetaIEndpoints 140 := by decide +kernel
theorem bad_integer_size_141 : 0 ≤ badNum badL menuBetaIEndpoints 141 := by decide +kernel
theorem bad_integer_size_142 : 0 ≤ badNum badL menuBetaIEndpoints 142 := by decide +kernel
theorem bad_integer_size_143 : 0 ≤ badNum badL menuBetaIEndpoints 143 := by decide +kernel
theorem bad_integer_size_144 : 0 ≤ badNum badL menuBetaIEndpoints 144 := by decide +kernel
theorem bad_integer_size_145 : 0 ≤ badNum badL menuBetaIEndpoints 145 := by decide +kernel
theorem bad_integer_size_146 : 0 ≤ badNum badL menuBetaIEndpoints 146 := by decide +kernel
theorem bad_integer_size_147 : 0 ≤ badNum badL menuBetaIEndpoints 147 := by decide +kernel
theorem bad_integer_size_148 : 0 ≤ badNum badL menuBetaIEndpoints 148 := by decide +kernel
theorem bad_integer_size_149 : 0 ≤ badNum badL menuBetaIEndpoints 149 := by decide +kernel
theorem bad_integer_size_150 : 0 ≤ badNum badL menuBetaIEndpoints 150 := by decide +kernel
theorem bad_integer_size_151 : 0 ≤ badNum badL menuBetaIEndpoints 151 := by decide +kernel
theorem bad_integer_size_152 : 0 ≤ badNum badL menuBetaIEndpoints 152 := by decide +kernel
theorem bad_integer_size_153 : 0 ≤ badNum badL menuBetaIEndpoints 153 := by decide +kernel
theorem bad_integer_size_154 : 0 ≤ badNum badL menuBetaIEndpoints 154 := by decide +kernel
theorem bad_integer_size_155 : 0 ≤ badNum badL menuBetaIEndpoints 155 := by decide +kernel
theorem bad_integer_size_156 : 0 ≤ badNum badL menuBetaIEndpoints 156 := by decide +kernel
theorem bad_integer_size_157 : 0 ≤ badNum badL menuBetaIEndpoints 157 := by decide +kernel
theorem bad_integer_size_158 : 0 ≤ badNum badL menuBetaIEndpoints 158 := by decide +kernel
theorem bad_integer_size_159 : 0 ≤ badNum badL menuBetaIEndpoints 159 := by decide +kernel
theorem bad_integer_size_160 : 0 ≤ badNum badL menuBetaIEndpoints 160 := by decide +kernel
theorem bad_integer_size_161 : 0 ≤ badNum badL menuBetaIEndpoints 161 := by decide +kernel
theorem bad_integer_size_162 : 0 ≤ badNum badL menuBetaIEndpoints 162 := by decide +kernel

theorem finite_bad_integer (n : ℕ) (hn : 2 ≤ n) (hmax : n ≤ 162) :
    0 ≤ badNum badL menuBetaIEndpoints n := by
  interval_cases n
  · exact bad_integer_size_002
  · exact bad_integer_size_003
  · exact bad_integer_size_004
  · exact bad_integer_size_005
  · exact bad_integer_size_006
  · exact bad_integer_size_007
  · exact bad_integer_size_008
  · exact bad_integer_size_009
  · exact bad_integer_size_010
  · exact bad_integer_size_011
  · exact bad_integer_size_012
  · exact bad_integer_size_013
  · exact bad_integer_size_014
  · exact bad_integer_size_015
  · exact bad_integer_size_016
  · exact bad_integer_size_017
  · exact bad_integer_size_018
  · exact bad_integer_size_019
  · exact bad_integer_size_020
  · exact bad_integer_size_021
  · exact bad_integer_size_022
  · exact bad_integer_size_023
  · exact bad_integer_size_024
  · exact bad_integer_size_025
  · exact bad_integer_size_026
  · exact bad_integer_size_027
  · exact bad_integer_size_028
  · exact bad_integer_size_029
  · exact bad_integer_size_030
  · exact bad_integer_size_031
  · exact bad_integer_size_032
  · exact bad_integer_size_033
  · exact bad_integer_size_034
  · exact bad_integer_size_035
  · exact bad_integer_size_036
  · exact bad_integer_size_037
  · exact bad_integer_size_038
  · exact bad_integer_size_039
  · exact bad_integer_size_040
  · exact bad_integer_size_041
  · exact bad_integer_size_042
  · exact bad_integer_size_043
  · exact bad_integer_size_044
  · exact bad_integer_size_045
  · exact bad_integer_size_046
  · exact bad_integer_size_047
  · exact bad_integer_size_048
  · exact bad_integer_size_049
  · exact bad_integer_size_050
  · exact bad_integer_size_051
  · exact bad_integer_size_052
  · exact bad_integer_size_053
  · exact bad_integer_size_054
  · exact bad_integer_size_055
  · exact bad_integer_size_056
  · exact bad_integer_size_057
  · exact bad_integer_size_058
  · exact bad_integer_size_059
  · exact bad_integer_size_060
  · exact bad_integer_size_061
  · exact bad_integer_size_062
  · exact bad_integer_size_063
  · exact bad_integer_size_064
  · exact bad_integer_size_065
  · exact bad_integer_size_066
  · exact bad_integer_size_067
  · exact bad_integer_size_068
  · exact bad_integer_size_069
  · exact bad_integer_size_070
  · exact bad_integer_size_071
  · exact bad_integer_size_072
  · exact bad_integer_size_073
  · exact bad_integer_size_074
  · exact bad_integer_size_075
  · exact bad_integer_size_076
  · exact bad_integer_size_077
  · exact bad_integer_size_078
  · exact bad_integer_size_079
  · exact bad_integer_size_080
  · exact bad_integer_size_081
  · exact bad_integer_size_082
  · exact bad_integer_size_083
  · exact bad_integer_size_084
  · exact bad_integer_size_085
  · exact bad_integer_size_086
  · exact bad_integer_size_087
  · exact bad_integer_size_088
  · exact bad_integer_size_089
  · exact bad_integer_size_090
  · exact bad_integer_size_091
  · exact bad_integer_size_092
  · exact bad_integer_size_093
  · exact bad_integer_size_094
  · exact bad_integer_size_095
  · exact bad_integer_size_096
  · exact bad_integer_size_097
  · exact bad_integer_size_098
  · exact bad_integer_size_099
  · exact bad_integer_size_100
  · exact bad_integer_size_101
  · exact bad_integer_size_102
  · exact bad_integer_size_103
  · exact bad_integer_size_104
  · exact bad_integer_size_105
  · exact bad_integer_size_106
  · exact bad_integer_size_107
  · exact bad_integer_size_108
  · exact bad_integer_size_109
  · exact bad_integer_size_110
  · exact bad_integer_size_111
  · exact bad_integer_size_112
  · exact bad_integer_size_113
  · exact bad_integer_size_114
  · exact bad_integer_size_115
  · exact bad_integer_size_116
  · exact bad_integer_size_117
  · exact bad_integer_size_118
  · exact bad_integer_size_119
  · exact bad_integer_size_120
  · exact bad_integer_size_121
  · exact bad_integer_size_122
  · exact bad_integer_size_123
  · exact bad_integer_size_124
  · exact bad_integer_size_125
  · exact bad_integer_size_126
  · exact bad_integer_size_127
  · exact bad_integer_size_128
  · exact bad_integer_size_129
  · exact bad_integer_size_130
  · exact bad_integer_size_131
  · exact bad_integer_size_132
  · exact bad_integer_size_133
  · exact bad_integer_size_134
  · exact bad_integer_size_135
  · exact bad_integer_size_136
  · exact bad_integer_size_137
  · exact bad_integer_size_138
  · exact bad_integer_size_139
  · exact bad_integer_size_140
  · exact bad_integer_size_141
  · exact bad_integer_size_142
  · exact bad_integer_size_143
  · exact bad_integer_size_144
  · exact bad_integer_size_145
  · exact bad_integer_size_146
  · exact bad_integer_size_147
  · exact bad_integer_size_148
  · exact bad_integer_size_149
  · exact bad_integer_size_150
  · exact bad_integer_size_151
  · exact bad_integer_size_152
  · exact bad_integer_size_153
  · exact bad_integer_size_154
  · exact bad_integer_size_155
  · exact bad_integer_size_156
  · exact bad_integer_size_157
  · exact bad_integer_size_158
  · exact bad_integer_size_159
  · exact bad_integer_size_160
  · exact bad_integer_size_161
  · exact bad_integer_size_162

theorem finite_bad_q (n : ℕ) (hn : 2 ≤ n) (hmax : n ≤ 162) : 0 ≤ cB n := by
  have hn0 : 0 < n := by omega
  have hL : 0 < badL := by norm_num [badL]
  rw [← badNum_correct badL hL menuBetaIEndpoints n hn0 (fun i hi => menuBetaIEndpoints_cast i hi n)]
  exact div_nonneg (by exact_mod_cast finite_bad_integer n hn hmax)
    (le_of_lt (badDen_pos badL n hL hn0))


end P2MSteinerCertificate

theorem solution (n : ℕ) (hn : 2 ≤ n) (hmax : n ≤ 162) :
     0 ≤ ImprovedSteinerForest.Main.Certificate.cB n := by
   rw [← P2MSteinerCertificate.cB_cast]
   exact_mod_cast P2MSteinerCertificate.finite_bad_q n hn hmax

#print axioms solution
