-- Prove2me | solution 1 for OrderTrotter.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:43:25.794383+00:00
-- url     : https://prove2.me/submissions/9fb7a3e7-3f30-4174-adb1-3a21c17d365d

import Mathlib
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
import Definitions.hex_a4.hex_c8.Def_OrderTrotter_Coefficient

set_option autoImplicit false

open OrderTrotter

namespace Fact3Aux

open Matrix

/-! ### Exponentials of the path matrices -/

lemma exp_nil {k : ℕ} (x : Matrix (Fin k) (Fin k) ℝ) (m : ℕ) (hx : x ^ m = 0) :
    NormedSpace.exp x = ∑ n ∈ Finset.range m, ((n.factorial : ℝ)⁻¹) • x ^ n := by
  rw [congrFun (NormedSpace.exp_eq_tsum ℝ) x]
  apply tsum_eq_sum
  intro n hn
  simp only [Finset.mem_range, not_lt] at hn
  rw [show n = m + (n - m) by omega, pow_add, hx, zero_mul, smul_zero]

lemma pathMat_mul_self (j : ℕ) : pathMat 4 j * pathMat 4 j = 0 := by
  unfold pathMat
  split_ifs with h
  · apply Matrix.single_mul_single_of_ne
    intro hne
    have := congrArg Fin.val hne
    simp at this
    omega
  · simp

lemma exp_gate (j : ℕ) (c : ℝ) :
    NormedSpace.exp (c • pathMat 4 j) = 1 + c • pathMat 4 j := by
  rw [exp_nil _ 2]
  · simp [Finset.sum_range_succ]
  · rw [smul_pow, pow_two (pathMat 4 j), pathMat_mul_self, smul_zero]

lemma vecMul_pathMat (w : Fin 6 → ℝ) (j : ℕ) (k : Fin 6) :
    (w ᵥ* pathMat 4 j) k =
      if h : (k : ℕ) = j ∧ 1 ≤ j then w ⟨j - 1, by have := k.isLt; omega⟩ else 0 := by
  unfold pathMat
  by_cases hj : 1 ≤ j ∧ j ≤ 4 + 1
  · rw [dif_pos hj]
    simp only [Matrix.vecMul, dotProduct, Matrix.single_apply]
    by_cases hk : (k : ℕ) = j ∧ 1 ≤ j
    · rw [dif_pos hk]
      rw [Finset.sum_eq_single ⟨j - 1, by omega⟩]
      · have : k = ⟨j, by omega⟩ := Fin.ext hk.1
        simp [this]
      · intro b _ hb
        have : ¬ ((⟨j - 1, by omega⟩ : Fin (4 + 2)) = b) := fun h => hb h.symm
        simp [this]
      · simp
    · rw [dif_neg hk]
      apply Finset.sum_eq_zero
      intro i _
      have : ¬ ((⟨j, by omega⟩ : Fin (4 + 2)) = k) := by
        intro h
        apply hk
        exact ⟨by rw [← h], hj.1⟩
      simp [this]
  · rw [dif_neg hj]
    simp only [Matrix.vecMul_zero, Pi.zero_apply]
    split_ifs with hk
    · exfalso
      apply hj
      have := k.isLt
      omega
    · rfl


/-! ### Coefficient lists and the symbolic row recursion -/

/-- Horner evaluation of a coefficient list at `m`. -/
def ev (m : ℝ) : List ℚ → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) + m * ev m cs

/-- Coefficientwise sum of two coefficient lists. -/
def padd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

/-- Scalar multiple of a coefficient list. -/
def psmul (a : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: p => (a * c) :: psmul a p

/-- Multiplication of a coefficient list by the linear polynomial `a + b X`. -/
def plin (a b : ℚ) (p : List ℚ) : List ℚ := padd (psmul a p) (0 :: psmul b p)

lemma ev_padd (m : ℝ) : ∀ p q : List ℚ, ev m (padd p q) = ev m p + ev m q
  | [], q => by simp [padd, ev]
  | a :: p, [] => by simp [padd, ev]
  | a :: p, b :: q => by
      simp only [padd, ev, ev_padd m p q]
      push_cast
      ring

lemma ev_psmul (m : ℝ) (a : ℚ) : ∀ p : List ℚ, ev m (psmul a p) = a * ev m p
  | [] => by simp [psmul, ev]
  | c :: p => by
      simp only [psmul, ev, ev_psmul m a p]
      push_cast
      ring

lemma ev_plin (m : ℝ) (a b : ℚ) (p : List ℚ) :
    ev m (plin a b p) = ((a : ℝ) + b * m) * ev m p := by
  simp only [plin, ev_padd, ev, ev_psmul]
  push_cast
  ring

/-- One step of the symbolic row recursion: the gate `1 + (a + b X) Y_j`. -/
def sstep (v : Fin 6 → List ℚ) (g : ℕ × ℚ × ℚ) : Fin 6 → List ℚ :=
  fun k => if h : (k : ℕ) = g.1 ∧ 1 ≤ g.1 then
      padd (v k) (plin g.2.1 g.2.2 (v ⟨g.1 - 1, by have := k.isLt; omega⟩))
    else v k

/-- The symbolic first row of the identity. -/
def e0 : Fin 6 → List ℚ := fun k => if (k : ℕ) = 0 then [1] else []

lemma step_eq (m : ℝ) (v : Fin 6 → List ℚ) (g : ℕ × ℚ × ℚ) :
    (fun k => ev m (sstep v g k)) =
      (fun k => ev m (v k)) ᵥ* NormedSpace.exp (((g.2.1 : ℝ) + g.2.2 * m) • pathMat 4 g.1) := by
  rw [exp_gate, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_smul]
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecMul_pathMat]
  unfold sstep
  split_ifs with h
  · rw [ev_padd, ev_plin]
  · simp

lemma fold_eq (m : ℝ) : ∀ (gs : List (ℕ × ℚ × ℚ)) (v : Fin 6 → List ℚ),
    List.foldl (fun w g => w ᵥ* NormedSpace.exp (g.2 • pathMat 4 g.1)) (fun k => ev m (v k))
        (gs.map (fun g => (g.1, (g.2.1 : ℝ) + g.2.2 * m))) =
      fun k => ev m (List.foldl sstep v gs k)
  | [], v => rfl
  | g :: gs, v => by
      simp only [List.map_cons, List.foldl_cons]
      rw [← step_eq]
      exact fold_eq m gs (sstep v g)

lemma vecMul_listProd {n : ℕ} (G : (ℕ × ℝ) → Matrix (Fin n) (Fin n) ℝ) :
    ∀ (gs : List (ℕ × ℝ)) (v : Fin n → ℝ),
      v ᵥ* (gs.map G).prod = gs.foldl (fun w g => w ᵥ* G g) v
  | [], v => by simp
  | g :: gs, v => by
      simp only [List.map_cons, List.prod_cons, List.foldl_cons]
      rw [← Matrix.vecMul_vecMul, vecMul_listProd G gs]


/-! ### The gate list of the fourth-order formula -/

/-- One second-order block, with every coefficient equal to `(a + b X) / 2`. -/
def blk (a b : ℚ) (s : List ℕ) : List (ℕ × ℚ × ℚ) :=
  (s ++ s.reverse).map (fun j => (j, a / 2, b / 2))

/-- The symbolic gate list of `S^{(4)}`: coefficients `X/2, X/2, (1 - 4X)/2, X/2, X/2`. -/
def gsym (s : List ℕ) : List (ℕ × ℚ × ℚ) :=
  blk 0 1 s ++ blk 0 1 s ++ blk 1 (-4) s ++ blk 0 1 s ++ blk 0 1 s

lemma scale_blk (m c : ℝ) (a b : ℚ)
    (hc : c * (1 / 2) = ((a / 2 : ℚ) : ℝ) + ((b / 2 : ℚ) : ℝ) * m) (s : List ℕ) :
    scaleList c (suzuki2List s) =
      (blk a b s).map (fun g => (g.1, (g.2.1 : ℝ) + g.2.2 * m)) := by
  simp only [scaleList, suzuki2List, blk, List.map_append, List.map_map]
  congr 1 <;>
  · apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    exact Prod.ext rfl hc

lemma suzukiList_four (s : List ℕ) :
    suzukiList 4 s = (gsym s).map (fun g => (g.1, (g.2.1 : ℝ) + g.2.2 * suzukiMu 4)) := by
  have h1 := scale_blk (suzukiMu 4) (suzukiMu 4) 0 1 (by push_cast; ring) s
  have h2 := scale_blk (suzukiMu 4) (1 - 4 * suzukiMu 4) 1 (-4) (by push_cast; ring) s
  show suzukiListAux s 1 = _
  simp only [suzukiListAux, gsym, List.map_append]
  rw [show 2 * 0 + 4 = 4 from rfl, h1, h2]

/-! ### The exponential of the sum of the path matrices -/

/-- The rational shift matrix. -/
def Nq : Matrix (Fin 6) (Fin 6) ℚ := fun i j => if (j : ℕ) = i + 1 then 1 else 0

lemma sum_pathMat : (∑ i ∈ Finset.Icc 1 (4 + 1), pathMat 4 i) = Nq.map (Rat.castHom ℝ) := by
  ext a b
  rw [Matrix.sum_apply]
  have : Finset.Icc 1 (4 + 1) = {1, 2, 3, 4, 5} := by decide
  rw [this]
  fin_cases a <;> fin_cases b <;> simp [pathMat, Nq]

lemma Nq_pow_entries : ((Nq ^ 0) 0 5 = 0 ∧ (Nq ^ 1) 0 5 = 0 ∧ (Nq ^ 2) 0 5 = 0 ∧
    (Nq ^ 3) 0 5 = 0 ∧ (Nq ^ 4) 0 5 = 0 ∧ (Nq ^ 5) 0 5 = 1) := by
  decide +kernel

lemma Nq_pow_six : Nq ^ 6 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

lemma exp_entry :
    NormedSpace.exp (∑ i ∈ Finset.Icc 1 (4 + 1), pathMat 4 i) 0 (Fin.last (4 + 1)) = 1 / 120 := by
  rw [sum_pathMat, exp_nil _ 6 (by rw [← Matrix.map_pow, Nq_pow_six]; simp)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, ← Matrix.map_pow, Matrix.map_apply,
    Finset.sum_range_succ, Finset.sum_range_zero]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := Nq_pow_entries
  have hl : (Fin.last (4 + 1) : Fin (4 + 2)) = 5 := rfl
  rw [hl]
  simp [h1, h2, h3, h4, h5, Nat.factorial]

/-! ### `f_4` as the evaluation of a coefficient list -/

lemma fP_eq (c' : Fin 4 → Bool) :
    fP 4 c' = ev (suzukiMu 4) (List.foldl sstep e0 (gsym (seqOfPattern (ofFin c') 4)) 5) -
      1 / 120 := by
  unfold fP
  rw [exp_entry, suzukiList_four]
  congr 1
  have := vecMul_listProd (fun g => NormedSpace.exp (g.2 • pathMat 4 g.1))
    ((gsym (seqOfPattern (ofFin c') 4)).map (fun g => (g.1, (g.2.1 : ℝ) + g.2.2 * suzukiMu 4)))
    (Pi.single 0 1)
  rw [Matrix.single_one_vecMul] at this
  have h0 : (Pi.single 0 1 : Fin 6 → ℝ) = fun k => ev (suzukiMu 4) (e0 k) := by
    ext k
    fin_cases k <;> simp [e0, ev]
  rw [h0, fold_eq] at this
  exact congrFun this (Fin.last (4 + 1))

/-! ### Numerics -/

/-- The cube root `4^{1/3}`. -/
noncomputable def rr : ℝ := (4 : ℝ) ^ ((1 : ℝ) / 3)

lemma rr_cube : rr ^ 3 = 4 := by
  unfold rr
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num

lemma rr_pos : 0 < rr := Real.rpow_pos_of_pos (by norm_num) _

lemma rr_lo : (1587401051968 / 10 ^ 12 : ℝ) < rr := by
  by_contra h
  push Not at h
  have := pow_le_pow_left₀ rr_pos.le h 3
  rw [rr_cube] at this
  norm_num at this

lemma rr_hi : rr < 1587401051969 / 10 ^ 12 := by
  by_contra h
  push Not at h
  have := pow_le_pow_left₀ (by norm_num) h 3
  rw [rr_cube] at this
  norm_num at this

lemma mu_eq : suzukiMu 4 = (16 + 4 * rr + rr ^ 2) / 60 := by
  have hr3 := rr_cube
  have hhi := rr_hi
  have h1 : suzukiMu 4 = (4 - rr)⁻¹ := by
    unfold suzukiMu rr
    rw [show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num]
  have h4 : (4 : ℝ) - rr ≠ 0 := by
    intro h
    norm_num at hhi
    linarith
  rw [h1, eq_div_iff (by norm_num : (60:ℝ) ≠ 0), inv_mul_eq_iff_eq_mul₀ h4]
  linear_combination hr3

def L1 : List ℚ := [1/16, -3/4, 4, -21/2, 16, -51/4]

lemma val1 : ev (suzukiMu 4) L1 - 1 / 120 = (-37/112500) + (-313/1800000) * rr + (-29/225000) * rr ^ 2 := by
  rw [mu_eq]
  simp only [L1, ev]
  push_cast
  linear_combination ((-17/1036800000) * rr ^ 7 + (-17/51840000) * rr ^ 6 + (-7/2592000) * rr ^ 5 + (-1019/86400000) * rr ^ 4 + (-107/2592000) * rr ^ 3 + (-3017/16200000) * rr ^ 2 + (-40177/64800000) * rr ^ 1 + (-319/360000) * rr ^ 0) * rr_cube

lemma bound1 : |ev (suzukiMu 4) L1 - 1 / 120 - (-0.0009297)| ≤ 5e-8 := by
  rw [val1]
  have hlo := rr_lo
  have hhi := rr_hi
  have hpos := rr_pos
  have h2lo : (1587401051968 / 10 ^ 12 : ℝ) ^ 2 < rr ^ 2 := by nlinarith
  have h2hi : rr ^ 2 < (1587401051969 / 10 ^ 12 : ℝ) ^ 2 := by nlinarith
  rw [abs_le]
  constructor <;> norm_num <;> nlinarith

def L2 : List ℚ := [0, 1/4, -5/2, 45/4, -47/2, 37/2]

lemma val2 : ev (suzukiMu 4) L2 - 1 / 120 = (-17/50000) + (-109/900000) * rr + (49/900000) * rr ^ 2 := by
  rw [mu_eq]
  simp only [L2, ev]
  push_cast
  linear_combination ((37/1555200000) * rr ^ 7 + (37/77760000) * rr ^ 6 + (101/25920000) * rr ^ 5 + (6517/388800000) * rr ^ 4 + (59/1555200) * rr ^ 3 + (851/32400000) * rr ^ 2 + (-6023/97200000) * rr ^ 1 + (-829/9720000) * rr ^ 0) * rr_cube

lemma bound2 : |ev (suzukiMu 4) L2 - 1 / 120 - (-0.0003951)| ≤ 5e-8 := by
  rw [val2]
  have hlo := rr_lo
  have hhi := rr_hi
  have hpos := rr_pos
  have h2lo : (1587401051968 / 10 ^ 12 : ℝ) ^ 2 < rr ^ 2 := by nlinarith
  have h2hi : rr ^ 2 < (1587401051969 / 10 ^ 12 : ℝ) ^ 2 := by nlinarith
  rw [abs_le]
  constructor <;> norm_num <;> nlinarith

def L3 : List ℚ := [0, 0, 1, -13/2, 15, -23/2]

lemma val3 : ev (suzukiMu 4) L3 - 1 / 120 = (301/225000) + (59/100000) * rr + (67/450000) * rr ^ 2 := by
  rw [mu_eq]
  simp only [L3, ev]
  push_cast
  linear_combination ((-23/1555200000) * rr ^ 7 + (-23/77760000) * rr ^ 6 + (-31/12960000) * rr ^ 5 + (-3863/388800000) * rr ^ 4 + (-1/60750) * rr ^ 3 + (683/16200000) * rr ^ 2 + (24577/97200000) * rr ^ 1 + (56/151875) * rr ^ 0) * rr_cube

lemma bound3 : |ev (suzukiMu 4) L3 - 1 / 120 - (0.002650)| ≤ 5e-7 := by
  rw [val3]
  have hlo := rr_lo
  have hhi := rr_hi
  have hpos := rr_pos
  have h2lo : (1587401051968 / 10 ^ 12 : ℝ) ^ 2 < rr ^ 2 := by nlinarith
  have h2hi : rr ^ 2 < (1587401051969 / 10 ^ 12 : ℝ) ^ 2 := by nlinarith
  rw [abs_le]
  constructor <;> norm_num <;> nlinarith

def L4 : List ℚ := [0, 0, 1, -7, 17, -14]

lemma val4 : ev (suzukiMu 4) L4 - 1 / 120 = (-449/225000) + (-211/225000) * rr + (-61/150000) * rr ^ 2 := by
  rw [mu_eq]
  simp only [L4, ev]
  push_cast
  linear_combination ((-7/388800000) * rr ^ 7 + (-7/19440000) * rr ^ 6 + (-13/4320000) * rr ^ 5 + (-1327/97200000) * rr ^ 4 + (-61/1944000) * rr ^ 3 + (11/5400000) * rr ^ 2 + (4223/24300000) * rr ^ 1 + (107/486000) * rr ^ 0) * rr_cube

lemma bound4 : |ev (suzukiMu 4) L4 - 1 / 120 - (-0.004509)| ≤ 5e-7 := by
  rw [val4]
  have hlo := rr_lo
  have hhi := rr_hi
  have hpos := rr_pos
  have h2lo : (1587401051968 / 10 ^ 12 : ℝ) ^ 2 < rr ^ 2 := by nlinarith
  have h2hi : rr ^ 2 < (1587401051969 / 10 ^ 12 : ℝ) ^ 2 := by nlinarith
  rw [abs_le]
  constructor <;> norm_num <;> nlinarith


lemma L_0000 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![false, false, false, false]) 4)) 5 = L1 := by
  decide +kernel

lemma L_0001 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![false, false, false, true]) 4)) 5 = L2 := by
  decide +kernel

lemma L_0010 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![false, false, true, false]) 4)) 5 = L3 := by
  decide +kernel

lemma L_0011 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![false, false, true, true]) 4)) 5 = L3 := by
  decide +kernel

lemma L_0100 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![false, true, false, false]) 4)) 5 = L2 := by
  decide +kernel

lemma L_0101 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![false, true, false, true]) 4)) 5 = L4 := by
  decide +kernel

lemma L_0110 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![false, true, true, false]) 4)) 5 = L2 := by
  decide +kernel

lemma L_0111 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![false, true, true, true]) 4)) 5 = L2 := by
  decide +kernel

lemma L_1000 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![true, false, false, false]) 4)) 5 = L1 := by
  decide +kernel

lemma L_1001 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![true, false, false, true]) 4)) 5 = L2 := by
  decide +kernel

lemma L_1010 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![true, false, true, false]) 4)) 5 = L3 := by
  decide +kernel

lemma L_1011 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![true, false, true, true]) 4)) 5 = L3 := by
  decide +kernel

lemma L_1100 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![true, true, false, false]) 4)) 5 = L1 := by
  decide +kernel

lemma L_1101 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![true, true, false, true]) 4)) 5 = L2 := by
  decide +kernel

lemma L_1110 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![true, true, true, false]) 4)) 5 = L1 := by
  decide +kernel

lemma L_1111 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![true, true, true, true]) 4)) 5 = L1 := by
  decide +kernel

/-- Enclosures of the four values. -/
lemma absX1 : (92965 / 100000000 : ℝ) ≤ |ev (suzukiMu 4) L1 - 1 / 120| ∧
    |ev (suzukiMu 4) L1 - 1 / 120| ≤ 92975 / 100000000 := by
  have h := bound1
  rw [abs_le] at h
  norm_num at h
  obtain ⟨h1, h2⟩ := h
  rw [abs_of_neg (by linarith)]
  constructor <;> linarith

lemma absX2 : (39505 / 100000000 : ℝ) ≤ |ev (suzukiMu 4) L2 - 1 / 120| ∧
    |ev (suzukiMu 4) L2 - 1 / 120| ≤ 39515 / 100000000 := by
  have h := bound2
  rw [abs_le] at h
  norm_num at h
  obtain ⟨h1, h2⟩ := h
  rw [abs_of_neg (by linarith)]
  constructor <;> linarith

lemma absX3 : (26495 / 10000000 : ℝ) ≤ |ev (suzukiMu 4) L3 - 1 / 120| ∧
    |ev (suzukiMu 4) L3 - 1 / 120| ≤ 26505 / 10000000 := by
  have h := bound3
  rw [abs_le] at h
  norm_num at h
  obtain ⟨h1, h2⟩ := h
  rw [abs_of_pos (by linarith)]
  constructor <;> linarith

lemma absX4 : (45085 / 10000000 : ℝ) ≤ |ev (suzukiMu 4) L4 - 1 / 120| ∧
    |ev (suzukiMu 4) L4 - 1 / 120| ≤ 45095 / 10000000 := by
  have h := bound4
  rw [abs_le] at h
  norm_num at h
  obtain ⟨h1, h2⟩ := h
  rw [abs_of_neg (by linarith)]
  constructor <;> linarith

/-- A potential on the states `{0,1}^3` of the de Bruijn graph of windows. -/
noncomputable def phi : Bool → Bool → Bool → ℝ
  | false, false, false => 64 / 100000
  | false, false, true => 0
  | false, true, false => 139 / 100000
  | false, true, true => 161 / 100000
  | true, false, false => 75 / 100000
  | true, false, true => 0
  | true, true, false => 86 / 100000
  | true, true, true => 97 / 100000

lemma phi_nonneg (a b c : Bool) : 0 ≤ phi a b c := by
  cases a <;> cases b <;> cases c <;> simp only [phi] <;> norm_num

lemma phi_le (a b c : Bool) : phi a b c ≤ 161 / 100000 := by
  cases a <;> cases b <;> cases c <;> simp only [phi] <;> norm_num

/-- The potential inequality on each of the sixteen windows. -/
lemma window_ineq (b0 b1 b2 b3 : Bool) :
    |fP 4 ![true, true, true, true]| + phi b1 b2 b3 - phi b0 b1 b2 ≤
      |fP 4 ![b0, b1, b2, b3]| := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3
  · simp only [fP_eq, L_1111, L_0000, phi]
    have h1 := absX1
    have hk := absX1
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_0001, phi]
    have h1 := absX1
    have hk := absX2
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_0010, phi]
    have h1 := absX1
    have hk := absX3
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_0011, phi]
    have h1 := absX1
    have hk := absX3
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_0100, phi]
    have h1 := absX1
    have hk := absX2
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_0101, phi]
    have h1 := absX1
    have hk := absX4
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_0110, phi]
    have h1 := absX1
    have hk := absX2
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_0111, phi]
    have h1 := absX1
    have hk := absX2
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_1000, phi]
    have h1 := absX1
    have hk := absX1
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_1001, phi]
    have h1 := absX1
    have hk := absX2
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_1010, phi]
    have h1 := absX1
    have hk := absX3
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_1011, phi]
    have h1 := absX1
    have hk := absX3
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_1100, phi]
    have h1 := absX1
    have hk := absX1
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_1101, phi]
    have h1 := absX1
    have hk := absX2
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_1110, phi]
    have h1 := absX1
    have hk := absX1
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_1111, phi]
    have h1 := absX1
    have hk := absX1
    linarith [h1.1, h1.2, hk.1, hk.2]

end Fact3Aux

namespace F2

open Matrix

/-- The path matrices for `p = 2`, viewed as `4 × 4` matrices. -/
noncomputable def P4 (j : ℕ) : Matrix (Fin 4) (Fin 4) ℝ := pathMat 2 j

lemma P4_mul_self (j : ℕ) : P4 j * P4 j = 0 := by
  unfold P4 pathMat
  split_ifs with h
  · apply Matrix.single_mul_single_of_ne
    intro hne
    have := congrArg Fin.val hne
    simp at this
    omega
  · simp

lemma exp_gate4 (j : ℕ) (c : ℝ) :
    NormedSpace.exp (c • P4 j) = 1 + c • P4 j := by
  rw [Fact3Aux.exp_nil _ 2]
  · simp [Finset.sum_range_succ]
  · rw [smul_pow, pow_two (P4 j), P4_mul_self, smul_zero]

noncomputable def N4 : Matrix (Fin 4) (Fin 4) ℝ := !![0,1,0,0; 0,0,1,0; 0,0,0,1; 0,0,0,0]

lemma sumP4 : (∑ i ∈ Finset.Icc 1 3, P4 i) = N4 := by
  ext i j
  have : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [this]
  fin_cases i <;> fin_cases j <;> simp [P4, pathMat, N4, Finset.sum_insert, Matrix.add_apply]

lemma N4_sq : N4 ^ 2 = !![0,0,1,0; 0,0,0,1; 0,0,0,0; 0,0,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N4, sq, Matrix.mul_apply, Fin.sum_univ_four]

lemma N4_cube : N4 ^ 3 = !![0,0,0,1; 0,0,0,0; 0,0,0,0; 0,0,0,0] := by
  rw [pow_succ, N4_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N4, Matrix.mul_apply, Fin.sum_univ_four]

lemma N4_four : N4 ^ 4 = 0 := by
  rw [pow_succ, N4_cube]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N4, Matrix.mul_apply, Fin.sum_univ_four]

lemma expN_entry : NormedSpace.exp (∑ i ∈ Finset.Icc 1 3, P4 i) 0 3 = 1 / 6 := by
  rw [sumP4, Fact3Aux.exp_nil N4 4 N4_four]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, N4_sq, N4_cube, Matrix.add_apply,
    Matrix.smul_apply, zero_add]
  simp [N4, Nat.factorial]

lemma fP2_eq (c' : Fin 2 → Bool) : fP 2 c' =
    ((suzukiList 2 (seqOfPattern (ofFin c') 2)).map
        (fun g => NormedSpace.exp (g.2 • P4 g.1))).prod 0 3 -
      NormedSpace.exp (∑ i ∈ Finset.Icc 1 3, P4 i) 0 3 := rfl

/-- The rational version of `P4`. -/
def Pq (j : ℕ) : Matrix (Fin 4) (Fin 4) ℚ :=
  if h : 1 ≤ j ∧ j ≤ 3 then Matrix.single ⟨j - 1, by omega⟩ ⟨j, by omega⟩ 1 else 0

/-- The rational gate `1 + ½ P_j`. -/
def Gq (j : ℕ) : Matrix (Fin 4) (Fin 4) ℚ := 1 + (1 / 2 : ℚ) • Pq j

lemma Gq_map (j : ℕ) :
    (Gq j).map (Rat.castHom ℝ) = NormedSpace.exp ((1 / 2 : ℝ) • P4 j) := by
  rw [exp_gate4]
  ext a b
  by_cases h : 1 ≤ j ∧ j ≤ 3
  · have h' : 1 ≤ j ∧ j ≤ 2 + 1 := h
    simp [Gq, Pq, P4, pathMat, h, h', Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> norm_num
  · have h' : ¬ (1 ≤ j ∧ j ≤ 2 + 1) := h
    simp [Gq, Pq, P4, pathMat, h, h', Matrix.one_apply]
    split_ifs <;> norm_num

lemma fP2_ff : fP 2 ![false, false] = 1 / 12 := by
  rw [fP2_eq, expN_entry]
  have hl : suzukiList 2 (seqOfPattern (ofFin ![false, false]) 2) = [(3, 1 / 2), (2, 1 / 2), (1, 1 / 2), (1, 1 / 2), (2, 1 / 2), (3, 1 / 2)] := by
    simp [suzukiList, suzukiListAux, suzuki2List, seqOfPattern, ofFin]
  have hq : (Gq 3 * (Gq 2 * (Gq 1 * (Gq 1 * (Gq 2 * Gq 3))))) 0 3 = (1/4 : ℚ) := by decide +kernel
  rw [hl]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← Gq_map,
    ← Matrix.map_mul]
  rw [Matrix.map_apply, hq]
  norm_num

lemma fP2_ft : fP 2 ![false, true] = -1 / 6 := by
  rw [fP2_eq, expN_entry]
  have hl : suzukiList 2 (seqOfPattern (ofFin ![false, true]) 2) = [(2, 1 / 2), (1, 1 / 2), (3, 1 / 2), (3, 1 / 2), (1, 1 / 2), (2, 1 / 2)] := by
    simp [suzukiList, suzukiListAux, suzuki2List, seqOfPattern, ofFin]
  have hq : (Gq 2 * (Gq 1 * (Gq 3 * (Gq 3 * (Gq 1 * Gq 2))))) 0 3 = (0 : ℚ) := by decide +kernel
  rw [hl]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← Gq_map,
    ← Matrix.map_mul]
  rw [Matrix.map_apply, hq]
  norm_num

lemma fP2_tf : fP 2 ![true, false] = 1 / 12 := by
  rw [fP2_eq, expN_entry]
  have hl : suzukiList 2 (seqOfPattern (ofFin ![true, false]) 2) = [(3, 1 / 2), (1, 1 / 2), (2, 1 / 2), (2, 1 / 2), (1, 1 / 2), (3, 1 / 2)] := by
    simp [suzukiList, suzukiListAux, suzuki2List, seqOfPattern, ofFin]
  have hq : (Gq 3 * (Gq 1 * (Gq 2 * (Gq 2 * (Gq 1 * Gq 3))))) 0 3 = (1/4 : ℚ) := by decide +kernel
  rw [hl]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← Gq_map,
    ← Matrix.map_mul]
  rw [Matrix.map_apply, hq]
  norm_num

lemma fP2_tt : fP 2 ![true, true] = 1 / 12 := by
  rw [fP2_eq, expN_entry]
  have hl : suzukiList 2 (seqOfPattern (ofFin ![true, true]) 2) = [(1, 1 / 2), (2, 1 / 2), (3, 1 / 2), (3, 1 / 2), (2, 1 / 2), (1, 1 / 2)] := by
    simp [suzukiList, suzukiListAux, suzuki2List, seqOfPattern, ofFin]
  have hq : (Gq 1 * (Gq 2 * (Gq 3 * (Gq 3 * (Gq 2 * Gq 1))))) 0 3 = (1/4 : ℚ) := by decide +kernel
  rw [hl]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← Gq_map,
    ← Matrix.map_mul]
  rw [Matrix.map_apply, hq]
  norm_num

lemma vec2 (c : Fin 2 → Bool) : c = ![c 0, c 1] := by
  ext i; fin_cases i <;> rfl

lemma abs_fP2_ge (c : Fin 2 → Bool) : 1 / 12 ≤ |fP 2 c| := by
  rw [vec2 c]
  cases c 0 <;> cases c 1
  · rw [fP2_ff]; norm_num [abs_of_pos]
  · rw [fP2_ft]; norm_num [abs_of_neg]
  · rw [fP2_tf]; norm_num [abs_of_pos]
  · rw [fP2_tt]; norm_num [abs_of_pos]

lemma fP2_true : fP 2 (fun _ => true) = 1 / 12 := by
  rw [show (fun _ => true : Fin 2 → Bool) = ![true, true] by ext i; fin_cases i <;> rfl, fP2_tt]

lemma fP2_false : fP 2 (fun _ => false) = 1 / 12 := by
  rw [show (fun _ => false : Fin 2 → Bool) = ![false, false] by ext i; fin_cases i <;> rfl, fP2_ff]

end F2

namespace Thm2Aux

open Filter Topology

/-- Telescoping lower bound from a potential. -/
lemma sum_lower (p : ℕ) (c : ℕ → Bool) (lam : ℝ) (ψ : ℕ → ℝ)
    (h : ∀ j, lam + ψ (j + 1) - ψ j ≤ |fP p (substr c j p)|) :
    ∀ N : ℕ, (N : ℝ) * lam + ψ (N + 1) - ψ 1 ≤ ∑ j ∈ Finset.Icc 1 N, |fP p (substr c j p)|
  | 0 => by simp
  | N + 1 => by
      rw [Finset.sum_Icc_succ_top (by omega)]
      have h1 := sum_lower p c lam ψ h N
      have h2 := h (N + 1)
      push_cast
      linarith

lemma substr_four (c : ℕ → Bool) (j : ℕ) :
    substr c j 4 = ![c j, c (j + 1), c (j + 2), c (j + 3)] := by
  ext i; fin_cases i <;> rfl

lemma fP4_true : (fun _ => true : Fin 4 → Bool) = ![true, true, true, true] := by
  ext i; fin_cases i <;> rfl

lemma fP4_false : (fun _ => false : Fin 4 → Bool) = ![false, false, false, false] := by
  ext i; fin_cases i <;> rfl

/-- The general argument, given the exact equality of the two sequential values and a uniform
lower bound for the window sums. -/
lemma main_of (p : ℕ) (h0 : TwoQubit) (τ : ℝ) (hτ : 0 ≤ τ)
    (H1 : |fP p (fun _ => false)| = |fP p (fun _ => true)|) (D : ℝ)
    (H2 : ∀ (c : ℕ → Bool) (N : ℕ),
      (N : ℝ) * |fP p (fun _ => true)| - D ≤ ∑ j ∈ Finset.Icc 1 N, |fP p (substr c j p)|) :
    (∀ N : ℕ, 1 ≤ N →
      perTermBound h0 p τ N (fun _ => true) = τ ^ (p + 1) * Ehp h0 p * |fP p (fun _ => true)| ∧
      perTermBound h0 p τ N (fun _ => false) = τ ^ (p + 1) * Ehp h0 p * |fP p (fun _ => true)|) ∧
    Tendsto (fun N : ℕ => minPerTermBound h0 p τ N) atTop
      (𝓝 (τ ^ (p + 1) * Ehp h0 p * |fP p (fun _ => true)|)) := by
  have hK0 : 0 ≤ τ ^ (p + 1) * Ehp h0 p := mul_nonneg (pow_nonneg hτ _) (norm_nonneg _)
  have hconst : ∀ (b : Bool) (N : ℕ), 1 ≤ N →
      perTermBound h0 p τ N (fun _ => b) = τ ^ (p + 1) * Ehp h0 p * |fP p (fun _ => b)| := by
    intro b N hN
    unfold perTermBound
    have hs : ∀ j, substr (fun _ => b) j p = fun _ => b := fun j => rfl
    simp only [hs, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    rw [show N + 1 - 1 = N by omega]
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp
  refine ⟨fun N hN => ⟨hconst true N hN, by rw [hconst false N hN, H1]⟩, ?_⟩
  have hlow : ∀ N : ℕ, 1 ≤ N →
      τ ^ (p + 1) * Ehp h0 p * (|fP p (fun _ => true)| - D / N) ≤ minPerTermBound h0 p τ N := by
    intro N hN
    unfold minPerTermBound
    apply Finset.le_inf'
    intro c _
    unfold perTermBound
    have hc := H2 (ofFin c) N
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [show τ ^ (p + 1) * Ehp h0 p * (|fP p (fun _ => true)| - D / N) =
      (1 / (N : ℝ)) * (τ ^ (p + 1) * Ehp h0 p * (N * |fP p (fun _ => true)| - D)) by
        field_simp]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left hc hK0
  have hup : ∀ N : ℕ, 1 ≤ N →
      minPerTermBound h0 p τ N ≤ τ ^ (p + 1) * Ehp h0 p * |fP p (fun _ => true)| := by
    intro N hN
    unfold minPerTermBound
    refine le_trans (Finset.inf'_le _ (Finset.mem_univ (fun _ => true))) (le_of_eq ?_)
    unfold perTermBound
    have hs : ∀ j ∈ Finset.Icc 1 N,
        |fP p (substr (ofFin (fun _ : Fin (N + p - 1) => true)) j p)| = |fP p (fun _ => true)| := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have : substr (ofFin (fun _ : Fin (N + p - 1) => true)) j p = fun _ => true := by
        funext i
        have hi := i.isLt
        simp only [substr, ofFin]
        rw [dif_pos ⟨by omega, by omega⟩]
      rw [this]
    rw [Finset.sum_congr rfl hs, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      show N + 1 - 1 = N by omega]
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp
  have hlim : Tendsto (fun N : ℕ => τ ^ (p + 1) * Ehp h0 p * (|fP p (fun _ => true)| - D / N))
      atTop (𝓝 (τ ^ (p + 1) * Ehp h0 p * |fP p (fun _ => true)|)) := by
    have h1 := tendsto_const_div_atTop_nhds_zero_nat D
    have h2 := ((tendsto_const_nhds (x := |fP p (fun _ => true)|)).sub h1).const_mul
      (τ ^ (p + 1) * Ehp h0 p)
    simpa using h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with N hN using hlow N hN
  · filter_upwards [eventually_ge_atTop 1] with N hN using hup N hN

end Thm2Aux

open Filter Topology Fact3Aux Thm2Aux in
theorem solution (p : ℕ) (hp : p = 2 ∨ p = 4) (h0 : TwoQubit) (hh : h0.IsHermitian) (τ : ℝ)
    (hτ : 0 ≤ τ) :
    (∀ N : ℕ, 1 ≤ N →
      perTermBound h0 p τ N (fun _ => true) = τ ^ (p + 1) * Ehp h0 p * |fP p (fun _ => true)| ∧
      perTermBound h0 p τ N (fun _ => false) = τ ^ (p + 1) * Ehp h0 p * |fP p (fun _ => true)|) ∧
    Tendsto (fun N : ℕ => minPerTermBound h0 p τ N) atTop
      (𝓝 (τ ^ (p + 1) * Ehp h0 p * |fP p (fun _ => true)|)) := by
  rcases hp with rfl | rfl
  · apply main_of 2 h0 τ hτ (by rw [F2.fP2_true, F2.fP2_false]) 0
    intro c N
    have := sum_lower 2 c (|fP 2 (fun _ => true)|) (fun _ => 0)
      (fun j => by
        rw [F2.fP2_true]
        have := F2.abs_fP2_ge (substr c j 2)
        norm_num [abs_of_pos] at this ⊢
        linarith) N
    simpa using this
  · have htf : fP 4 (fun _ => false) = fP 4 (fun _ => true) := by
      rw [fP4_true, fP4_false, fP_eq, fP_eq, L_0000, L_1111]
    apply main_of 4 h0 τ hτ (by rw [htf]) (161 / 100000)
    intro c N
    have := sum_lower 4 c (|fP 4 (fun _ => true)|) (fun j => phi (c j) (c (j + 1)) (c (j + 2)))
      (fun j => by
        rw [fP4_true, substr_four]
        exact window_ineq _ _ _ _) N
    have h1 := phi_nonneg (c (N + 1)) (c (N + 1 + 1)) (c (N + 1 + 2))
    have h2 := phi_le (c 1) (c (1 + 1)) (c (1 + 2))
    linarith
