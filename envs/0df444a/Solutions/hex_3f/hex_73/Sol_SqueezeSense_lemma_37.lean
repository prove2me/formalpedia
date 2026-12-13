-- Prove2me | solution 1 for SqueezeSense.lemma_37
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T19:26:33.788752+00:00
-- url     : https://prove2.me/submissions/a3105b7a-653e-4596-a202-c02bd5f7e380

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

namespace SqueezeSense
open MeasureTheory ProbabilityTheory

def L30 : Prop :=
  ∀ (T : ℕ) (_hT : 1 ≤ T) (z : ℝ) (_hz : 1 ≤ z) (B : TTree) (_hB : B.IsTTimeTree T)
    (l : List TOut), avgNonzero (T := T) (fun s =>
        ediff (B.leafLaw (vz z) (parityLaw T s) l) (B.leafLaw (vz z) (parityLaw T (zeroStr T)) l)) ≤
      ENNReal.ofReal (1 / (1 - (2 : ℝ)⁻¹ ^ T) * B.fProd (vz z) l)

def L31 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (U : UTree) (_hU : U.Valid 1 1 0), uInt (fun ys => ENNReal.ofReal (localF (pParityUnit (vz z) U) ys)) ≤
      ENNReal.ofReal (Real.exp (-(1 / 12) * Real.exp (-5 * z ^ 2 / 2)))

def L32 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (t : ℕ) (_ht : 2 ≤ t) (a b : Fin t → ℝ) (_hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1), avgNonzero (T := t) (fun σ => eLpNorm (walsh (pParity (vz z) a b) σ) 2 volume) ≤
      ENNReal.ofReal (Real.sqrt (5 / Real.pi) * z / (2 : ℝ) ^ ((t : ℝ) / 2))

def L33 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (t : ℕ) (_ht : 2 ≤ t) (a b : Fin t → ℝ) (_hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1), avgNonzero (T := t) (fun σ => eLpNorm (walsh (pParity (vz z) a b) σ) 1 volume) ≤
      ENNReal.ofReal (4 * Real.sqrt 5 * t * z / (Real.sqrt Real.pi * (2 : ℝ) ^ ((t : ℝ) / 2)) +
        2 * Real.exp (-(t : ℝ) ^ 2 / 2))

def L34 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (t : ℕ) (_ht : 2 ≤ t) (a b : Fin t → ℝ) (_hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1), avgNonzero (T := t) (fun σ => eLpNorm (walsh (pParity (vz z) a b) σ) 1 volume) ≤
      ENNReal.ofReal (Real.exp (-(1 / 3) * Real.exp (-5 * z ^ 2 / 2)))

def L35 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (t : ℕ) (_ht : 2 ≤ t) (a b : Fin t → ℝ) (_hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1), eLpNorm (localF (pParity (vz z) a b)) 1 volume ≤
      ENNReal.ofReal (Real.exp (-(Real.exp (-3 * z ^ 2)) * t / 90))

def L36 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z), (∀ U : UTree, U.Valid 1 1 0 →
      uInt (fun ys => ENNReal.ofReal (localF (pParityUnit (vz z) U) ys)) ≤
        ENNReal.ofReal (Real.exp (-(Real.exp (-3 * z ^ 2)) * 1 / 90))) ∧
    (∀ (t : ℕ), 2 ≤ t → ∀ a b : Fin t → ℝ, (∀ j, a j ^ 2 + b j ^ 2 ≤ 1) →
      eLpNorm (localF (pParity (vz z) a b)) 1 volume ≤
        ENNReal.ofReal (Real.exp (-(Real.exp (-3 * z ^ 2)) * t / 90))) ∧
    intE2 (fun y => ENNReal.ofReal (coinDens y)) ≤
      ENNReal.ofReal (Real.exp (-(Real.exp (-3 * z ^ 2)) * 0 / 90))

def L37 : Prop :=
  ∀ (T : ℕ) (_hT : 1 ≤ T) (z : ℝ) (_hz : 1 ≤ z) (B : TTree) (_hB : B.IsTTimeTree T), avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) *
        tInt (fun l => ediff (B.leafLaw (vz z) (parityLaw T s) l)
          (B.leafLaw (vz z) (parityLaw T (zeroStr T)) l))) ≤
      ENNReal.ofReal (Real.exp (-(Real.exp (-3 * z ^ 2)) * T / 90))

def L41 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (U : UTree) (_hU : U.Valid 1 1 0) (σ : Fin 1 → Bool), uInt (fun ys => ENNReal.ofReal |walsh (pHTUnit (vz z) U) σ ys|) ≤
      ENNReal.ofReal (Real.exp (-(1 / 6) * Real.exp (-45 * z ^ 2 / 2) * hw σ))

end SqueezeSense

-- TreeIntegral
section
namespace SqueezeSense
open MeasureTheory

/-- Properties of lower integration that hold even when branch choices
are not measurable. In particular the direction of additivity is essential. -/
structure Lower {X : Type} (I : (X → ENNReal) → ENNReal) : Prop where
  mono : ∀ {f g : X → ENNReal}, (∀ x, f x ≤ g x) → I f ≤ I g
  zero : I (fun _ => 0) = 0
  const_mul : ∀ (c : ENNReal) (f : X → ENNReal), c ≠ ⊤ → I (fun x => c * f x) = c * I f
  add_le : ∀ (f g : X → ENNReal), I f + I g ≤ I (fun x => f x + g x)

variable {X Y : Type} {I : (X → ENNReal) → ENNReal} {J : (Y → ENNReal) → ENNReal}

namespace Lower

theorem mul_const (h : Lower I) (c : ENNReal) (f : X → ENNReal) (hc : c ≠ ⊤) :
    I (fun x => f x * c) = I f * c := by
  simpa only [mul_comm c] using h.const_mul c f hc

theorem sum_le (h : Lower I) {ι : Type*} (s : Finset ι) (f : ι → X → ENNReal) :
    (∑ i ∈ s, I (f i)) ≤ I (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, h.zero, le_refl]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (h.add_le (f i) (fun x => ∑ j ∈ s, f j x))

theorem tsum_le (h : Lower I) {ι : Type*} (f : ι → X → ENNReal) :
    (∑' i, I (f i)) ≤ I (fun x => ∑' i, f i x) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun s => (h.sum_le s f).trans (h.mono fun _ => ENNReal.sum_le_tsum s)

theorem intSum (h : Lower I) (h' : Lower J) : Lower (SqueezeSense.intSum I J) where
  mono := fun hfg => add_le_add (h.mono fun x => hfg (.inl x)) (h'.mono fun y => hfg (.inr y))
  zero := by simp only [SqueezeSense.intSum, Function.comp_def, h.zero, h'.zero, add_zero]
  const_mul := by
    intro c f hc
    simp only [SqueezeSense.intSum, Function.comp_def, h.const_mul c _ hc, h'.const_mul c _ hc,
      mul_add]
  add_le := by
    intro f g
    unfold SqueezeSense.intSum
    rw [add_add_add_comm]
    exact add_le_add (h.add_le _ _) (h'.add_le _ _)

theorem iterInt (h : Lower I) (n : ℕ) : Lower (SqueezeSense.iterInt I n) := by
  induction n with
  | zero =>
    exact ⟨fun hfg => hfg [], rfl, fun c f _ => rfl, fun f g => le_rfl⟩
  | succ n ih =>
    constructor
    · intro f g hfg
      rw [SqueezeSense.iterInt, SqueezeSense.iterInt]
      exact h.mono fun x => ih.mono fun l => hfg (x :: l)
    · simp only [SqueezeSense.iterInt, ih.zero, h.zero]
    · intro c f hc
      simp only [SqueezeSense.iterInt, ih.const_mul c _ hc, h.const_mul c _ hc]
    · intro f g
      simp only [SqueezeSense.iterInt]
      exact (h.add_le _ _).trans (h.mono fun _ => ih.add_le _ _)

theorem intList (h : Lower I) : Lower (SqueezeSense.intList I) where
  mono := fun hfg => ENNReal.tsum_le_tsum fun n => (h.iterInt n).mono hfg
  zero := by
    have H (n : ℕ) := (h.iterInt n).zero
    simp only [SqueezeSense.intList, H, tsum_zero]
  const_mul := by
    intro c f hc
    have H (n : ℕ) := (h.iterInt n).const_mul c f hc
    simp only [SqueezeSense.intList, H, ENNReal.tsum_mul_left]
  add_le := by
    intro f g
    unfold SqueezeSense.intList
    rw [← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun n => (h.iterInt n).add_le f g

end Lower

theorem lower_lintegral [MeasurableSpace X] (μ : Measure X) :
    Lower (fun g : X → ENNReal => ∫⁻ x, g x ∂μ) :=
  ⟨fun h => lintegral_mono h, lintegral_zero, fun c f hc => lintegral_const_mul' c f hc,
    fun f g => le_lintegral_add f g⟩

theorem lower_intE2 : Lower intE2 := lower_lintegral volume
theorem lower_uInt : Lower uInt := lower_intE2.intList
theorem lower_tInt : Lower tInt := (lower_intE2.intSum lower_uInt).intList
theorem lower_fInt : Lower fInt := (lower_intE2.intSum lower_tInt).intList

/-- Split off the empty transcript and integrate the first symbol. The
sum over remaining lengths can move inside the lower integral as an upper bound. -/
theorem intList_cons_le (h : Lower I) (g : List X → ENNReal) :
    intList I g ≤ g [] + I (fun x => intList I fun l => g (x :: l)) := by
  unfold intList
  rw [tsum_eq_zero_add' (f := fun n => iterInt I n g) ENNReal.summable]
  simp only [iterInt]
  exact add_le_add le_rfl (h.tsum_le (fun n x => iterInt I n fun l => g (x :: l)))

theorem uInt_cons_le (g : List E2 → ENNReal) :
    uInt g ≤ g [] + intE2 (fun x => uInt fun l => g (x :: l)) :=
  intList_cons_le lower_intE2 g

theorem tInt_cons_le (g : List TOut → ENNReal) :
    tInt g ≤ g [] + (intE2 (fun x => tInt fun l => g (.inl x :: l)) +
      uInt (fun y => tInt fun l => g (.inr y :: l))) :=
  intList_cons_le (lower_intE2.intSum lower_uInt) g

theorem fInt_cons_le (g : List FOut → ENNReal) :
    fInt g ≤ g [] + (intE2 (fun x => fInt fun l => g (.inl x :: l)) +
      tInt (fun y => fInt fun l => g (.inr y :: l))) :=
  intList_cons_le (lower_intE2.intSum lower_tInt) g

end SqueezeSense
end

-- TreeShift
section
namespace SqueezeSense

private theorem shift_U_aux {S t r : ℝ} {U : UTree} (h : U.Valid S (t + 1) r) :
    U.Valid 1 1 (r - t) := by
  induction U generalizing r with
  | leaf =>
    rw [UTree.Valid] at h ⊢
    linarith
  | coin next ih =>
    rw [UTree.Valid] at h ⊢
    exact fun y => ih y (h y)
  | exp d a b next ih =>
    rw [UTree.Valid] at h ⊢
    obtain ⟨hd, he, hs, _, hnext⟩ := h
    refine ⟨hd, by linarith, hs, Or.inl (by linarith), fun y => ?_⟩
    rw [show r - t + d = r + d - t by ring]
    exact ih y (hnext y)

/-- Rebase an embedded unit-time subtree to the interval [0, 1]. -/
theorem unit_shift_valid {S : ℝ} {t : ℕ} {U : UTree}
    (hU : U.Valid S ((t+1:ℕ):ℝ) (t:ℝ)) : U.Valid 1 1 0 := by
  rw [Nat.cast_add, Nat.cast_one] at hU
  simpa using shift_U_aux hU

end SqueezeSense
end

-- ParityTree
section
open MeasureTheory

namespace SqueezeSense

private theorem parity_g2_pos (z : ℝ) (μ y : E2) : 0 ≤ g2 μ (vz z) y := by
  unfold g2 vz
  positivity

private theorem parity_coin_pos (y : E2) : 0 ≤ coinDens y := by
  unfold coinDens
  split <;> norm_num

private theorem parity_u_pos (z : ℝ) (U : UTree) (m : ℝ) (ys : List E2) :
    0 ≤ U.dens (vz z) m ys := by
  induction U generalizing ys with
  | leaf => cases ys <;> simp [UTree.dens]
  | coin next ih =>
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys => exact mul_nonneg (parity_coin_pos y) (ih y ys)
  | exp d a b next ih =>
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys => exact mul_nonneg (parity_g2_pos z _ y) (ih y ys)

private theorem parity_local_pos {X : Type} {n : ℕ} (p : (Fin n → Bool) → X → ℝ)
    (hp : ∀ s y, 0 ≤ p s y) (y : X) : 0 ≤ localF p y := by
  unfold localF avgAll avgNonzeroR
  refine add_nonneg (mul_nonneg (by positivity)
    (div_nonneg (Finset.sum_nonneg fun s _ => hp s y) (by positivity))) ?_
  have hpow : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  refine mul_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hpow |>.trans ?_))
    (div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (sub_nonneg.mpr hpow))
  simp

private noncomputable def parityBudget (z : ℝ) (n : ℕ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-(Real.exp (-3 * z ^ 2)) * n / 90))

private theorem parityBudget_mul (z : ℝ) (n k : ℕ) :
    parityBudget z n * parityBudget z k = parityBudget z (n + k) := by
  unfold parityBudget
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Nat.cast_add]
  ring_nf

/-- At a node, first apply the uniform bound to each adaptive continuation.
The two factors pulled outside integrals are finite real constants. -/
private theorem parity_branch {X : Type} {I : (X → ENNReal) → ENNReal} (hI : Lower I)
    (z : ℝ) (n k : ℕ) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (ht : I (fun x => ENNReal.ofReal (w x)) ≤ parityBudget z n)
    (g : X → List TOut → ℝ)
    (hg : ∀ x, tInt (fun l => ENNReal.ofReal (g x l)) ≤ parityBudget z k) :
    I (fun x => tInt fun l => ENNReal.ofReal (w x * g x l)) ≤ parityBudget z (n + k) := by
  calc
    _ ≤ I (fun x => ENNReal.ofReal (w x) * parityBudget z k) := by
      refine hI.mono fun x => ?_
      simp only [ENNReal.ofReal_mul (hw x),
        lower_tInt.const_mul _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (hg x) _
    _ ≤ _ := by
      rw [hI.mul_const (parityBudget z k) _ ENNReal.ofReal_ne_top, ← parityBudget_mul]
      exact mul_le_mul_left ht _

private theorem parity_fprod (h36 : L36) (z : ℝ) (hz : 1 ≤ z)
    (T t : ℕ) (B : TTree) (hB : B.Valid T T t) :
    tInt (fun l => ENNReal.ofReal (B.fProd (vz z) l)) ≤ parityBudget z (T - t) := by
  obtain ⟨hU, hC, hcoin⟩ := h36 z hz
  induction B generalizing t with
  | leaf =>
    rw [TTree.Valid] at hB
    refine (tInt_cons_le _).trans ?_
    simp only [TTree.fProd, ENNReal.ofReal_zero, ENNReal.ofReal_one, lower_tInt.zero,
      lower_intE2.zero, lower_uInt.zero, add_zero, hB, Nat.sub_self]
    simp [parityBudget]
  | coin next ih =>
    rw [TTree.Valid] at hB
    refine (tInt_cons_le _).trans ?_
    simp only [TTree.fProd, ENNReal.ofReal_zero, lower_tInt.zero, lower_uInt.zero,
      zero_add, add_zero]
    have h : intE2 (fun y => ENNReal.ofReal (coinDens y)) ≤ parityBudget z 0 := by
      simpa [parityBudget] using hcoin
    simpa only [Nat.zero_add] using parity_branch lower_intE2 z 0 (T-t) coinDens parity_coin_pos h
      (fun x => (next x).fProd (vz z)) (fun x => ih x t (hB x))
  | cond2 τ a b next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨hτ, hle, hab, _, hn⟩ := hB
    refine (tInt_cons_le _).trans ?_
    simp only [TTree.fProd, ENNReal.ofReal_zero, lower_tInt.zero, lower_uInt.zero,
      zero_add, add_zero]
    have h : intE2 (fun y => ENNReal.ofReal (localF (pParity (vz z) a b) y)) ≤
        parityBudget z τ := by
      refine le_trans ?_ (hC τ hτ a b hab)
      rw [eLpNorm_one_eq_lintegral_enorm]
      apply lintegral_mono
      intro y
      simp only [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_mono (le_abs_self _)
    rw [show T - t = τ + (T - (t + τ)) by omega]
    exact parity_branch lower_intE2 z τ (T - (t + τ)) _
      (parity_local_pos _ (fun _ y => parity_g2_pos z _ y)) h
      (fun x => (next x).fProd (vz z)) (fun x => ih x (t + τ) (hn x))
  | unit U next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨hle, hu, hn⟩ := hB
    refine (tInt_cons_le _).trans ?_
    simp only [TTree.fProd, ENNReal.ofReal_zero, lower_tInt.zero, lower_intE2.zero, zero_add]
    have h : uInt (fun y => ENNReal.ofReal (localF (pParityUnit (vz z) U) y)) ≤
        parityBudget z 1 := by
      simpa [parityBudget] using hU U (unit_shift_valid hu)
    rw [show T - t = 1 + (T - (t + 1)) by omega]
    exact parity_branch lower_uInt z 1 (T - (t + 1)) _
      (parity_local_pos _ (fun _ y => parity_u_pos z U _ y)) h
      (fun x => (next x).fProd (vz z)) (fun x => ih x (t + 1) (hn x))

/-- Move the finite hidden-direction average inside lower integration in
the direction permitted without an extra measurability assumption. -/
private theorem parity_avg_le {T : ℕ} (hT : 1 ≤ T) (g : (Fin T → Bool) → List TOut → ENNReal) :
    avgNonzero (fun s => (1 / 2 : ENNReal) * tInt (g s)) ≤
      tInt (fun l => (1 / 2 : ENNReal) * avgNonzero (fun s => g s l)) := by

  have hd : (2 : ENNReal) ^ T - 1 ≠ 0 := (tsub_pos_of_lt (one_lt_pow₀ (show (1 : ENNReal) < 2 by norm_num)
    (show T ≠ 0 by omega))).ne'
  have hc : (1 / 2 : ENNReal) ≠ ⊤ := by norm_num
  simp only [avgNonzero, ENNReal.div_eq_inv_mul (b := (2 : ENNReal) ^ T - 1), ← Finset.mul_sum,
    lower_tInt.const_mul _ _ hc, lower_tInt.const_mul _ _ (ENNReal.inv_ne_top.mpr hd)]
  rw [mul_left_comm]
  exact mul_le_mul_right (mul_le_mul_right (lower_tInt.sum_le (nonzeroStrs T) g) _) _

private theorem parity_normalize {T : ℕ} (hT : 1 ≤ T) (w : ℝ) :
    (1 / 2 : ENNReal) * ENNReal.ofReal (1 / (1 - (2 : ℝ)⁻¹ ^ T) * w) ≤ ENNReal.ofReal w := by
  have hpow : (2 : ℝ)⁻¹ ^ T ≤ 2⁻¹ :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have hden : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ T := by linarith
  have hc : 1 / (1 - (2 : ℝ)⁻¹ ^ T) ≤ 2 := (div_le_iff₀ hden).mpr (by linarith)
  rw [ENNReal.ofReal_mul (div_nonneg zero_le_one hden.le), ← mul_assoc]
  have hm : (1 / 2 : ENNReal) * ENNReal.ofReal (1 / (1 - (2 : ℝ)⁻¹ ^ T)) ≤ 1 := by
    refine le_trans (mul_le_mul_right (ENNReal.ofReal_mono hc) _) ?_
    norm_num
  exact (mul_le_mul_left hm _).trans_eq (one_mul _)

theorem of_tree_parity (h30 : L30) (h36 : L36) : L37 := by
  intro T hT z hz B hB
  let g := fun s l => ediff (B.leafLaw (vz z) (parityLaw T s) l)
    (B.leafLaw (vz z) (parityLaw T (zeroStr T)) l)
  refine (parity_avg_le hT g).trans ?_
  have h := parity_fprod h36 z hz T 0 B hB
  rw [Nat.sub_zero] at h
  refine le_trans (lower_tInt.mono ?_) h
  intro l
  exact (mul_le_mul_right (h30 T hT z hz B hB l) _).trans (parity_normalize hT _)

end SqueezeSense
end

-- WalshLocal
section
namespace SqueezeSense

variable {t : ℕ}

theorem walshSign_product (x s : Fin t → Bool) :
    walshSign x s = ∏ i, if s i then sgn (x i) else 1 := by
  have he (i : Fin t) : (if s i then sgn (x i) else 1) = (if x i && s i then (-1 : ℝ) else 1) := by
    cases s i <;> simp [sgn]
  simp_rw [he]
  rw [← Finset.prod_filter, Finset.prod_const]
  change walshSign x s = (-1 : ℝ) ^ dotNat x s
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (dotNat x s) with h | h <;> simp [walshSign, dotOdd, h]

theorem walsh_cancel (s : Fin t → Bool) (hs : s ≠ zeroStr t) :
    ∑ x, walshSign x s = 0 := by
  simp_rw [walshSign_product]
  rw [← Fintype.prod_sum (κ := fun _ : Fin t => Bool) (fun i x => if s i then sgn x else 1)]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  cases h : s i <;> simp [h, sgn, zeroStr] at hi ⊢

theorem walsh_zero (x : Fin t → Bool) : walshSign x (zeroStr t) = 1 := by
  simp [walshSign_product, zeroStr]

theorem parity_weighted_sum (f : (Fin t → Bool) → ℝ) (s : Fin t → Bool) (b : Bool) :
    (∑ x ∈ Finset.univ.filter (fun x => dotOdd x s = b), f x) =
      ((∑ x, f x) + sgn b * (∑ x, walshSign x s * f x)) / 2 := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases b <;> cases h : dotOdd x s <;> simp [sgn, walshSign, h]

theorem parity_card_real (s : Fin t → Bool) (hs : s ≠ zeroStr t) (b : Bool) :
    ((Finset.univ.filter (fun x => dotOdd x s = b)).card : ℝ) = 2 ^ t / 2 := by
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, walsh_cancel s hs, mul_zero,
    add_zero] using parity_weighted_sum (fun _ => 1) s b

theorem avgParityClass_eq {X : Type} (p : (Fin t → Bool) → X → ℝ) (y : X)
    (s : Fin t → Bool) (hs : s ≠ zeroStr t) (b : Bool) :
    avgParityClass p s b y = avgAll (fun x => p x y) + sgn b * walsh p s y := by
  rw [avgParityClass, parity_card_real s hs b, parity_weighted_sum (fun x => p x y), walsh, avgAll, avgAll]
  ring

theorem sum_nonzero_walsh (g : (Fin t → Bool) → ℝ) :
    (∑ s, g s) = g (zeroStr t) + ∑ s ∈ nonzeroStrs t, g s := by
  classical
  have he : nonzeroStrs t = Finset.univ.erase (zeroStr t) := by ext; simp [nonzeroStrs]
  rw [he]
  exact (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm

theorem localF_eq_avgWalsh {X : Type} (p : (Fin t → Bool) → X → ℝ) (y : X)
    (hn : ∀ x, 0 ≤ p x y) :
    localF p y = avgAll (fun s => |walsh p s y|) := by
  have h0 : |walsh p (zeroStr t) y| = avgAll (fun x => p x y) := by
    simp only [walsh, walsh_zero, one_mul]
    exact abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => hn i) (by positivity))
  have he (s : Fin t → Bool) (hs : s ∈ nonzeroStrs t) :
      1 / 2 * |avgParityClass p s true y - avgParityClass p s false y| = |walsh p s y| := by
    have hne := (Finset.mem_filter.mp hs).2
    rw [avgParityClass_eq p y s hne, avgParityClass_eq p y s hne]
    generalize walsh p s y = u
    generalize avgAll (fun x => p x y) = a
    rw [show a + sgn true * u - (a + sgn false * u) = (-2 : ℝ) * u by simp [sgn]; ring,
      abs_mul]
    norm_num
    ring
  have hsum := Finset.sum_congr (s₁ := nonzeroStrs t) rfl he
  unfold localF avgNonzeroR
  rw [hsum]
  conv_rhs => rw [avgAll, sum_nonzero_walsh, h0]
  by_cases ht : t = 0
  · subst t
    have hempty : nonzeroStrs 0 = ∅ := by
      ext s
      have he' : s = zeroStr 0 := funext fun i => Fin.elim0 i
      simp [nonzeroStrs, he']
    simp [hempty]
  · have hne : (2 : ℝ)^t - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ (by norm_num) ht).ne'
    field_simp

end SqueezeSense
end

-- WalshFactor
section
namespace SqueezeSense
variable {a b t : ℕ}

noncomputable def walshCoeff (f : (Fin t → Bool) → ℝ) (s : Fin t → Bool) : ℝ :=
  avgAll fun x => walshSign x s * f x

noncomputable def walshAvg (f : (Fin t → Bool) → ℝ) : ℝ :=
  avgAll fun s => |walshCoeff f s|

theorem walshSign_append (x s : Fin a → Bool) (y r : Fin b → Bool) :
    walshSign (Fin.append x y) (Fin.append s r) = walshSign x s * walshSign y r := by
  simp only [walshSign_product]
  rw [Fin.prod_univ_add]
  simp

theorem avgAll_product (f : (Fin (a+b) → Bool) → ℝ)
    (g : (Fin a → Bool) → ℝ) (h : (Fin b → Bool) → ℝ)
    (he : ∀ x y, f (Fin.append x y) = g x * h y) :
    avgAll f = avgAll g * avgAll h := by
  unfold avgAll
  rw [← Equiv.sum_comp (Fin.appendEquiv a b) f, Fintype.sum_prod_type]
  have h₁ (x : Fin a → Bool) (y : Fin b → Bool) : f (Fin.appendEquiv a b (x,y)) = g x * h y := he x y
  simp only [h₁, ← Finset.mul_sum, ← Finset.sum_mul, pow_add,
    div_mul_div_comm]

theorem walshCoeff_mul (f : (Fin (a+b) → Bool) → ℝ)
    (g : (Fin a → Bool) → ℝ) (h : (Fin b → Bool) → ℝ)
    (he : ∀ x y, f (Fin.append x y) = g x * h y) (s : Fin a → Bool) (r : Fin b → Bool) :
    walshCoeff f (Fin.append s r) = walshCoeff g s * walshCoeff h r := by
  unfold walshCoeff
  apply avgAll_product
  intro x y
  rw [he, walshSign_append]
  ring

theorem walshAvg_mul (f : (Fin (a+b) → Bool) → ℝ)
    (g : (Fin a → Bool) → ℝ) (h : (Fin b → Bool) → ℝ)
    (he : ∀ x y, f (Fin.append x y) = g x * h y) :
    walshAvg f = walshAvg g * walshAvg h := by
  unfold walshAvg
  apply avgAll_product
  intro s r
  rw [walshCoeff_mul f g h he, abs_mul]

theorem walshAvg_const_mul (c : ℝ) (hc : 0 ≤ c) (f : (Fin t → Bool) → ℝ) :
    walshAvg (fun x => c * f x) = c * walshAvg f := by
  have he (s : Fin t → Bool) : walshCoeff (fun x => c * f x) s = c * walshCoeff f s := by
    simp only [walshCoeff, avgAll, mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]
  simp only [walshAvg, avgAll, he, abs_mul, abs_of_nonneg hc, ← Finset.mul_sum, mul_div_assoc]

theorem walshAvg_zero (t : ℕ) : walshAvg (fun _ : Fin t → Bool => 0) = 0 := by
  simp [walshAvg, walshCoeff, avgAll]

theorem walshAvg_leaf : walshAvg (fun _ : Fin 0 → Bool => 1) = 1 := by
  simp [walshAvg, walshCoeff, avgAll, walshSign_product]

theorem walshAvg_localF {X : Type} (p : (Fin t → Bool) → X → ℝ) (y : X)
    (hn : ∀ x, 0 ≤ p x y) : walshAvg (fun x => p x y) = localF p y :=
  (localF_eq_avgWalsh p y hn).symm

end SqueezeSense
end

-- WalshTree
section
namespace SqueezeSense
open MeasureTheory

private theorem pwCoin (y : E2) : 0 ≤ coinDens y := by
  unfold coinDens
  split <;> norm_num

private theorem pwGauss (μ y : E2) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ g2 μ v y := by
  unfold g2
  positivity

private theorem pwUnit (U : UTree) {v : ℝ} (hv : 0 ≤ v) (m : ℝ) (ys : List E2) :
    0 ≤ U.dens v m ys := by
  induction U generalizing ys with
  | leaf => cases ys <;> simp [UTree.dens]
  | coin next ih =>
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys => exact mul_nonneg (pwCoin y) (ih y ys)
  | exp d a b next ih =>
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys => exact mul_nonneg (pwGauss _ y hv) (ih y ys)

theorem pwDens_nonneg (B : TTree) {v : ℝ} (hv : 0 ≤ v) (m : ℕ → ℝ) (t : ℕ) (l : List TOut) :
    0 ≤ B.dens v m t l := by
  induction B generalizing t l with
  | leaf => cases l <;> simp [TTree.dens]
  | coin next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y => exact mul_nonneg (pwCoin y) (ih y _ _)
      | inr ys => simp [TTree.dens]
  | cond2 u a b next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y => rw [TTree.dens]; exact mul_nonneg (pwGauss _ y hv) (ih y _ _)
      | inr ys => simp [TTree.dens]
  | unit U next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y => simp [TTree.dens]
      | inr ys => exact mul_nonneg (pwUnit U hv _ ys) (ih ys _ _)

theorem pwDens_congr (B : TTree) (v : ℝ) (t : ℕ) (l : List TOut)
    {m m' : ℕ → ℝ} (he : ∀ i, t ≤ i → m i = m' i) : B.dens v m t l = B.dens v m' t l := by
  induction B generalizing t l with
  | leaf => cases l <;> simp [TTree.dens]
  | coin next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y => rw [TTree.dens,TTree.dens,ih y t l he]
      | inr ys => simp [TTree.dens]
  | cond2 u a b next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y =>
        rw [TTree.dens,TTree.dens,ih y (t+u) l (fun i hi => he i (by omega))]
        simp_rw [fun j : Fin u => he (t + j) (by omega)]
      | inr ys => simp [TTree.dens]
  | unit U next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y => simp [TTree.dens]
      | inr ys =>
        rw [TTree.dens,TTree.dens,he t le_rfl,ih ys (t+1) l (fun i hi => he i (by omega))]

private def pwStream {n : ℕ} (t : ℕ) (x : Fin n → Bool) (i : ℕ) : ℝ :=
  bit (extendBits x (i-t))

private lemma pwHead {u n : ℕ} (t : ℕ) (x : Fin u → Bool) (y : Fin n → Bool) (j : Fin u) :
    pwStream t (Fin.append x y) (t + j) = bit (x j) := by
  have hj : (j : ℕ) < u + n := by omega
  simp only [pwStream, extendBits, Nat.add_sub_cancel_left, dif_pos hj]
  change bit (Fin.append x y (Fin.castAdd n j)) = _
  simp

private lemma pwTail {u n : ℕ} (t : ℕ) (x : Fin u → Bool) (y : Fin n → Bool)
    (i : ℕ) (hi : t+u ≤ i) :
    pwStream t (Fin.append x y) i = pwStream (t+u) y i := by
  unfold pwStream extendBits
  by_cases hj : i - (t+u) < n
  · rw [dif_pos (by omega : i-t < u+n), dif_pos hj]
    have he : (⟨i-t, by omega⟩ : Fin (u+n)) = Fin.natAdd u (⟨i-(t+u), hj⟩ : Fin n) :=
      Fin.ext (by simp; omega)
    rw [he, Fin.append_right]
  · rw [dif_neg (by omega : ¬ i-t < u+n), dif_neg hj]

private theorem pwLocal (B : TTree) {v : ℝ} (hv : 0 ≤ v) (t n : ℕ)
    (hB : B.Valid ((t+n : ℕ) : ℝ) (t+n) t) (l : List TOut) :
    walshAvg (fun x : Fin n → Bool => B.dens v (pwStream t x) t l) = B.fProd v l := by
  induction B generalizing t n l with
  | leaf =>
    rw [TTree.Valid] at hB
    have hn : n = 0 := by omega
    subst n
    cases l <;> simp only [TTree.dens,TTree.fProd,walshAvg_leaf,walshAvg_zero]
  | coin next ih =>
    rw [TTree.Valid] at hB
    cases l with
    | nil => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
    | cons o l =>
      cases o with
      | inl y =>
        simp only [TTree.dens,TTree.fProd]
        rw [walshAvg_const_mul _ (pwCoin y),ih y t n (hB y)]
      | inr ys => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
  | cond2 u a b next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨_, hu, _, _, hn⟩ := hB
    cases l with
    | nil => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
    | cons o l =>
      cases o with
      | inr ys => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
      | inl y =>
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : u ≤ n)
        have hb := hn y
        rw [← Nat.add_assoc] at hb
        rw [TTree.fProd, ← ih y (t+u) k hb l, ← walshAvg_localF (pParity v a b) y (fun _ => pwGauss _ _ hv)]
        apply walshAvg_mul
        intro x w
        rw [TTree.dens, pwDens_congr (next y) _ _ _ (pwTail t x w)]
        simp only [pParity, pwHead]
  | unit U next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨hu, _, hn⟩ := hB
    cases l with
    | nil => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
    | cons o l =>
      cases o with
      | inl y => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
      | inr ys =>
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
        have hb := hn ys
        rw [← Nat.add_assoc] at hb
        rw [TTree.fProd, ← ih ys (t+1) k hb l, ← walshAvg_localF (pParityUnit v U) ys (fun _ => pwUnit U hv _ ys)]
        apply walshAvg_mul
        intro x w
        have he := pwHead t x w 0
        simp only [Fin.val_zero, Nat.add_zero] at he
        rw [TTree.dens, he, pwDens_congr (next ys) _ _ _ (pwTail t x w)]
        rfl

theorem walshAvg_dens {T : ℕ} (B : TTree) (hB : B.IsTTimeTree T) {v : ℝ} (hv : 0 ≤ v)
    (l : List TOut) :
    walshAvg (fun x : Fin T → Bool => B.dens v (extendBlock (bitsToReal x)) 0 l) =
      B.fProd v l := by
  have he (x : Fin T → Bool) : extendBlock (bitsToReal x) = pwStream 0 x := by
    funext i
    simp only [extendBlock,pwStream,extendBits,Nat.sub_zero]
    split <;> rfl
  simp_rw [he]
  exact pwLocal B hv 0 T (by simpa [TTree.IsTTimeTree] using hB) l

end SqueezeSense
end

-- WalshParity
section
namespace SqueezeSense
open MeasureTheory

variable {T : ℕ}

private theorem measurableBitsEmbedding : MeasurableEmbedding (bitsToReal (T := T)) := by
  refine ⟨?_, measurable_of_countable _, fun s _ => ((Set.to_countable s).image _).measurableSet⟩
  intro a b h
  funext i
  have hi : bit (a i) = bit (b i) := congrFun h i
  cases ha : a i <;> cases hb : b i <;> simp [bit, ha, hb] at hi ⊢

theorem leafParity_eq (s : Fin T → Bool) (B : TTree) {v : ℝ} (hv : 0 ≤ v)
    (l : List TOut) :
    B.leafLaw v (parityLaw T s) l = ENNReal.ofReal
      ((∑ x ∈ parityClass s, B.dens v (extendBlock (bitsToReal x)) 0 l) / (parityClass s).card) := by
  have hn : (parityClass s).Nonempty := ⟨_, zero_mem_parityClass s⟩
  have hc : 0 < ((parityClass s).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  let P := PMF.uniformOfFinset (parityClass s) hn
  change (∫⁻ x, ENNReal.ofReal (B.dens v (extendBlock x) 0 l) ∂(P.toMeasure.map bitsToReal)) = _
  rw [measurableBitsEmbedding.lintegral_map, lintegral_fintype,
    ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => pwDens_nonneg _ hv _ _ _), div_eq_mul_inv, Finset.sum_mul]
  simp only [P, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFinset_apply, mul_ite, mul_zero, ← Finset.sum_filter]
  simp

private theorem ediff_ofReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ediff (ENNReal.ofReal a) (ENNReal.ofReal b) = ENNReal.ofReal |a-b| := by
  unfold ediff
  rw [← ENNReal.ofReal_sub _ hb, ← ENNReal.ofReal_sub _ ha]
  rcases le_total a b with h|h
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), zero_add, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), add_zero, abs_of_nonneg (sub_nonneg.mpr h)]

/-- For each nonzero secret, the change in the transcript density is exactly
the Walsh coefficient of the likelihood at that secret. -/
private theorem leafParity_diff (s : Fin T → Bool) (hs : s ≠ zeroStr T)
    (B : TTree) {v : ℝ} (hv : 0 ≤ v) (l : List TOut) :
    ediff (B.leafLaw v (parityLaw T s) l) (B.leafLaw v (parityLaw T (zeroStr T)) l) =
      ENNReal.ofReal |walshCoeff (fun x : Fin T → Bool => B.dens v (extendBlock (bitsToReal x)) 0 l) s| := by
  let f := fun x : Fin T → Bool => B.dens v (extendBlock (bitsToReal x)) 0 l
  have h₀ : parityClass (zeroStr T) = Finset.univ := by simp [parityClass, dotOdd, dotNat, zeroStr]
  have hf (r : Fin T → Bool) : 0 ≤ (∑ x ∈ parityClass r, f x) / (parityClass r).card :=
    div_nonneg (Finset.sum_nonneg fun _ _ => pwDens_nonneg _ hv _ _ _) (by positivity)
  rw [leafParity_eq s B hv, leafParity_eq (zeroStr T) B hv, ediff_ofReal (hf s) (hf (zeroStr T))]
  change ENNReal.ofReal |(∑ x ∈ parityClass s, f x) / (parityClass s).card -
    (∑ x ∈ parityClass (zeroStr T), f x) / (parityClass (zeroStr T)).card| = _
  rw [h₀, parityClass, parity_weighted_sum f s false, parity_card_real s hs false]
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, sgn, Bool.false_eq_true, if_false]
  change _ = ENNReal.ofReal |walshCoeff f s|
  unfold walshCoeff avgAll
  congr 2
  ring

theorem parity_leaf : L30 := by
  intro T hT z _ B hB l
  have hv : 0 ≤ vz z := by unfold vz; positivity
  let f := fun x : Fin T → Bool => B.dens (vz z) (extendBlock (bitsToReal x)) 0 l
  have ht : 1 < (2:ℝ)^T := one_lt_pow₀ (by norm_num) (by omega)
  rw [avgNonzero, Finset.sum_congr (s₁ := nonzeroStrs T) rfl (fun s hs =>
    leafParity_diff s (Finset.mem_filter.mp hs).2 B hv l), ← walshAvg_dens B hB hv l]
  have he : (2:ENNReal)^T - 1 = ENNReal.ofReal ((2:ℝ)^T-1) := by
    rw [ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [he, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
    ← ENNReal.ofReal_div_of_pos (sub_pos.mpr ht)]
  apply ENNReal.ofReal_le_ofReal
  change (∑ s ∈ nonzeroStrs T, |walshCoeff f s|) / ((2:ℝ)^T-1) ≤
    1 / (1 - (2 : ℝ)⁻¹ ^ T) * walshAvg f
  calc
    _ ≤ (∑ s, |walshCoeff f s|) / ((2:ℝ)^T-1) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => abs_nonneg _)) (sub_nonneg.mpr ht.le)
    _ = _ := by
      unfold walshAvg avgAll
      rw [inv_pow]
      have hne : (2:ℝ)^T - 1 ≠ 0 := (sub_pos.mpr ht).ne'
      field_simp
end SqueezeSense
end

-- LowerLocal
section
open MeasureTheory ProbabilityTheory
namespace SqueezeSense

theorem parity_rates (coin_total : intE2 (fun y => ENNReal.ofReal (coinDens y)) = 1)
    (h31 : L31) (h35 : L35) : L36 := by
  intro z hz
  refine ⟨?_, h35 z hz, ?_⟩
  · intro U hU
    refine (h31 z hz U hU).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have h := Real.exp_le_exp.mpr (show -3 * z^2 ≤ -5 * z^2 / 2 by nlinarith [sq_nonneg z])
    linarith [Real.exp_pos (-3 * z ^ 2)]
  · simp [coin_total]

end SqueezeSense
end

-- HTWeighted
section
namespace SqueezeSense

/-- The two local Walsh modes at a unit node, integrated together. This
form avoids a subadditivity assumption for lower integrals over adaptive paths. -/
def HTWeightedUnit : Prop :=
  ∀ (z : ℝ), 1 ≤ z → ∀ U : UTree, U.Valid 1 1 0 →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      uInt (fun ys => ENNReal.ofReal
        (a * |walsh (pHTUnit (vz z) U) (fun _ => false) ys| +
         b * |walsh (pHTUnit (vz z) U) (fun _ => true) ys|)) ≤
        ENNReal.ofReal (a + b * Real.exp (-gammaZ z))

end SqueezeSense
end

-- UnitOverlap
section
namespace SqueezeSense
open MeasureTheory

private lemma unit_gauss_product (z r s a b : ℝ) (y : E2) :
    g2 (vec2 (r*a) (r*b)) (vz z) y * g2 (vec2 (s*a) (s*b)) (vz z) y =
      Real.exp (-(5 / 2) * z ^ 2 * (r-s)^2 * (a^2+b^2)) *
        (g2 (vec2 (((r+s)/2)*a) (((r+s)/2)*b)) (vz z) y)^2 := by
  have hn (x : ℝ) : ‖y - vec2 (x*a) (x*b)‖ ^ 2 = (y 0 - x*a)^2 + (y 1 - x*b)^2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, vec2, Real.norm_eq_abs]
  have he (x : ℝ) : -(‖y - vec2 (x*a) (x*b)‖ ^ 2) / (2 * vz z) =
      -5 * z^2 * ((y 0 - x*a)^2 + (y 1 - x*b)^2) := by
    rw [hn, vz, div_eq_mul_inv, mul_inv, one_div, inv_inv]
    ring
  unfold g2
  simp only [he]
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_pow, pow_two (Real.exp _), ← Real.exp_add,
    mul_left_comm (Real.exp _), ← Real.exp_add, ← pow_two]
  congr 2
  ring

theorem unit_dens_nonneg (z : ℝ) (U : UTree) (m : ℝ) (ys : List E2) :
    0 ≤ U.dens (vz z) m ys := by
  induction U generalizing ys with
  | leaf => cases ys <;> simp [UTree.dens]
  | coin next ih =>
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys =>
      exact mul_nonneg (by unfold coinDens; split <;> norm_num) (ih y ys)
  | exp d a b next ih =>
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys => exact mul_nonneg (by unfold g2 vz; positivity) (ih y ys)

theorem unit_dens_continuous (v : ℝ) (U : UTree) (ys : List E2) :
    Continuous (fun m => U.dens v m ys) := by
  induction U generalizing ys with
  | leaf => cases ys <;> simp [UTree.dens, continuous_const]
  | coin next ih =>
    cases ys with
    | nil => exact continuous_const
    | cons y ys => exact continuous_const.mul (ih y ys)
  | exp d a b next ih =>
    cases ys with
    | nil => exact continuous_const
    | cons y ys =>
      have hm : Continuous (fun m : ℝ => vec2 (m*a) (m*b)) := by
        unfold vec2
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
          (f := fun m : ℝ => ![m*a,m*b]) ?_
        apply continuous_pi
        intro i
        fin_cases i <;> simp <;> fun_prop
      simp only [UTree.dens, g2]
      exact (continuous_const.mul
        ((((continuous_const.sub hm).norm.pow 2).neg.div_const _).rexp)).mul (ih y ys)

/-- A transcript-wise overlap estimate, even for nonmeasurable policies.
Over a unit interval, the sum of squared observation lengths is at most one. -/
theorem unit_dens_pair (z r s M : ℝ) (hM : (r-s)^2 ≤ M) (U : UTree)
    (t : ℝ) (ht : 0 ≤ t) (hU : U.Valid 1 1 t) (ys : List E2) :
    Real.exp (-(5 / 2) * z^2 * M * (1-t)) * (U.dens (vz z) ((r+s)/2) ys)^2 ≤
      U.dens (vz z) r ys * U.dens (vz z) s ys := by
  induction U generalizing t ys with
  | leaf =>
    rw [UTree.Valid] at hU
    cases ys <;> simp [UTree.dens, hU]
  | coin next ih =>
    rw [UTree.Valid] at hU
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys =>
      simp only [UTree.dens, mul_pow]
      rw [mul_mul_mul_comm (coinDens y), ← pow_two, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ih y t ht (hU y) ys) (sq_nonneg _)
  | exp d a b next ih =>
    rw [UTree.Valid] at hU
    obtain ⟨hd, htd, hab, _, hN⟩ := hU
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys =>
      have h₁ : a^2 + b^2 ≤ d := ((Real.sqrt_le_iff.mp hab).2).trans (by nlinarith)
      have h₂ := mul_le_mul hM h₁ (by positivity) ((sq_nonneg _).trans hM)
      have he :
          Real.exp (-(5/2) * z^2 * M * (1-t)) ≤
            Real.exp (-(5/2) * z^2 * (r-s)^2 * (a^2+b^2)) *
            Real.exp (-(5/2) * z^2 * M * (1-(t+d))) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg z)]
      simp only [UTree.dens, mul_pow]
      rw [mul_mul_mul_comm (g2 _ _ _), unit_gauss_product]
      refine (mul_le_mul_of_nonneg_right he (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans ?_
      rw [mul_mul_mul_comm]
      exact mul_le_mul_of_nonneg_left (ih y (t+d) (by linarith) (hN y) ys)
        (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

end SqueezeSense
end

-- NormGauss
section
open MeasureTheory

namespace SqueezeSense

theorem gauss_total (μ : E2) (v : ℝ) (hv : 0 < v) :
    intE2 (fun y => ENNReal.ofReal (g2 μ v y)) = 1 := by
  let b := (2 * v)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have hn : ∫ y, g2 μ v y = 1 := by
    have h (y : E2) : -(‖y - μ‖ ^ 2) / (2 * v) = -b * ‖y - μ‖ ^ 2 := by
      unfold b
      ring
    simp only [g2, h]
    rw [integral_const_mul, integral_sub_right_eq_self (fun y : E2 => Real.exp (-b * ‖y‖ ^ 2)) μ,
      GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
    norm_num [E2, finrank_euclideanSpace, b]
    field_simp
  have hi : Integrable (g2 μ v) volume := by
    by_contra h
    have h0 := integral_undef h
    rw [hn] at h0
    exact one_ne_zero h0
  have hp : 0 ≤ᵐ[volume] (g2 μ v) := by
    refine ae_of_all _ fun y => ?_
    change 0 ≤ g2 μ v y
    unfold g2
    positivity
  rw [intE2, ← ofReal_integral_eq_lintegral_ofReal hi hp, hn, ENNReal.ofReal_one]

theorem coin_total : intE2 (fun y => ENNReal.ofReal (coinDens y)) = 1 := by
  let S := Set.Icc (0 : Fin 2 → ℝ) 1
  have hs : MeasurableSet S := measurableSet_Icc
  let C := WithLp.ofLp (p := 2) ⁻¹' S
  have hc : MeasurableSet C := hs.preimage (PiLp.volume_preserving_ofLp (Fin 2)).measurable
  have h (y : E2) : ENNReal.ofReal (coinDens y) = C.indicator (fun _ => (1 : ENNReal)) y := by
    have he : y ∈ C ↔ (0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1) := by
      change (∀ i, 0 ≤ y i) ∧ (∀ i, y i ≤ 1) ↔ _
      simp only [Fin.forall_fin_two]
      tauto
    simp [Set.indicator, he, coinDens, apply_ite ENNReal.ofReal]
  simp only [intE2, h]
  rw [lintegral_indicator hc, setLIntegral_one]
  rw [show volume C = volume S from
    (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hs.nullMeasurableSet]
  simp [S, Real.volume_Icc_pi]

end SqueezeSense
end

-- UnitLinear
section
namespace SqueezeSense
open MeasureTheory
namespace UnitLinear

/-- Node kernels are normalised with respect to Lebesgue measure. No regularity is
required for the map from an observation to the next tree. -/
private structure Law (K : ℝ → E2 → ℝ) : Prop where
  meas : Measurable (Function.uncurry K)
  cont : ∀ y, Continuous (fun m => K m y)
  nonneg : ∀ m y, 0 ≤ K m y
  total : ∀ m, intE2 (fun y => ENNReal.ofReal (K m y)) = 1

private lemma Law.mass {K : ℝ → E2 → ℝ} (hK : Law K) (m : ℝ) :
    Integrable (K m) volume ∧ (∫ y, K m y) = 1 := by
  have hm : Measurable (K m) := hK.meas.comp (measurable_const.prodMk measurable_id)
  have hp : 0 ≤ᵐ[volume] K m := ae_of_all _ (hK.nonneg m)
  have he := hK.total m
  unfold intE2 at he
  exact ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).2 (by rw [he]; simp)⟩,
    by rw [integral_eq_lintegral_of_nonneg_ae hp hm.aestronglyMeasurable, he, ENNReal.toReal_one]⟩

private lemma Law.mixture {K : ℝ → E2 → ℝ} (hK : Law K) (p f : ℝ → ℝ)
    (hp : Continuous p) (hf : Continuous f) :
    Integrable (fun y => ∫ x, f (p x) * K (p x) y ∂(ampLaw : Measure ℝ)) volume ∧
    (∫ y, ∫ x, f (p x) * K (p x) y ∂(ampLaw : Measure ℝ)) =
      ∫ x, f (p x) ∂(ampLaw : Measure ℝ) := by
  let F := fun (x : ℝ) (y : E2) => f (p x) * K (p x) y
  have hF : Measurable (Function.uncurry F) :=
    ((hf.comp hp).measurable.comp measurable_fst).mul
      (hK.meas.comp ((hp.measurable.comp measurable_fst).prodMk measurable_snd))
  have hI : Integrable (Function.uncurry F) ((ampLaw : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (hK.mass (p x)).1.const_mul (f (p x)), ?_⟩
    have he (x : ℝ) : (∫ y, ‖F x y‖) = ‖f (p x)‖ := by
      simp only [F, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK.nonneg _ _)]
      rw [integral_const_mul, (hK.mass (p x)).2, mul_one]
    simp only [Function.uncurry, he]
    exact (hf.comp hp).norm.integrableOn_Icc
  refine ⟨hI.integral_prod_right, (integral_integral_swap (f := F) hI).symm.trans ?_⟩
  simp only [F, integral_const_mul, (hK.mass _).2, mul_one]

private noncomputable def mass (p q : ℝ → ℝ) (r a b c : ℝ) (f : ℝ → ℝ) : ℝ :=
  a * (∫ x, f (p x) ∂(ampLaw : Measure ℝ)) + b * (∫ x, f (q x) ∂(ampLaw : Measure ℝ)) - c * f r

private lemma conserve {K : ℝ → E2 → ℝ} (hK : Law K) (p q : ℝ → ℝ)
    (hp : Continuous p) (hq : Continuous q) (r a b c : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun y => mass p q r a b c (fun m => f m * K m y)) volume ∧
    (∫ y, mass p q r a b c (fun m => f m * K m y)) = mass p q r a b c f := by
  obtain ⟨h₁, e₁⟩ := hK.mixture p f hp hf
  obtain ⟨h₂, e₂⟩ := hK.mixture q f hq hf
  obtain ⟨hi, he⟩ := hK.mass r
  have hL : Integrable (fun y => a * (∫ x, f (p x) * K (p x) y ∂(ampLaw : Measure ℝ)) +
      b * (∫ x, f (q x) * K (q x) y ∂(ampLaw : Measure ℝ))) volume :=
    (h₁.const_mul a).add (h₂.const_mul b)
  have hR := (hi.const_mul (f r)).const_mul c
  refine ⟨hL.sub hR, ?_⟩
  unfold mass
  rw [integral_sub hL hR, integral_add (h₁.const_mul a) (h₂.const_mul b), integral_const_mul,
     integral_const_mul b, integral_const_mul c, integral_const_mul (f r), he, mul_one, e₁, e₂]

private lemma coin_law : Law (fun _ => coinDens) := by
  have hm (i : Fin 2) : Measurable fun y : E2 => y i :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).measurable
  have hc : Measurable coinDens := by
    unfold coinDens
    exact Measurable.ite ((measurableSet_le measurable_const (hm 0)).inter
      ((measurableSet_le (hm 0) measurable_const).inter
        ((measurableSet_le measurable_const (hm 1)).inter
          (measurableSet_le (hm 1) measurable_const)))) measurable_const measurable_const
  refine ⟨hc.comp measurable_snd, fun _ => continuous_const, ?_, fun _ => coin_total⟩
  intros
  unfold coinDens
  split <;> norm_num

private lemma gauss_law (z : ℝ) (hz : 1 ≤ z) (a b : ℝ) :
    Law (fun m => g2 (vec2 (m*a) (m*b)) (vz z)) := by
  have hm : Continuous (fun m : ℝ => vec2 (m*a) (m*b)) := by
    unfold vec2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (f := fun m : ℝ => ![m*a,m*b]) ?_
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hv : 0 < vz z := by
    have : 0 < z := by linarith
    unfold vz
    positivity
  refine ⟨?_, ?_, ?_, fun m => gauss_total _ _ hv⟩
  · apply Continuous.measurable
    change Continuous (fun x : ℝ × E2 => g2 (vec2 (x.1*a) (x.1*b)) (vz z) x.2)
    unfold g2
    exact continuous_const.mul
      ((((continuous_snd.sub (hm.comp continuous_fst)).norm.pow 2).neg.div_const _).rexp)
  · intro y
    unfold g2
    exact continuous_const.mul ((((continuous_const.sub hm).norm.pow 2).neg.div_const _).rexp)
  · intros; unfold g2; positivity

variable {Φ : (ℝ → ℝ) → ℝ} {v : ℝ}
private def Good (Φ : (ℝ → ℝ) → ℝ) (v : ℝ) (U : UTree) : Prop :=
    ∀ (f : ℝ → ℝ), Continuous f → (∀ l : List E2, 0 ≤ Φ (fun m => f m * U.dens v m l)) →
      0 ≤ Φ f ∧ uInt (fun l => ENNReal.ofReal (Φ (fun m => f m * U.dens v m l))) ≤
        ENNReal.ofReal (Φ f)

private lemma step (h₀ : Φ (fun _ => 0) = 0)
    (hΦ : ∀ (K : ℝ → E2 → ℝ), Law K → ∀ (f : ℝ → ℝ), Continuous f →
      Integrable (fun y => Φ (fun m => f m * K m y)) volume ∧
      (∫ y, Φ (fun m => f m * K m y)) = Φ f)
    (U : UTree) (K : ℝ → E2 → ℝ) (hK : Law K) (N : E2 → UTree)
    (he : ∀ m, U.dens v m [] = 0)
    (hn : ∀ m y l, U.dens v m (y::l) = K m y * (N y).dens v m l)
    (ih : ∀ y, Good Φ v (N y)) : Good Φ v U := by
  intro f hf h
  let F := fun y m => f m * K m y
  have eq (y : E2) (l : List E2) :
      (fun m => f m * U.dens v m (y::l)) =
      (fun m => F y m * (N y).dens v m l) := by
    funext m
    rw [hn, ← mul_assoc]
  have hh (y : E2) := ih y (F y) (hf.mul (hK.cont y))
    (fun l => (eq y l) ▸ h (y::l))
  have hpos : ∀ y, 0 ≤ Φ (F y) := fun y => (hh y).1
  obtain ⟨hint, hsum⟩ := hΦ K hK f hf
  constructor
  · rw [← hsum]
    exact integral_nonneg hpos
  · refine (uInt_cons_le _).trans ?_
    simp only [he, mul_zero, h₀, ENNReal.ofReal_zero, zero_add, eq]
    refine (lower_intE2.mono (fun y => (hh y).2)).trans ?_
    unfold intE2
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hpos), hsum]

/-- A nonnegative terminal payoff coming from a signed linear combination
of signal laws is bounded by its starting signed mass. The inductive
claim also establishes nonnegativity after each partial transcript. -/
private theorem good (z : ℝ) (hz : 1 ≤ z) (p q : ℝ → ℝ) (hp : Continuous p)
    (hq : Continuous q) (r a b c : ℝ) (U : UTree) :
    Good (mass p q r a b c) (vz z) U := by
  have h₀ : mass p q r a b c (fun _ => 0) = 0 := by simp [mass]
  have hΦ := fun K (hK : Law K) => conserve hK p q hp hq r a b c
  induction U with
  | leaf =>
      intro f _ h
      refine ⟨by simpa [UTree.dens] using h [], (uInt_cons_le _).trans ?_⟩
      simp only [UTree.dens, mul_one, mul_zero, h₀, ENNReal.ofReal_zero, lower_uInt.zero,
        lower_intE2.zero, add_zero, le_refl]
  | coin N ih =>
    exact step h₀ hΦ _ _ coin_law N (fun _ => rfl) (fun _ _ _ => rfl) ih
  | exp d a' b' N ih =>
    exact step h₀ hΦ _ _ (gauss_law z hz a' b') N (fun _ => rfl) (fun _ _ _ => rfl) ih

end UnitLinear

theorem unit_linear (z : ℝ) (hz : 1 ≤ z) (U : UTree) (_hU : U.Valid 1 1 0)
    (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q) (r a b c : ℝ)
    (h : ∀ ys : List E2, 0 ≤
      a * (∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)) +
      b * (∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ)) - c * U.dens (vz z) r ys) :
    uInt (fun ys => ENNReal.ofReal (
      a * (∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)) +
      b * (∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ)) - c * U.dens (vz z) r ys)) ≤
      ENNReal.ofReal (a + b - c) := by
  have ht := UnitLinear.good z hz p q hp hq r a b c U (fun _ => 1) continuous_const
    (fun ys => by simpa only [UnitLinear.mass, one_mul] using h ys)
  simpa [UnitLinear.mass, integral_const, probReal_univ] using ht.2
end SqueezeSense
end

-- UnitMixture
section
namespace SqueezeSense
open MeasureTheory

private lemma unit_abs_bound {P Q R δ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (h : 4*δ*R^2 ≤ P*Q) :
    |P-Q| ≤ (1+δ)*(P+Q) - 4*δ*R := by
  have h₁ : 4*δ*R ≤ δ*P+Q := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_left h hδ, sq_nonneg (δ*P-Q)]
  have h₂ : 4*δ*R ≤ δ*Q+P := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_left h hδ, sq_nonneg (δ*Q-P)]
  rw [abs_le]
  constructor <;> linarith [mul_nonneg hδ hP, mul_nonneg hδ hQ]

theorem unit_mix_overlap (z : ℝ) (U : UTree) (hU : U.Valid 1 1 0)
    (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q) (r M δ : ℝ)
    (hmid : ∀ x : ℝ, (p x + q x)/2 = r)
    (hM : ∀ x ∈ Set.Icc (1/2 : ℝ) (3/2), (p x - q x)^2 ≤ M)
    (hδ : δ = Real.exp (-(5/2) * z^2 * M)/4) (ys : List E2) :
    |(∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)) -
     (∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ))| ≤
    (1+δ)*((∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)) +
           (∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ))) -
    4*δ*U.dens (vz z) r ys := by
  let μ : Measure ℝ := ampLaw
  let P := fun x => U.dens (vz z) (p x) ys
  let Q := fun x => U.dens (vz z) (q x) ys
  let R := U.dens (vz z) r ys
  have hP : Integrable P μ := ((unit_dens_continuous (vz z) U ys).comp hp).integrableOn_Icc
  have hQ : Integrable Q μ := ((unit_dens_continuous (vz z) U ys).comp hq).integrableOn_Icc
  have ha : ∀ᵐ x ∂μ, x ∈ Set.Icc (1/2 : ℝ) (3/2) :=
    ae_restrict_mem measurableSet_Icc
  have hd : 0 ≤ δ := by rw [hδ]; positivity
  have he : ∀ᵐ x ∂μ, |P x - Q x| ≤ (1+δ)*(P x + Q x) - 4*δ*R := by
    filter_upwards [ha] with x hx
    apply unit_abs_bound (unit_dens_nonneg _ _ _ _) (unit_dens_nonneg _ _ _ _)
      (unit_dens_nonneg _ _ _ _) hd
    have hu := unit_dens_pair z (p x) (q x) M (hM x hx) U 0 le_rfl hU ys
    rw [hmid, sub_zero, mul_one] at hu
    have h4 : 4*δ = Real.exp (-(5/2) * z^2 * M) := by rw [hδ]; ring
    rw [h4]
    exact hu
  change |(∫ x, P x ∂μ) - (∫ x, Q x ∂μ)| ≤
    (1+δ)*((∫ x, P x ∂μ) + (∫ x, Q x ∂μ)) - 4*δ*R
  rw [← integral_sub hP hQ]
  refine (abs_integral_le_integral_abs).trans ?_
  have hc : Integrable (fun _ => 4*δ*R) μ := integrable_const _
  have hab := (hP.add hQ).const_mul (1+δ)
  refine (integral_mono_ae (hP.sub hQ).abs (hab.sub hc) he).trans ?_
  change (∫ x, (1+δ)*(P+Q) x - 4*δ*R ∂μ) ≤ _
  rw [integral_sub hab hc, integral_const_mul, Pi.add_def, integral_add hP hQ, integral_const,
    probReal_univ, one_smul]

theorem unit_l41_nonneg (z : ℝ) (_hz : 1 ≤ z) (U : UTree)
    (x : Fin 1 → Bool) (ys : List E2) :
    0 ≤ pHTUnit (vz z) U x ys :=
  integral_nonneg (fun _ => unit_dens_nonneg _ _ _ _)

/-- Linear majorant for the weighted sum of average mass and absolute bias.
The subtracted density is the same for every value of the random amplitude. -/
theorem unit_mix (z : ℝ) (hz : 1 ≤ z) (U : UTree) (hU : U.Valid 1 1 0)
    (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q) (r M δ : ℝ)
    (hmid : ∀ x : ℝ, (p x + q x)/2 = r)
    (hM : ∀ x ∈ Set.Icc (1/2 : ℝ) (3/2), (p x - q x)^2 ≤ M)
    (hδ : δ = Real.exp (-(5/2) * z^2 * M)/4)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    uInt (fun ys => ENNReal.ofReal
      (a * (((∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)) +
             (∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ)))/2) +
       b * (|(∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)) -
             (∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ))|/2))) ≤
    ENNReal.ofReal (a + b * (1 - δ)) := by
  let P := fun ys => ∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)
  let Q := fun ys => ∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ)
  let R := fun ys => U.dens (vz z) r ys
  let w := (a+b*(1+δ))/2
  let c := 2*b*δ
  have h₀ (ys : List E2) :
      0 ≤ a * ((P ys + Q ys)/2) + b * (|P ys - Q ys|/2) := by
    have hP : 0 ≤ P ys := integral_nonneg fun _ => unit_dens_nonneg _ _ _ _
    have hQ : 0 ≤ Q ys := integral_nonneg fun _ => unit_dens_nonneg _ _ _ _
    positivity
  have h₁ (ys : List E2) :
      a * ((P ys + Q ys)/2) + b * (|P ys - Q ys|/2) ≤
        w * P ys + w * Q ys - c * R ys := by
    have hd : |P ys - Q ys| ≤ (1+δ)*(P ys + Q ys) - 4*δ*R ys :=
      unit_mix_overlap z U hU p q hp hq r M δ hmid hM hδ ys
    dsimp only [w, c]
    linarith only [mul_le_mul_of_nonneg_left hd hb]
  refine le_trans ?_ ((unit_linear z hz U hU p q hp hq r w w c
    (fun ys => (h₀ ys).trans (h₁ ys))).trans ?_)
  · exact lower_uInt.mono fun ys => ENNReal.ofReal_le_ofReal (h₁ ys)
  · apply ENNReal.ofReal_le_ofReal
    exact le_of_eq (by dsimp [w,c]; ring)

theorem unit_l31 (z : ℝ) (hz : 1 ≤ z) (U : UTree) (hU : U.Valid 1 1 0)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    uInt (fun ys => ENNReal.ofReal
      (a * ((pParityUnit (vz z) U (fun _ => false) ys +
             pParityUnit (vz z) U (fun _ => true) ys)/2) +
       b * (|pParityUnit (vz z) U (fun _ => false) ys -
             pParityUnit (vz z) U (fun _ => true) ys|/2))) ≤
    ENNReal.ofReal (a + b * (1 - Real.exp (-5*z^2/2)/4)) := by
  have h := unit_mix z hz U hU (fun _ => 0) (fun _ => 1) continuous_const continuous_const
    (1/2) 1 (Real.exp (-5*z^2/2)/4) (by intro; norm_num) (by intros; norm_num)
    (by congr 2; ring) a b ha hb
  simpa [pParityUnit, bit, integral_const, probReal_univ] using h

theorem unit_l41 (z : ℝ) (hz : 1 ≤ z) (U : UTree) (hU : U.Valid 1 1 0)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    uInt (fun ys => ENNReal.ofReal
      (a * ((pHTUnit (vz z) U (fun _ => false) ys +
             pHTUnit (vz z) U (fun _ => true) ys)/2) +
       b * (|pHTUnit (vz z) U (fun _ => false) ys -
             pHTUnit (vz z) U (fun _ => true) ys|/2))) ≤
    ENNReal.ofReal (a + b * (1 - Real.exp (-45*z^2/2)/4)) := by
  have h := unit_mix z hz U hU (fun x => x) (fun x => -x) continuous_id continuous_id.neg
    0 9 (Real.exp (-45*z^2/2)/4) (by intro; ring)
    (by intro x hx; nlinarith [hx.1, hx.2]) (by congr 2; ring) a b ha hb
  simpa [pHTUnit, sgn] using h

end SqueezeSense
end

-- UnitWrappers
section
namespace SqueezeSense

private theorem unit_sum_bool (f : (Fin 1 → Bool) → ℝ) :
    (∑ x, f x) = f (fun _ => false) + f (fun _ => true) := by
  let e : (Fin 1 → Bool) ≃ Bool :=
    ⟨fun x => x 0, fun b _ => b,
      fun x => funext fun i => congrArg x (Subsingleton.elim 0 i), fun _ => rfl⟩
  simpa [e, add_comm] using
    (Fintype.sum_equiv e f (fun b => f (fun _ => b)) (fun x => congrArg f (e.left_inv x).symm))

private theorem unit_walsh_pos {X : Type} (p : (Fin 1 → Bool) → X → ℝ) (y : X)
    (hp : ∀ x, 0 ≤ p x y) :
    |walsh p (fun _ => false) y| = (p (fun _ => false) y + p (fun _ => true) y)/2 := by
  simp only [walsh, avgAll, unit_sum_bool, walshSign_product, Fin.prod_univ_one,
    Bool.false_eq_true, if_false, one_mul, pow_one]
  exact abs_of_nonneg (div_nonneg (add_nonneg (hp _) (hp _)) (by norm_num))

private theorem unit_walsh_neg {X : Type} (p : (Fin 1 → Bool) → X → ℝ) (y : X) :
    |walsh p (fun _ => true) y| = |p (fun _ => false) y - p (fun _ => true) y|/2 := by
  simp [walsh, avgAll, unit_sum_bool, walshSign_product, sgn, abs_div,
    sub_eq_add_neg]

theorem of_unit_mixture_parity : L31 := by
  intro z hz U hU
  let p := pParityUnit (vz z) U
  have hP (y : List E2) (x : Fin 1 → Bool) : 0 ≤ p x y := unit_dens_nonneg _ _ _ _
  refine le_trans ?_ ((unit_l31 z hz U hU (1/2) (1/2) (by norm_num) (by norm_num)).trans ?_)
  · apply lower_uInt.mono
    intro y
    apply ENNReal.ofReal_le_ofReal
    change localF p y ≤ _
    rw [localF_eq_avgWalsh p y (hP y), avgAll, unit_sum_bool, unit_walsh_pos p y (hP y),
      unit_walsh_neg]
    unfold p
    exact le_of_eq (by ring)
  · apply ENNReal.ofReal_le_ofReal
    linarith [Real.add_one_le_exp (-(1/12) * Real.exp (-5*z^2/2)), Real.exp_pos (-5*z^2/2)]

theorem of_unit_mixture_testing : L41 := by
  intro z hz U hU σ
  have hfalse := unit_l41 z hz U hU 1 0 zero_le_one le_rfl
  have htrue := unit_l41 z hz U hU 0 1 le_rfl zero_le_one
  let p := pHTUnit (vz z) U
  have hP (y : List E2) : ∀ x, 0 ≤ p x y := fun x => unit_l41_nonneg z hz U x y
  have hσ : σ = fun _ => σ 0 := funext fun i => congrArg σ (Subsingleton.elim i 0)
  rw [hσ]
  cases σ 0 with
  | false =>
    have he (y : List E2) := unit_walsh_pos (pHTUnit (vz z) U) y (hP y)
    simp only [he]
    simpa [hw] using hfalse
  | true =>
    simp only [unit_walsh_neg]
    have hh : hw (fun _ : Fin 1 => true) = 1 := by simp [hw]
    rw [hh, Nat.cast_one, mul_one]
    refine le_trans ?_ (le_trans htrue ?_)
    · simp only [one_mul, zero_mul, zero_add, le_refl]
    apply ENNReal.ofReal_le_ofReal
    linarith [Real.add_one_le_exp (-(1/6) * Real.exp (-45*z^2/2)), Real.exp_pos (-45*z^2/2)]

theorem of_unit_mixture_weighted : HTWeightedUnit := by
  intro z hz U hU a b ha hb
  refine le_trans ?_ ((unit_l41 z hz U hU a b ha hb).trans ?_)
  · apply lower_uInt.mono
    intro y
    rw [unit_walsh_pos _ _ (fun x => unit_l41_nonneg z hz U x y), unit_walsh_neg]
  · apply ENNReal.ofReal_le_ofReal
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hb)
    unfold gammaZ
    have hm := Real.exp_le_exp.mpr (show -25*z^2 ≤ -45*z^2/2 by nlinarith [sq_nonneg z])
    linarith [Real.add_one_le_exp (-(Real.exp (-25*z^2)/30)), Real.exp_pos (-25*z^2)]

end SqueezeSense
end

-- ParityFactor
section
open MeasureTheory

namespace SqueezeSense

private lemma large_parity_prefix (t z : ℝ) (hz : 1 ≤ z) (ht : 20*z ≤ t) :
    4 * Real.sqrt 5 * t * z / (Real.sqrt Real.pi * (2 : ℝ) ^ (t / 2)) ≤
    (3/4) * Real.exp (-t / 90) := by
  have ht20 : 20 ≤ t := by linarith
  have h0 : 0 ≤ t := by linarith
  have hexp : (300:ℝ) ≤ Real.exp 6 := by
    have h := Real.sum_le_exp_of_nonneg (x := 6) (by norm_num) 9
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hbase : (t / 20)^2 ≤ Real.exp ((3/10)*t - 6) := by
    have h0' : t / 20 ≤ Real.exp ((3/20)*t - 3) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    rw [show (3/10)*t - 6 = ((3/20)*t - 3) + ((3/20)*t - 3) by ring, Real.exp_add, ← sq]
    gcongr
  have he : 300 * (t/20)^2 ≤ Real.exp ((3/10)*t) := by
    calc
      _ ≤ Real.exp 6 * Real.exp ((3/10)*t-6) := by gcongr
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hlog : 0.68 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hs : Real.sqrt 5 ≤ 3 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hp : (3:ℝ)/2 ≤ Real.sqrt Real.pi :=
    Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
  rw [div_le_iff₀ (by positivity), Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 4 * 3 * t * (t / 20) := by gcongr; linarith
    _ ≤ (3/4) * (3/2) * (300 * (t/20)^2) := by nlinarith [sq_nonneg t]
    _ ≤ (3/4) * Real.sqrt Real.pi * Real.exp ((3/10)*t) := by gcongr
    _ ≤ (3/4) * Real.sqrt Real.pi * Real.exp (-t / 90 + Real.log 2 * (t/2)) := by
      gcongr
      nlinarith
    _ = _ := by rw [Real.exp_add]; ring

lemma parity_numeric_bound (z : ℝ) (hz : 1 ≤ z) (t : ℕ) (ht : 2 ≤ t)
    (v : ℝ) (hv : 0 ≤ v)
    (h33 : v ≤ 4 * Real.sqrt 5 * t * z / (Real.sqrt Real.pi * (2 : ℝ) ^ ((t : ℝ) / 2)) +
        2 * Real.exp (-(t : ℝ) ^ 2 / 2))
    (h34 : v ≤ Real.exp (-(1 / 3) * Real.exp (-5 * z ^ 2 / 2))) :
    1 / (2:ℝ)^t + (1 - 1 / (2:ℝ)^t) * v ≤
    Real.exp (-(Real.exp (-3 * z ^ 2)) * t / 90) := by
  have hu : 1 / (2:ℝ)^t ≤ 1/4 := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht
    exact one_div_le_one_div_of_le (by norm_num) (by norm_num at h; exact h)
  by_cases ht' : (t:ℝ) ≤ 20*z
  · let x := Real.exp (-5*z^2 / 2)
    have hx : 0 < x := Real.exp_pos _
    have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
    have hgap : v ≤ 1 - x/4 := by
      refine h34.trans ?_
      change Real.exp (-(1/3:ℝ) * x) ≤ _
      rw [show -(1/3:ℝ) * x = -(x/3) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x/3))
        (show 0 ≤ 1 - x/4 by linarith)
      nlinarith
    have hcomp : Real.exp (-3*z^2) * t / 90 ≤ 3*x/16 := by
      have hz' : (3/2)*z ≤ Real.exp (z^2/2) := by
        rw [show z^2/2 = 1/2 + (z^2-1)/2 by ring, Real.exp_add]
        exact mul_le_mul (by linarith [Real.add_one_le_exp (1/2)])
          (by nlinarith [sq_nonneg (z-1), Real.add_one_le_exp ((z^2-1)/2)])
          (by linarith) (by positivity)
      have he : x = Real.exp (-3*z^2)*Real.exp (z^2/2) := by
        unfold x
        rw [← Real.exp_add]
        ring_nf
      rw [he]
      nlinarith [mul_le_mul_of_nonneg_left (show (t:ℝ) ≤ (27/2)*Real.exp (z^2/2) by linarith)
        (Real.exp_pos (-3*z^2)).le]
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [mul_le_mul_of_nonneg_left hgap (show 0 ≤ 1-1/(2:ℝ)^t by linarith),
      mul_le_mul_of_nonneg_right hu hx.le]
  · have ht20 : 20 ≤ (t:ℝ) := by linarith
    have hlog : 0.68 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hrate : Real.exp (-3*z^2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
    have htail : 2 * Real.exp (-(t:ℝ)^2 / 2) ≤ (1/8) * Real.exp (-(t:ℝ)/90) := by
      have hk : (16:ℝ) ≤ Real.exp ((t:ℝ)^2/2 - t/90) :=
        le_trans (by nlinarith) (Real.add_one_le_exp _)
      have hh := mul_le_mul_of_nonneg_right hk (Real.exp_pos (-(t:ℝ)^2/2)).le
      rw [← Real.exp_add, show (t:ℝ)^2/2 - t/90 + (-(t:ℝ)^2/2) = -(t:ℝ)/90 by ring] at hh
      linarith
    have hu' : 1 / (2:ℝ)^t ≤ 1/8 * Real.exp (-(t:ℝ)/90) := by
      rw [div_le_iff₀ (by positivity), ← Real.rpow_natCast]
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), mul_assoc, ← Real.exp_add]
      have hh := Real.add_one_le_exp (-(t:ℝ)/90 + Real.log 2 * (t:ℝ))
      nlinarith
    refine le_trans (b := Real.exp (-(t:ℝ)/90)) ?_ (Real.exp_le_exp.mpr ?_)
    · nlinarith [large_parity_prefix t z hz (le_of_not_ge ht'),
        mul_nonneg (by positivity : 0 ≤ 1/(2:ℝ)^t) hv]
    · nlinarith

private lemma integral_avg_all {t : ℕ} (f : (Fin t → Bool) → E2 → ℝ)
    (hm : ∀ x, Measurable (f x)) (hn : ∀ x y, 0 ≤ f x y) :
    eLpNorm (fun y => avgAll fun x => f x y) 1 volume =
      (∑ x, eLpNorm (f x) 1 volume) / (2:ENNReal)^t := by
  have hf (y : E2) : 0 ≤ avgAll (fun x => f x y) :=
    div_nonneg (Finset.sum_nonneg (fun i _ => hn i y)) (by positivity)
  simp only [eLpNorm_one_eq_lintegral_enorm, Real.enorm_eq_ofReal_abs,
    abs_of_nonneg (hf _), abs_of_nonneg (hn _ _)]
  have h (y : E2) : ENNReal.ofReal (avgAll fun x => f x y) =
      ((2:ENNReal)^t)⁻¹ * ∑ x, ENNReal.ofReal (f x y) := by
    rw [avgAll, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun x _ => hn x y),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]
  simp_rw [h]
  rw [lintegral_const_mul' _ _ (by simp), lintegral_finsetSum _ (fun i _ => (hm i).ennreal_ofReal),
    ENNReal.div_eq_inv_mul]

private lemma local_parity_integral (z : ℝ) (hz : 1 ≤ z) (t : ℕ) (a b : Fin t → ℝ) :
    eLpNorm (localF (pParity (vz z) a b)) 1 volume =
      (1 + ∑ s ∈ nonzeroStrs t, eLpNorm (walsh (pParity (vz z) a b) s) 1 volume) /
      (2:ENNReal)^t := by
  let p := pParity (vz z) a b
  have hz' : 0 < z := by linarith
  have hv : 0 < vz z := by unfold vz; positivity
  have hp (x) : Continuous (p x) := by unfold p pParity g2; fun_prop
  have hn (x y) : 0 ≤ p x y := by unfold p pParity g2; positivity
  have hw (s) : Measurable (fun y => |walsh p s y|) := by
    apply Continuous.measurable
    unfold walsh avgAll
    fun_prop
  have hl : localF p = fun y => avgAll (fun s => |walsh p s y|) :=
    funext fun y => localF_eq_avgWalsh p y (fun x => hn x y)
  have hnorm (s) : eLpNorm (fun y => |walsh p s y|) 1 volume = eLpNorm (walsh p s) 1 volume := by
    simp [eLpNorm_one_eq_lintegral_enorm, Real.enorm_eq_ofReal_abs]
  have h0 : eLpNorm (walsh p (zeroStr t)) 1 volume = 1 := by
    have he : walsh p (zeroStr t) = fun y => avgAll (fun x => p x y) := by
      funext y
      simp [walsh, walsh_zero]
    have hmass (x) : eLpNorm (p x) 1 volume = 1 := by
      simp only [eLpNorm_one_eq_lintegral_enorm, Real.enorm_eq_ofReal_abs, abs_of_nonneg (hn x _)]
      exact gauss_total _ _ hv
    rw [he, integral_avg_all p (fun x => (hp x).measurable) hn]
    simp [hmass, ENNReal.div_self]
  change eLpNorm (localF p) 1 volume = _
  rw [hl, integral_avg_all _ hw (fun _ _ => abs_nonneg _)]
  simp_rw [hnorm]
  rw [nonzeroStrs, Finset.filter_ne',
      ← Finset.add_sum_erase Finset.univ (fun s => eLpNorm (walsh p s) 1 volume)
        (Finset.mem_univ (zeroStr t)), h0]

theorem parity_factor (h33 : L33) (h34 : L34) : L35 := by
  intro z hz t ht a b hab
  let v := avgNonzero (T := t) (fun σ => eLpNorm (walsh (pParity (vz z) a b) σ) 1 volume)
  have hA := h33 z hz t ht a b hab
  have hB := h34 z hz t ht a b hab
  have hv : v ≠ ⊤ := (lt_of_le_of_lt hB ENNReal.ofReal_lt_top).ne
  have ht' : 1 < (2:ℝ)^t := one_lt_pow₀ (by norm_num) (by omega)
  have hn : ENNReal.ofReal ((2:ℝ)^t - 1) = 2^t - 1 := by
    rw [ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_pow (by norm_num)]
    simp
  have hN : 0 < (2 : ENNReal)^t - 1 := by rw [← hn]; exact ENNReal.ofReal_pos.mpr (by linarith)
  have hfin : (2 : ENNReal)^t - 1 ≠ ⊤ := by rw [← hn]; exact ENNReal.ofReal_ne_top
  have hbound := parity_numeric_bound z hz t ht v.toReal ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hA)
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hB)
  rw [local_parity_integral z hz t a b]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hbound)
  rw [show 1/(2:ℝ)^t + (1 - 1/(2:ℝ)^t) * v.toReal =
    (1 + ((2:ℝ)^t - 1) * v.toReal)/(2:ℝ)^t by field_simp]
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add (by norm_num)
    (mul_nonneg (by linarith) ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal hv, hn,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  unfold v avgNonzero
  rw [ENNReal.mul_div_cancel hN.ne' hfin]
end SqueezeSense
end

-- ParityTail
section
open MeasureTheory

namespace SqueezeSense
namespace ParityTail

private def box (t : ℕ) : Set E2 :=
  WithLp.ofLp (p := 2) ⁻¹' Set.Icc (fun _ : Fin 2 => -2*(t:ℝ)) (fun _ => 2*(t:ℝ))

private theorem box_meas (t : ℕ) : MeasurableSet (box t) :=
  measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin 2)).measurable

private theorem box_vol (t : ℕ) :
    volume (box t) = (ENNReal.ofReal (4*t))^2 := by
  rw [box, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show 2*(t:ℝ) - -2*t = 4*t by ring]

private theorem inner_le (t : ℕ) (f : E2 → ℝ) (hf : Continuous f) :
    (∫⁻ y in box t, ‖f y‖ₑ) ≤ eLpNorm f 2 volume * ENNReal.ofReal (4*t) := by
  rw [← eLpNorm_one_eq_lintegral_enorm]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := 2) (by norm_num)
    hf.aestronglyMeasurable).trans ?_
  rw [Measure.restrict_apply_univ, box_vol, ← ENNReal.rpow_natCast_mul]
  norm_num
  exact mul_le_mul_left (eLpNorm_mono_measure f Measure.restrict_le_self) _

private theorem far {t : ℕ} {μ y : E2} (hx : ∀ i : Fin 2, |μ i| ≤ t) (hy : y ∉ box t) :
    (t:ℝ) ≤ ‖y - μ‖ := by
  by_contra! h
  apply hy
  have hb (i : Fin 2) : |y i| ≤ 2 * t := by
    have hu : |y i - μ i| ≤ ‖y-μ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y-μ) i
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hu.trans h.le)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hx i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨fun i => by simpa [neg_mul] using (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩

private theorem coord_le {t : ℕ} (a : Fin t → ℝ) (x : Fin t → Bool)
    (ha : ∀ i, a i ^ 2 ≤ 1) : |∑ j, a j * bit (x j)| ≤ t := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (1 : ℝ) ?_).trans (by simp)
  intro i _
  cases h : x i
  · simp [bit]
  · simp only [bit, if_true, mul_one]
    exact abs_le.mpr ⟨by nlinarith [ha i],by nlinarith [ha i]⟩

private theorem compare_gauss {t : ℕ} {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/2)
    {μ y : E2} (hy : (t:ℝ) ≤ ‖y - μ‖) :
    g2 μ v y ≤ 2 * Real.exp (-(t:ℝ)^2/2) * g2 μ (2*v) y := by
  have hsq : (t:ℝ)^2 ≤ ‖y-μ‖^2 := by gcongr
  have h : -‖y-μ‖^2 / (2*v) ≤ -(t:ℝ)^2/2 + -‖y-μ‖^2 / (2*(2*v)) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hv' (sq_nonneg (t:ℝ))]
  unfold g2
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h)
    (show 0 ≤ (2 * Real.pi * v)⁻¹ by positivity)).trans ?_
  rw [Real.exp_add]
  exact le_of_eq (by field_simp)

private theorem outer_le (z : ℝ) (hz : 1 ≤ z) {t : ℕ} (a b : Fin t → ℝ)
    (hab : ∀ i, a i ^ 2 + b i ^ 2 ≤ 1) (σ : Fin t → Bool) :
    (∫⁻ y in (box t)ᶜ, ‖walsh (pParity (vz z) a b) σ y‖ₑ) ≤
      ENNReal.ofReal (2 * Real.exp (-(t:ℝ)^2/2)) := by
  let w := 2 * Real.exp (-(t:ℝ)^2/2)
  let μ (x : Fin t → Bool) := vec2 (∑ j, a j * bit (x j)) (∑ j, b j * bit (x j))
  let g (x : Fin t → Bool) (y : E2) := g2 (μ x) (2 * vz z) y
  have hw : 0 ≤ w := by unfold w; positivity
  have hv : 0 < vz z := by
    have h : 0 < z := by linarith
    unfold vz
    positivity
  have hv' : vz z ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith : 2 ≤ 10*z^2)
  have hm (x : Fin t → Bool) (i : Fin 2) : |μ x i| ≤ t := by
    fin_cases i
    · exact coord_le a x fun j => by nlinarith [hab j, sq_nonneg (b j)]
    · exact coord_le b x fun j => by nlinarith [hab j, sq_nonneg (a j)]
  have hg (x : Fin t → Bool) (y : E2) : 0 ≤ g x y := by unfold g g2; positivity
  have hgm (x : Fin t → Bool) : Measurable (fun y => ENNReal.ofReal (g x y)) := by
    have hcg : Continuous (g x) := by unfold g g2; fun_prop
    exact hcg.measurable.ennreal_ofReal
  have hgn (x : Fin t → Bool) :
      (∫⁻ y, ENNReal.ofReal (g x y)) = 1 :=
    gauss_total (μ x) _ (by positivity)
  let major := fun y => ENNReal.ofReal (w / 2^t) *
    ∑ x, ENNReal.ofReal (g x y)
  have hmaj : (∫⁻ y, major y) = ENNReal.ofReal w := by
    unfold major
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ (fun x _ => hgm x)]
    simp_rw [hgn]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => zero_le_one),
      ← ENNReal.ofReal_mul (by positivity)]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, div_mul_cancel₀ _ (by positivity : (2:ℝ)^t ≠ 0)]
  change _ ≤ ENNReal.ofReal w
  rw [← hmaj]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := (box t)ᶜ)) (le_refl major))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (box_meas t).compl] with y hy
  unfold major
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_sum_of_nonneg (fun x _ => hg x y),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [walsh, avgAll, abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^t),
    div_mul_eq_mul_div, Finset.mul_sum]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum ?_)) (by positivity)
  intro x _
  have hsign : |walshSign x σ| = 1 := by unfold walshSign; split <;> norm_num
  rw [abs_mul, hsign, one_mul, abs_of_nonneg (show 0 ≤ pParity (vz z) a b x y by
    unfold pParity g2; positivity)]
  exact compare_gauss hv hv' (far (hm x) hy)

end ParityTail
end SqueezeSense

namespace SqueezeSense
open ParityTail

private theorem avgLinear {t : ℕ} (ht : 2 ≤ t) {f g : (Fin t → Bool) → ENNReal}
    (c d : ENNReal) (h : ∀ s, f s ≤ g s * c + d) :
    avgNonzero f ≤ avgNonzero g * c + d := by
  have hc : ((nonzeroStrs t).card : ENNReal) = 2^t - 1 := by
    rw [nonzeroStrs, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [ENNReal.natCast_sub]
  have hn : (2:ENNReal)^t - 1 ≠ 0 :=
    (tsub_pos_iff_lt.mpr (one_lt_pow₀ (by norm_num) (by omega))).ne'
  have hfin : (2:ENNReal)^t - 1 ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) tsub_le_self
  unfold avgNonzero
  refine (ENNReal.div_le_div_right (Finset.sum_le_sum (fun s _ => h s)) _).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, hc,
    ENNReal.add_div, mul_comm _ d, ENNReal.mul_div_cancel_right hn hfin,
    div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

/-- Compare the Walsh L¹ and L² norms inside the square of side 4t.
Outside, each Gaussian density is dominated by its doubled-variance
counterpart times the tail factor. -/
theorem parity_tail (h32 : L32) : L33 := by
  intro z hz t ht a b hab
  have hz' : 0 < z := by linarith
  let f := fun s => walsh (pParity (vz z) a b) s
  have hcont (s) : Continuous (f s) := by
    unfold f walsh avgAll pParity g2
    fun_prop
  have hcmp (s : Fin t → Bool) : eLpNorm (f s) 1 volume ≤
      eLpNorm (f s) 2 volume * ENNReal.ofReal (4*t) + ENNReal.ofReal (2 * Real.exp (-(t:ℝ)^2/2)) := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← lintegral_add_compl _ (box_meas t)]
    exact add_le_add (inner_le t _ (hcont s)) (outer_le z hz a b hab s)
  refine (avgLinear ht _ _ hcmp).trans ?_
  refine (add_le_add (mul_le_mul_left (h32 z hz t ht a b hab) _) le_rfl).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity),Real.sqrt_div (by norm_num)]
  exact le_of_eq (by congr 2; ring)
end SqueezeSense
end

-- WalshEnergy
section
open MeasureTheory

namespace SqueezeSense
namespace WalshEnergy

private lemma orthog {t : ℕ} (x y : Fin t → Bool) :
    ∑ s, walshSign x s * walshSign y s = if x = y then (2:ℝ)^t else 0 := by
  split
  next h =>
    subst y
    have h1 (s : Fin t → Bool) : walshSign x s * walshSign x s = 1 := by
      unfold walshSign
      split <;> norm_num
    simp [h1]
  next h =>
    simp_rw [walshSign_product, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin t => Bool) (fun i b =>
      (if b then sgn (x i) else 1) * (if b then sgn (y i) else 1))]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy, sgn] at hi ⊢

private lemma parseval {t : ℕ} (p : (Fin t → Bool) → E2 → ℝ) (y : E2) :
    ∑ s, (walsh p s y)^2 = (∑ x, (p x y)^2) / (2:ℝ)^t := by
  have oneTerm (s : Fin t → Bool) :
      (walsh p s y)^2 = (∑ x, ∑ w, (walshSign x s * walshSign w s) *
          (p x y * p w y)) / ((2:ℝ)^t)^2 := by
    unfold walsh avgAll
    rw [div_pow, sq (∑ _, _), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => by ring
  simp_rw [oneTerm]
  rw [← Finset.sum_div, Finset.sum_comm]
  have inner (x : Fin t → Bool) :
      (∑ s, ∑ w, (walshSign x s * walshSign w s) *
          (p x y * p w y)) = (2:ℝ)^t * (p x y)^2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, orthog, ite_mul, zero_mul]
    simp [sq]
  simp_rw [inner]
  rw [← Finset.mul_sum]
  field_simp

private lemma gaussian_sq (μ : E2) (v : ℝ) (hv : 0 < v) :
    (∫⁻ y, ENNReal.ofReal (g2 μ v y ^ 2)) = ENNReal.ofReal (1/(4 * Real.pi * v)) := by
  have he (y : E2) : g2 μ v y ^ 2 = 1 / (4 * Real.pi * v) * g2 μ (v/2) y := by
    unfold g2
    rw [mul_pow, ← Real.exp_nat_mul]
    push_cast
    rw [show 2 * (-‖y - μ‖ ^ 2 / (2 * v)) = -‖y - μ‖ ^ 2 / (2 * (v/2)) by ring]
    field_simp
    ring
  have hm := gauss_total μ (v/2) (by positivity)
  unfold intE2 at hm
  simp_rw [he, ENNReal.ofReal_mul (show 0 ≤ 1 / (4 * Real.pi * v) by positivity)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hm, mul_one]

private lemma norm_sq (f : E2 → ℝ) :
    eLpNorm f 2 volume ^ 2 = ∫⁻ y, ENNReal.ofReal (f y ^ 2) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
  norm_num only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _)]

private lemma energy (z : ℝ) (hz : 1 ≤ z) (t : ℕ) (a b : Fin t → ℝ) :
    (∑ s, eLpNorm (walsh (pParity (vz z) a b) s) 2 volume ^ 2) =
      ENNReal.ofReal (5 * z ^ 2 / (2 * Real.pi)) := by
  let p := pParity (vz z) a b
  have hz0 : 0 < z := by linarith
  have hv : 0 < vz z := by unfold vz; positivity
  have cp (x) : Continuous (p x) := by unfold p pParity g2; fun_prop
  have cw (s) : Continuous (walsh p s) := by
    unfold walsh avgAll
    fun_prop
  have hs (x) : (∫⁻ y, ENNReal.ofReal (p x y ^ 2)) = ENNReal.ofReal (1/(4*Real.pi*vz z)) :=
    gaussian_sq _ _ hv
  change (∑ s, eLpNorm (walsh p s) 2 volume ^ 2) = _
  simp_rw [norm_sq]
  rw [← lintegral_finsetSum _ (fun s _ => show Measurable (fun y => ENNReal.ofReal (walsh p s y ^ 2)) from ((cw s).pow 2).measurable.ennreal_ofReal)]
  have he (y) : (∑ s, ENNReal.ofReal (walsh p s y ^ 2)) =
      ENNReal.ofReal (((2:ℝ)^t)⁻¹) * ∑ x, ENNReal.ofReal (p x y ^ 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), parseval, div_eq_inv_mul,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (fun x _ => show Measurable (fun y => ENNReal.ofReal (p x y ^ 2)) from ((cp x).pow 2).measurable.ennreal_ofReal)]
  simp_rw [hs]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold vz
  field_simp
  ring

private lemma mean_sq {t : ℕ} (ht : 2 ≤ t) (f : (Fin t → Bool) → ENNReal) (M : ℝ)
    (hm : 0 ≤ M) (h : (∑ s, (f s)^2) ≤ ENNReal.ofReal M) :
    avgNonzero f ≤ ENNReal.ofReal (Real.sqrt (2*M / (2:ℝ)^t)) := by
  have hf (s : Fin t → Bool) : f s ≠ ⊤ := by
    have hh := lt_of_le_of_lt ((Finset.single_le_sum (f := fun s => (f s)^2)
      (fun _ _ => bot_le) (Finset.mem_univ s)).trans h) ENNReal.ofReal_lt_top
    intro hs
    simp [hs] at hh
  let g := fun s => (f s).toReal
  let S := nonzeroStrs t
  have card : S.card = 2^t - 1 := by
    simp [S, nonzeroStrs, Finset.filter_ne']
  have htwo : 2 ≤ (2:ℝ)^t :=
    le_trans (by norm_num : (2:ℝ) ≤ 2^2) (pow_le_pow_right₀ (by norm_num) ht)
  have hc : (S.card : ℝ) = 2^t - 1 := by
    rw [card, Nat.cast_sub (one_le_pow₀ (by norm_num))]
    simp
  have hg : (∑ s ∈ S, g s ^ 2) ≤ M := by
    apply (ENNReal.ofReal_le_ofReal_iff hm).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    simp only [g, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hf _)]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)) h
  have hpos : 0 < (S.card : ℝ) := by linarith
  have hg' : (∑ s ∈ S, g s) / S.card ≤ Real.sqrt (2*M / (2:ℝ)^t) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have cs : (∑ s ∈ S, g s)^2 ≤ S.card * (∑ s ∈ S, g s^2) := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) g
    calc
      _ ≤ (S.card : ℝ) * M * (2:ℝ)^t := by
        exact mul_le_mul_of_nonneg_right (cs.trans (by gcongr)) (by positivity)
      _ ≤ 2*M*S.card^2 := by
        have := mul_nonneg (mul_nonneg hpos.le hm) (show 0 ≤ 2*(S.card:ℝ) - 2^t by linarith)
        nlinarith only [this]
  have hfinal := ENNReal.ofReal_le_ofReal hg'
  rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg),
    hc, ENNReal.ofReal_sub _ (show (0:ℝ) ≤ 1 by norm_num), ENNReal.ofReal_pow (show (0:ℝ) ≤ 2 by norm_num)] at hfinal
  simpa [avgNonzero, S, g, ENNReal.ofReal_toReal (hf _)] using hfinal

end WalshEnergy

theorem parity_l2 : L32 := by
  intro z hz t ht a b _
  have h := WalshEnergy.mean_sq ht _ _ (by positivity) (WalshEnergy.energy z hz t a b).le
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [show 2 * (5 * z ^ 2 / (2 * Real.pi)) / (2:ℝ)^t =
    5 / Real.pi * z ^ 2 / (2:ℝ)^t by ring, Real.sqrt_div (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith), Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by norm_num)]
  ring_nf
end SqueezeSense
end

-- PairGauss
section
namespace SqueezeSense
open MeasureTheory

private lemma gauss_prod_center (z : ℝ) (u v y : E2) :
    g2 u (vz z) y * g2 v (vz z) y =
      Real.exp (-(5 / 2) * z ^ 2 * ‖u-v‖^2) *
        (g2 ((1/2:ℝ) • (u+v)) (vz z) y)^2 := by
  have he (x : E2) : -(‖y - x‖ ^ 2) / (2 * vz z) =
      -5 * z^2 * ‖y-x‖^2 := by
    rw [vz, div_eq_mul_inv, mul_inv, one_div, inv_inv]
    ring
  unfold g2
  simp only [he]
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_pow, pow_two (Real.exp _), ← Real.exp_add,
    mul_left_comm (Real.exp _), ← Real.exp_add, ← pow_two]
  congr 2
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
  ring

private lemma abs_pair_real {P Q R δ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (h : 2*δ*R^2 ≤ P*Q) :
    |P-Q|/2 + 2*δ*R ≤ ((1+δ)/2)*(P+Q) := by
  have h₁ : 4*δ*R ≤ δ*P+2*Q := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_left h hδ, sq_nonneg (δ*P-2*Q)]
  have h₂ : 4*δ*R ≤ δ*Q+2*P := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_left h hδ, sq_nonneg (δ*Q-2*P)]
  rcases le_total P Q with h' | h'
  · rw [abs_of_nonpos (sub_nonpos.mpr h')]
    linarith [mul_nonneg hδ hP]
  · rw [abs_of_nonneg (sub_nonneg.mpr h')]
    linarith [mul_nonneg hδ hQ]

private lemma gauss_int (μ : E2) (z : ℝ) (hz : 1 ≤ z) :
    Integrable (g2 μ (vz z)) volume ∧ (∫ y, g2 μ (vz z) y) = 1 := by
  have hn : ∀ y, 0 ≤ g2 μ (vz z) y := fun y => by unfold g2 vz; positivity
  have hz0 : 0 < z := by linarith
  have h := gauss_total μ (vz z) (by unfold vz; positivity)
  have hi : Integrable (g2 μ (vz z)) volume := by
    refine ⟨(show Continuous (g2 μ (vz z)) from by unfold g2; fun_prop).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [Real.enorm_eq_ofReal (hn _)]
    exact lt_of_eq_of_lt h ENNReal.one_lt_top
  exact ⟨hi, ENNReal.ofReal_eq_one.mp ((ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ hn)).trans h)⟩

/-- Gaussian overlap via a pointwise majorant involving the midpoint density. -/
theorem gauss_pair_l1 (z : ℝ) (hz : 1 ≤ z) (u v : E2) (D : ℝ) (h : ‖u - v‖ ^ 2 ≤ D) :
    (∫⁻ y, ENNReal.ofReal (|g2 u (vz z) y - g2 v (vz z) y| / 2)) ≤
      ENNReal.ofReal (1 - Real.exp (-(5 / 2) * z^2 * D) / 2) := by
  let δ := Real.exp (-(5 / 2) * z^2 * D) / 2
  let m := (1/2:ℝ) • (u+v)
  let P := g2 u (vz z)
  let Q := g2 v (vz z)
  let R := g2 m (vz z)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have ha (y : E2) : |P y-Q y|/2 + 2*δ*R y ≤ ((1+δ)/2)*(P y+Q y) := by
    refine abs_pair_real (by unfold P g2 vz; positivity) (by unfold Q g2 vz; positivity)
      (by unfold R g2 vz; positivity) hδ ?_
    dsimp only [P,Q,R,m,δ]
    rw [gauss_prod_center, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left h (by nlinarith [sq_nonneg z])
  obtain ⟨hP,hu⟩ := gauss_int u z hz
  obtain ⟨hQ,hv⟩ := gauss_int v z hz
  obtain ⟨hR,hm⟩ := gauss_int m z hz
  have hd : Integrable (fun y => |P y - Q y|/2) volume := (hP.sub hQ).abs.div_const _
  have hg := integral_mono (hd.add (hR.const_mul (2*δ)))
    ((hP.add hQ).const_mul ((1+δ)/2)) ha
  simp only [Pi.add_apply] at hg
  rw [integral_add hd (hR.const_mul _), integral_const_mul, hm, integral_const_mul,
    integral_add hP hQ, hu,hv] at hg
  rw [← ofReal_integral_eq_lintegral_ofReal hd (ae_of_all _ (fun y => by
    change 0 ≤ |P y-Q y|/2
    positivity))]
  apply ENNReal.ofReal_le_ofReal
  change (∫ y, |P y-Q y|/2) ≤ 1-δ
  linarith only [hg]

end SqueezeSense
end

-- CoeffPair
section
open MeasureTheory

namespace SqueezeSense
namespace WalshPair

variable {t : ℕ}

def flip (i : Fin t) : (Fin t → Bool) ≃ (Fin t → Bool) where
  toFun x := fun j => if j = i then !(x j) else x j
  invFun x := fun j => if j = i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

@[simp] lemma flip_eq (i : Fin t) (x : Fin t → Bool) : flip i x i = !(x i) := by simp [flip]
lemma flip_ne {i j : Fin t} (x : Fin t → Bool) (h : j ≠ i) : flip i x j = x j := by simp [flip,h]

lemma sign_flip (s : Fin t → Bool) (i : Fin t) (hi : s i = true) (x : Fin t → Bool) :
    walshSign (flip i x) s = -walshSign x s := by
  simp only [walshSign_product]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← Finset.prod_erase_mul _
    (fun j => if s j then sgn (x j) else 1) (Finset.mem_univ i)]
  have he := Finset.prod_congr (s₁ := Finset.univ.erase i) (s₂ := Finset.univ.erase i)
    (f := fun j => if s j then sgn (flip i x j) else 1)
    (g := fun j => if s j then sgn (x j) else 1) rfl
    (fun j hj => by rw [flip_ne x (Finset.mem_erase.mp hj).1])
  rw [he, flip_eq]
  cases hx : x i <;> simp [hi, sgn]

lemma paired_bound (s : Fin t → Bool) (i : Fin t) (hi : s i = true)
    (f : (Fin t → Bool) → E2 → ℝ) (y : E2) :
    |walsh f s y| ≤ avgAll (fun x => |f x y - f (flip i x) y| / 2) := by
  have he (x : Fin t → Bool) :
      walshSign x s * f x y + walshSign (flip i x) s * f (flip i x) y =
      walshSign x s * (f x y - f (flip i x) y) := by rw [sign_flip s i hi x]; ring
  have hu : ∑ x, walshSign x s * f x y =
      (∑ x, walshSign x s * (f x y - f (flip i x) y)) / 2 := by
    simp_rw [← he, Finset.sum_add_distrib]
    rw [Equiv.sum_comp (flip i) (fun x => walshSign x s * f x y)]
    ring
  unfold walsh avgAll
  rw [hu, abs_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by positivity : (0:ℝ) < 2^t), ← Finset.sum_div]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by norm_num)) (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl ?_))
  intro x _
  rw [abs_mul, show |walshSign x s| = 1 by unfold walshSign; split <;> norm_num, one_mul]

theorem paired_l1 (s : Fin t → Bool) (i : Fin t) (hi : s i = true)
    (f : (Fin t → Bool) → E2 → ℝ) (hf : ∀ x, Measurable (f x)) (C : ENNReal)
    (hC : ∀ x, (∫⁻ y, ENNReal.ofReal (|f x y - f (flip i x) y| / 2)) ≤ C) :
    eLpNorm (walsh f s) 1 volume ≤ C := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  simp_rw [Real.enorm_eq_ofReal_abs]
  refine le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (paired_bound s i hi f y)) ?_
  unfold avgAll
  have hpos (y : E2) (x : Fin t → Bool) (_ : x ∈ Finset.univ) : 0 ≤ |f x y - f (flip i x) y| / 2 := by positivity
  simp_rw [ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^t),
    ENNReal.ofReal_sum_of_nonneg (hpos _), ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul' _ _ (by simp),
    lintegral_finsetSum (f := fun x y => ENNReal.ofReal (|f x y - f (flip i x) y| / 2)) _ (fun x _ => (((hf x).sub (hf (flip i x))).abs.div_const 2).ennreal_ofReal)]
  refine le_trans (mul_le_mul_right (Finset.sum_le_sum fun x _ => hC x) _) ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]

theorem flip_diff {M : Type} [AddCommGroup M] (i : Fin t) (x : Fin t → Bool)
    (g : Fin t → Bool → M) :
    (∑ j, g j (x j)) - (∑ j, g j (flip i x j)) = g i (x i) - g i (!(x i)) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), flip_eq]
  intro j _ hj
  rw [flip_ne x hj, sub_self]

end WalshPair
end SqueezeSense
end

-- ParityUniform
section
open MeasureTheory
namespace SqueezeSense

namespace WalshPair

private lemma center_diff {t : ℕ} (i : Fin t) (a b : Fin t → ℝ)
    (hab : ∀ j, a j^2 + b j^2 ≤ 1) (x : Fin t → Bool) :
    ‖vec2 (∑ j, a j * bit (x j)) (∑ j, b j * bit (x j)) -
      vec2 (∑ j, a j * bit (flip i x j)) (∑ j, b j * bit (flip i x j))‖^2 ≤ 1 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
    vec2, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [flip_diff i x (fun j r => a j * bit r), flip_diff i x (fun j r => b j * bit r)]
  cases hx : x i <;> simpa [bit] using hab i

theorem single_parity (z : ℝ) (hz : 1 ≤ z) (t : ℕ)
    (a b : Fin t → ℝ) (hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1) (s : Fin t → Bool)
    (hs : s ≠ zeroStr t) :
    eLpNorm (walsh (pParity (vz z) a b) s) 1 volume ≤
      ENNReal.ofReal (Real.exp (-(1 / 3) * Real.exp (-5 * z ^ 2 / 2))) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hs
  have hi' : s i = true := by cases h : s i <;> simp [h,zeroStr] at hi ⊢
  refine paired_l1 s i hi' _ (fun x => ?_) _ (fun x => ?_)
  · unfold pParity g2
    fun_prop
  · refine (gauss_pair_l1 z hz _ _ 1 (center_diff i a b hab x)).trans ?_
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.add_one_le_exp _))
    rw [show -(5/2:ℝ) * z^2 * 1 = -5 * z^2 / 2 by ring]
    linarith [Real.exp_pos (-5*z^2/2)]

end WalshPair

theorem parity_uniform : L34 := by
  intro z hz t ht a b hab
  unfold avgNonzero
  refine (ENNReal.div_le_div_right (Finset.sum_le_sum fun s hs =>
    WalshPair.single_parity z hz t a b hab s (Finset.mem_filter.mp hs).2) _).trans ?_
  have hcard : (nonzeroStrs t).card = 2 ^ t - 1 := by
    rw [nonzeroStrs, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have hgt : 1 < (2 : ℕ) ^ t := one_lt_pow₀ (by norm_num) (by omega)
  have hne : ((2 ^ t - 1 : ℕ) : ENNReal) ≠ 0 := by exact_mod_cast (show 2 ^ t - 1 ≠ 0 by omega)
  have he : ((2 ^ t - 1 : ℕ) : ENNReal) = 2 ^ t - 1 := by
    rw [ENNReal.natCast_sub]; simp
  unfold nonzeroStrs at hcard
  rw [Finset.sum_const, nsmul_eq_mul, hcard, ← he, mul_comm, ENNReal.mul_div_cancel_right hne (by simp)]

end SqueezeSense
end


open MeasureTheory ProbabilityTheory SqueezeSense

theorem solution (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (B : TTree) (hB : B.IsTTimeTree T) :
    avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) *
        tInt (fun l => ediff (B.leafLaw (vz z) (parityLaw T s) l)
          (B.leafLaw (vz z) (parityLaw T (zeroStr T)) l))) ≤
      ENNReal.ofReal (Real.exp (-(Real.exp (-3 * z ^ 2)) * T / 90)) := by
  exact (of_tree_parity (parity_leaf) (parity_rates coin_total (of_unit_mixture_parity) (parity_factor (parity_tail (parity_l2)) (parity_uniform)))) T hT z hz B hB
