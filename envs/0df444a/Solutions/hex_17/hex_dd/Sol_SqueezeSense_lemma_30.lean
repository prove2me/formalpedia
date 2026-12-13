-- Prove2me | solution 1 for SqueezeSense.lemma_30
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T19:20:19.591811+00:00
-- url     : https://prove2.me/submissions/f1e652e7-e609-4830-9fcd-ce79990b86be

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

end SqueezeSense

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


open MeasureTheory ProbabilityTheory SqueezeSense

theorem solution (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (B : TTree) (hB : B.IsTTimeTree T)
    (l : List TOut) :
    avgNonzero (T := T) (fun s =>
        ediff (B.leafLaw (vz z) (parityLaw T s) l) (B.leafLaw (vz z) (parityLaw T (zeroStr T)) l)) ≤
      ENNReal.ofReal (1 / (1 - (2 : ℝ)⁻¹ ^ T) * B.fProd (vz z) l) := by
  exact (parity_leaf) T hT z hz B hB l
