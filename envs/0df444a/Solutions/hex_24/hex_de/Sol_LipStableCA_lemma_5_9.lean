-- Prove2me | solution 1 for LipStableCA.lemma_5_9
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:33:05.52576+00:00
-- url     : https://prove2.me/submissions/f0649070-fe34-4bf2-80fc-27eb32af7c93

import Definitions.hex_d2.hex_31.Def_LipStableCA_randomBlock
import Definitions.hex_3a.hex_25.Def_LipStableCA_IsLipschitz

open LipStableCA

open MeasureTheory
open ComplementFreeCA.CFRounding
open Classical

open LipStableCA

open MeasureTheory ProbabilityTheory ComplementFreeCA.CFRounding Classical

private abbrev Assign (n m : ℕ) := (Fin m → Fin (2 ^ blockLevel m)) × (Fin n → Fin (2 ^ blockLevel m))
private abbrev Level (m : ℕ) := Fin (blockLevel m + 1)
private noncomputable def seed {n m : ℕ} (l : Level m) (D : Assign n m) : BlockSeed n m :=
  (l,D,fun _ => 0)

private noncomputable def avg {A : Type} [Fintype A] (f : A → ℝ) := (Fintype.card A : ℝ)⁻¹ * ∑ a, f a

private theorem avg_mono {A : Type} [Fintype A] {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => h a)) (by positivity)

private theorem avg_const {A : Type} [Fintype A] [Nonempty A] (x : ℝ) : avg (fun _ : A => x) = x := by
  simp only [avg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by positivity) _

private theorem avg_sum {A B : Type} [Fintype A] (s : Finset B) (f : B → A → ℝ) :
    avg (fun a => ∑ b ∈ s, f b a) = ∑ b ∈ s, avg (f b) := by
  unfold avg
  rw [Finset.sum_comm,Finset.mul_sum]

private theorem avg_mul {A : Type} [Fintype A] (c : ℝ) (f : A → ℝ) :
    avg (fun a => c * f a) = c * avg f := by unfold avg; rw [← Finset.mul_sum]; ring

private theorem avg_add {A : Type} [Fintype A] (f g : A → ℝ) :
    avg (fun a => f a + g a) = avg f + avg g := by unfold avg; rw [Finset.sum_add_distrib,mul_add]

open MeasureTheory

private theorem weight_nn (z : ℝ) : 0 ≤ weightDensity z := by
  unfold weightDensity; split <;> positivity

private theorem density_cap (z : ℝ) : weightDensity z ≤ 15 / 16 := by
  unfold weightDensity
  split
  · next hz =>
      have h : z^2 ≤ 1 := by nlinarith [hz.1,hz.2]
      nlinarith [sq_nonneg z, mul_nonneg (sq_nonneg z) (sub_nonneg.mpr h)]
  · norm_num

private theorem weight_prob : IsProbabilityMeasure weightLaw := by
  let f := fun z : ℝ => (15 : ℝ)/16 * (1 - z^2)^2
  have hf : Continuous f := by unfold f; fun_prop
  have hp : (∫ z in (-1 : ℝ)..1, f z) = 1 := by
    have he : f = fun z : ℝ => (15 : ℝ)/16 * (1 - 2 * z^2 + z^4) := by funext z; unfold f; ring
    rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_add,
      intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,integral_pow,integral_pow,
      intervalIntegral.integral_const]
    · norm_num
    all_goals apply Continuous.intervalIntegrable; fun_prop
  have hd : (fun z => ENNReal.ofReal (weightDensity z)) =
      (Set.Icc (-1:ℝ) 1).indicator (fun z => ENNReal.ofReal (f z)) := by
    funext z; simp [weightDensity,f,Set.indicator]; split <;> simp
  constructor
  rw [weightLaw,hd,withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_indicator measurableSet_Icc,← ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Icc
      (Filter.Eventually.of_forall (fun z => by change 0 ≤ f z; unfold f; positivity)),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),hp,ENNReal.ofReal_one]

local instance wprob : IsProbabilityMeasure weightLaw := weight_prob

local instance wmeasure_prob (n : ℕ) : IsProbabilityMeasure (weightMeasure n) := by
  unfold weightMeasure; infer_instance

private theorem level_nn (L l : ℕ) : 0 ≤ levelProb L l := by unfold levelProb; split <;> positivity

private theorem level_simple (L l : ℕ) :
    levelProb L l = (if l=0 then (1:ℝ) / 2^(L+1) else 0) + 1 / 2^(l+1) := by
  unfold levelProb
  rw [show ((l:ℤ)+1) = ↑(l+1 : ℕ) by simp,show ((L:ℤ)+1) = ↑(L+1 : ℕ) by simp]
  simp only [zpow_neg,zpow_natCast]
  by_cases h : l = 0
  · simp [h,one_div,add_comm]
  · simp [h,one_div]

private theorem level_sum (L : ℕ) : ∑ l : Fin (L+1), levelProb L l.val = 1 := by
  have ht : ∀ j : ℕ, ∑ l ∈ Finset.range j, (1:ℝ) / 2^(l+1) = 1 - 1 / 2^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ,ih,pow_succ]; field_simp; ring
  rw [Fin.sum_univ_eq_sum_range]
  simp only [level_simple, Finset.sum_add_distrib, ht, Finset.sum_ite_eq',Finset.mem_range,
    Nat.succ_pos,if_true]
  ring

private theorem level_atom (m : ℕ) (l : Level m) :
    levelLaw m {l} = ENNReal.ofReal (levelProb (blockLevel m) l.val) := by
  simp [levelLaw,Measure.finsetSum_apply,Measure.smul_apply,Measure.dirac_apply',Pi.single_apply]

local instance level_prob (m : ℕ) : IsProbabilityMeasure (levelLaw m) := by
  constructor
  rw [levelLaw, Measure.finsetSum_apply]
  simp only [Measure.smul_apply,smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun (l : Level m) _ => level_nn (blockLevel m) l.val),
    level_sum,ENNReal.ofReal_one]

local instance block_prob (n m : ℕ) : IsProbabilityMeasure (blockMeasure n m) := by
  unfold blockMeasure; infer_instance

private theorem avg_eq {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] (f : A → ℝ) : (∫ a, f a ∂uniformOn Set.univ) = avg f := by
  rw [integral_fintype Integrable.of_finite]
  simp [measureReal_def, uniformOn_univ, Measure.count_singleton,avg,Finset.mul_sum]

private theorem block_integral {n m : ℕ} (f : BlockSeed n m → ℝ) (hi : Integrable f (blockMeasure n m))
    (hj : ∀ l, Integrable (fun p : Assign n m × (Fin n → ℝ) => f (l,p))
        ((uniformOn Set.univ).prod (weightMeasure n))) :
    (∫ ω, f ω ∂blockMeasure n m) = ∑ l : Level m, levelProb (blockLevel m) l.val *
        avg (fun D : Assign n m => ∫ z, f (l,D,z) ∂weightMeasure n) := by
  unfold blockMeasure at hi ⊢
  rw [integral_prod _ hi, integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl; intro l _
  rw [smul_eq_mul,measureReal_def,level_atom,ENNReal.toReal_ofReal (level_nn _ _),
      integral_prod _ (hj l),avg_eq]

private theorem block_discrete {n m : ℕ} (f : Level m → Assign n m → ℝ) :
    Integrable (fun ω : BlockSeed n m => f ω.1 ω.2.1) (blockMeasure n m) ∧
    (∫ ω : BlockSeed n m, f ω.1 ω.2.1 ∂blockMeasure n m) =
       ∑ l : Level m, levelProb (blockLevel m) l.val * avg (f l) := by
  have hd : Measurable (fun ω : BlockSeed n m => (ω.1,ω.2.1)) := by fun_prop
  have hi : Integrable (fun ω : BlockSeed n m => f ω.1 ω.2.1) (blockMeasure n m) :=
    (integrable_map_measure (measurable_of_finite (fun p : Level m × Assign n m => f p.1 p.2)).aestronglyMeasurable
      hd.aemeasurable).mp Integrable.of_finite
  refine ⟨hi,?_⟩
  rw [block_integral _ hi]
  · simp
  · intro l
    exact (integrable_map_measure (measurable_of_finite (f l)).aestronglyMeasurable
      measurable_fst.aemeasurable).mp Integrable.of_finite

private theorem residues (L l b : ℕ) (hl : l ≤ L) (hb : b < 2^l) :
    (Finset.univ.filter (fun x : Fin (2^L) => x.val % (2^l) = b)).card = 2^(L-l) := by
  let k := 2^l
  have hk : 0 < k := by unfold k; positivity
  have he : 2^L = k * 2^(L-l) := by unfold k; rw [← pow_add, Nat.add_sub_of_le hl]
  symm
  rw [← Finset.card_range (2^(L-l))]
  let f := fun (j : ℕ) (hj : j ∈ Finset.range (2^(L-l))) => (⟨k*j + b, by
    have h₁ := Nat.mul_le_mul_left k (show j + 1 ≤ 2^(L-l) from Finset.mem_range.mp hj)
    rw [Nat.mul_add,mul_one] at h₁
    change b < k at hb
    omega⟩ : Fin (2^L))
  apply Finset.card_bij f
  · intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change (k*j + b) % k = b
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  · intro i hi j hj hij
    have := congrArg Fin.val hij
    change k*i+b = k*j+b at this
    exact Nat.eq_of_mul_eq_mul_left hk (Nat.add_right_cancel this)
  · intro x hx
    have hmod : x.val % k = b := (Finset.mem_filter.mp hx).2
    have hdiv : x.val / k < 2^(L-l) := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [mul_comm,←he]; exact x.isLt)
    refine ⟨x.val/k, Finset.mem_range.mpr hdiv, Fin.ext ?_⟩
    change k*(x.val/k) + b = x.val
    rw [← hmod, Nat.div_add_mod]

private theorem prob_coords {r L l b : ℕ} (hl : l ≤ L) (hb : b < 2^l) (S : Finset (Fin r)) :
    avg (fun f : Fin r → Fin (2^L) => if ∀ j ∈ S, (f j).val % (2^l) = b then (1 : ℝ) else 0) =
      ((2:ℝ)^l)⁻¹ ^ S.card := by
  let g := fun (j : Fin r) (x : Fin (2^L)) => if j ∈ S → x.val % (2^l) = b then (1 : ℝ) else 0
  have hg : ∀ f : Fin r → Fin (2^L), (if ∀ j ∈ S, (f j).val % (2^l) = b then (1 : ℝ) else 0) =
      ∏ j, g j (f j) := by
    intro f
    split
    · next h => symm; apply Finset.prod_eq_one; intro j _; exact if_pos (h j)
    · next h =>
        push Not at h
        obtain ⟨j,hj,hn⟩ := h
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        exact if_neg (fun h' => hn (h' hj))
  have hsum : ∀ j, ∑ x, g j x = (2:ℝ)^L * (if j ∈ S then ((2:ℝ)^l)⁻¹ else 1) := by
    intro j
    by_cases hj : j ∈ S
    · simp only [g, hj, true_implies, if_true,Finset.sum_boole,residues L l b hl hb,Nat.cast_pow,Nat.cast_ofNat]
      rw [← div_eq_mul_inv,eq_div_iff (by positivity),← pow_add, Nat.sub_add_cancel hl]
    · simp [g,hj]
  unfold avg
  simp only [hg, ← Fintype.prod_sum g, hsum, Finset.prod_mul_distrib, ← Finset.prod_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Nat.cast_pow, Nat.cast_ofNat]
  rw [inv_mul_cancel_left₀ (by positivity)]

private theorem prob_both {n m : ℕ} (l : Level m) {b : ℕ} (hb : b < 2^l.val)
    (S : Finset (Fin m)) (T : Finset (Fin n)) :
    avg (fun D : Assign n m => if S ⊆ itemBlock (seed l D) b ∧ (∀ i ∈ T, bidderBlock (seed l D) i = b)
      then (1:ℝ) else 0) = ((2:ℝ)^l.val)⁻¹ ^ (S.card + T.card) := by
  let f := fun x : Fin m → Fin (2 ^ blockLevel m) => if ∀ j ∈ S, (x j).val % (2^l.val) = b then (1:ℝ) else 0
  let g := fun x : Fin n → Fin (2 ^ blockLevel m) => if ∀ j ∈ T, (x j).val % (2^l.val) = b then (1:ℝ) else 0
  have hh : avg (fun D : Assign n m => if S ⊆ itemBlock (seed l D) b ∧ (∀ i ∈ T, bidderBlock (seed l D) i = b)
      then (1:ℝ) else 0) = avg (fun D : Assign n m => f D.1 * g D.2) := by
    congr 1; funext D
    have he : S ⊆ itemBlock (seed l D) b ↔ ∀ j ∈ S, (D.1 j).val % (2^l.val) = b := by
      exact ⟨fun h j hj => (Finset.mem_filter.mp (h hj)).2,
        fun h j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h j hj⟩⟩
    rw [if_congr (and_congr he Iff.rfl) rfl rfl]
    have hand (P Q : Prop) [Decidable P] [Decidable Q] :
        (if P ∧ Q then (1:ℝ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
      by_cases h : P <;> simp [h]
    exact hand _ _
  rw [hh,pow_add,← prob_coords (L := blockLevel m) (Nat.le_of_lt_succ l.isLt) hb S,
    ← prob_coords (L := blockLevel m) (Nat.le_of_lt_succ l.isLt) hb T]
  change avg (fun D : Assign n m => f D.1 * g D.2) = avg f * avg g
  unfold avg Assign
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_inv]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  ring

private theorem hit_prob {A I : Type} [Fintype A] [Nonempty A] (H : Finset I) (E : I → A → ℝ)
    (w : I → ℝ) (Y : A → ℝ) (hy : ∀ a, Y a = 0 ∨ Y a = 1)
    (he : ∀ i ∈ H, ∀ a, E i a = 0 ∨ (E i a = 1 ∧ Y a = 1))
    (hw : ∀ i ∈ H, avg (E i) = w i) (hp : ∀ i ∈ H, ∀ j ∈ H, i ≠ j →
      avg (fun a => E i a * E j a) = w i * w j) (hs : 1 ≤ ∑ i ∈ H, w i) : 1/2 ≤ avg Y := by
  classical
  let X := fun a => ∑ i ∈ H, E i a
  let s := ∑ i ∈ H, w i
  have hx : avg X = s := (avg_sum H E).trans (Finset.sum_congr rfl hw)
  have hw0 : ∀ i ∈ H, 0 ≤ w i := by
    intro i hi
    rw [←hw i hi, ← avg_const (A := A) 0]
    apply avg_mono; intro a
    rcases he i hi a with h|⟨h,_⟩ <;> rw [h] <;> norm_num
  have h2 : avg (fun a => X a * X a) ≤ s*s+s := by
    have hex : (fun a => X a * X a) = fun a => ∑ i ∈ H, ∑ j ∈ H, E i a * E j a := by
      funext a; unfold X; rw [Finset.sum_mul]; simp only [Finset.mul_sum]
    rw [hex,avg_sum H (fun i a => ∑ j ∈ H, E i a * E j a)]
    unfold s
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro i hi
    rw [avg_sum H (fun j a => E i a * E j a), Finset.mul_sum]
    have hd : ∑ j ∈ H, (if i = j then w i else (0:ℝ)) = w i := by simp [hi]
    apply le_trans _ (le_of_eq (congrArg (fun t => (∑ j ∈ H, w i * w j)+t) hd))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro j hj
    by_cases hij : i = j
    · subst j
      have heq : (fun a => E i a * E i a) = E i := by
        funext a; rcases he i hi a with h|⟨h,_⟩ <;> simp [h]
      rw [heq,hw _ hi,if_pos rfl]
      nlinarith
    · rw [hp _ hi _ hj hij,if_neg hij,add_zero]
  have hpt : avg (fun a => (2*(s+1))*X a) ≤ avg (fun a => X a * X a + (s+1)^2 * Y a) := by
    apply avg_mono; intro a
    rcases hy a with hy'|hy'
    · have hz : X a = 0 := by
        apply Finset.sum_eq_zero
        intro i hi; exact (he i hi a).resolve_right fun h => zero_ne_one (hy'.symm.trans h.2)
      simp [hz,hy']
    · rw [hy']; nlinarith [sq_nonneg (X a - (s+1))]
  rw [avg_mul, hx, avg_add (fun a => X a * X a) (fun a => (s+1)^2 * Y a), avg_mul] at hpt
  change 1 ≤ s at hs
  apply le_of_mul_le_mul_left _ (show 0 < (s+1)^2 by positivity)
  nlinarith [sq_nonneg (s-1)]

private theorem covering_log {m h : ℕ} (hh : 1 ≤ h) (hm : h ≤ m) {l : ℕ}
    (hl : (l:ℝ) < (h:ℝ) * Real.log ((m:ℝ)+1) / (2*m)) :
    ((m:ℝ) / h + 1) * Real.log ((2:ℝ)^l) ≤ Real.log h := by
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hm' : (h:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < h := by linarith
  have hmp : (0:ℝ) < m := by linarith
  by_cases hz : l=0
  · simp [hz,Real.log_nonneg hh']
  have hℓ : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  let r := (m:ℝ)/h
  let x := Real.log ((m:ℝ)+1)
  have hr : 1 ≤ r := (one_le_div hp).mpr hm'
  have hxr : 2*r*l < x := by
    unfold r x
    rw [lt_div_iff₀ (by positivity)] at hl
    field_simp
    linarith
  have hlog : x ≤ m := by
    unfold x
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (m:ℝ)+1)]
  have hh2 : (2:ℝ) ≤ h := by
    by_contra! hlt
    have hx : h < 2 := by exact_mod_cast hlt
    have h1 : h = 1 := by omega
    unfold r at hxr
    rw [h1,Nat.cast_one,div_one] at hxr
    nlinarith
  have hsub : x - Real.log h ≤ r-1/2 := by
    have hu := Real.log_le_sub_one_of_pos (show 0 < ((m:ℝ)+1)/h by positivity)
    rw [Real.log_div (by positivity) hp.ne',add_div] at hu
    have hdiv : 1/(h:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hh2
    unfold x r; linarith
  rw [Real.log_pow]
  have hmul : (r+1) * (l * Real.log 2) ≤ (r+1) * (l * (3/4:ℝ)) := by
    have h2 : Real.log 2 ≤ 3/4 := by linarith [Real.log_two_lt_d9]
    gcongr
  change (r+1) * (l * Real.log 2) ≤ _
  apply hmul.trans
  nlinarith [mul_nonneg (show 0 ≤ 5*r-3 by linarith) (sub_nonneg.mpr hℓ)]

private theorem sum_hit {n m : ℕ} (H : Finset (Fin n)) (hH : H.Nonempty) (S : Alloc n m)
    (hm : ∑ i ∈ H, (S.1 i).card ≤ m) (l : ℕ)
    (hc : ((m:ℝ) / H.card + 1) * Real.log ((2:ℝ)^l) ≤ Real.log H.card) :
    1 ≤ ∑ i ∈ H, (((2:ℝ)^l)⁻¹)^((S.1 i).card+1) := by
  have hp : 0 < (H.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hH
  let r := (m:ℝ) / H.card
  let x := Real.log ((2:ℝ)^l)
  have hx : 0 ≤ x := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hpt : ∀ i ∈ H, 1 + (r - (S.1 i).card) * x ≤
      (H.card:ℝ) * (((2:ℝ)^l)⁻¹)^((S.1 i).card+1) := by
    intro i _
    let c := (S.1 i).card
    have ha : (r - c) * x ≤ Real.log H.card + (c+1 : ℝ) * (-x) := by
      change (r + 1) * x ≤ _ at hc
      linarith
    have he := (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr ha)
    rw [Real.exp_add,Real.exp_log hp,← Nat.cast_one (R := ℝ),← Nat.cast_add,Real.exp_nat_mul,
      Real.exp_neg,Real.exp_log (by positivity : 0 < (2:ℝ)^l)] at he
    rw [add_comm]
    rw [Nat.cast_one] at he
    exact he
  have hs := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.sum_mul,
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Nat.cast_sum,← Finset.mul_sum] at hs
  have he : (H.card:ℝ)*r = m := by unfold r; field_simp
  rw [he] at hs
  apply le_of_mul_le_mul_left _ hp
  have hh : ((∑ i ∈ H, (S.1 i).card : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
  linarith [mul_nonneg (sub_nonneg.mpr hh) hx]

private noncomputable def atLeast {n m : ℕ} (v : Profile n m) (l : Level m) (b : ℕ) (t : ℝ)
    (D : Assign n m) := if t ≤ blockValue v (seed l D) b then (1 : ℝ) else 0

private theorem single_block {n m : ℕ} (v : Profile n m) (hv : IsProfile v) (t : ℝ) (ht : 0 < t)
    (S : Alloc n m) (H : Finset (Fin n)) (hH : ∀ i ∈ H, t ≤ v i (S.1 i)) (l : Level m)
    {b : ℕ} (hb : b < 2^l.val) (hs : 1 ≤ ∑ i ∈ H, (((2:ℝ)^l.val)⁻¹)^((S.1 i).card+1)) :
    1/2 ≤ avg (atLeast v l b t) := by
  let E := fun (i : Fin n) (D : Assign n m) => if S.1 i ⊆ itemBlock (seed l D) b ∧
    bidderBlock (seed l D) i = b then (1:ℝ) else 0
  let w := fun i => (((2:ℝ)^l.val)⁻¹)^((S.1 i).card+1)
  apply hit_prob H E w _ _ _ _ _ hs
  · intro D; unfold atLeast; split <;> simp
  · intro i hi D
    unfold E
    split
    · next h =>
        right
        refine ⟨rfl,if_pos ?_⟩
        let ω := seed l D
        have hn : (S.1 i).Nonempty := by
          by_contra! hz
          have hu := hH i hi
          rw [hz,(hv i).1] at hu
          linarith
        have hmem : i ∈ Finset.univ.filter (fun j => bidderBlock ω j = b) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2⟩
        rw [blockValue,dif_pos (show (itemBlock ω b).Nonempty ∧
            (Finset.univ.filter fun j => bidderBlock ω j = b).Nonempty from ⟨hn.mono h.1,i,hmem⟩)]
        exact ((hH i hi).trans ((hv i).2 _ _ h.1)).trans (Finset.le_sup' (fun j => v j (itemBlock ω b)) hmem)
    · exact Or.inl rfl
  · intro i _
    simpa [E,w] using prob_both (n := n) l hb (S.1 i) {i}
  · intro i _ j _ hij
    have he : (fun D => E i D * E j D) = (fun D : Assign n m => if S.1 i ∪ S.1 j ⊆ itemBlock (seed l D) b ∧
        (∀ a ∈ ({i,j} : Finset (Fin n)), bidderBlock (seed l D) a = b) then (1:ℝ) else 0) := by
      funext D
      have hcond : (S.1 i ∪ S.1 j ⊆ itemBlock (seed l D) b ∧
          ∀ a ∈ ({i,j} : Finset (Fin n)), bidderBlock (seed l D) a = b) ↔
          (S.1 i ⊆ itemBlock (seed l D) b ∧ bidderBlock (seed l D) i = b) ∧
          (S.1 j ⊆ itemBlock (seed l D) b ∧ bidderBlock (seed l D) j = b) := by
        simp [Finset.union_subset_iff,and_assoc,and_left_comm,and_comm]
      rw [if_congr hcond rfl rfl]
      unfold E
      split_ifs <;> simp_all only [zero_mul,one_mul,mul_one,mul_zero,if_false,if_true] <;> tauto
    rw [he,prob_both l hb,Finset.card_union_of_disjoint (S.2 i j hij),
        Finset.card_insert_of_notMem (by simp [hij] : i ∉ ({j} : Finset (Fin n))), Finset.card_singleton]
    unfold w
    rw [←pow_add]
    congr 1; omega

private theorem size_cap {n m : ℕ} (T : Alloc n m) : (∑ i, (T.1 i).card) ≤ m := by
  have h : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) T.1 := fun a _ b _ h => T.2 a b h
  rw [← Finset.card_biUnion h]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

private theorem level_hits {n m : ℕ} (v : Profile n m) (hv : IsProfile v) (S : Alloc n m)
    (t : ℝ) (ht : 0 < t) (H : Finset (Fin n)) (hH : H.Nonempty) (hh : ∀ i ∈ H, t ≤ v i (S.1 i))
    (hcard : H.card ≤ m) (l : Level m) (hl : (l.val:ℝ) < H.card * Real.log ((m:ℝ)+1) / (2*m)) :
    1/4 ≤ levelProb (blockLevel m) l.val * avg (fun D : Assign n m => (blockCountAbove v (seed l D) t : ℝ)) := by
  have hs : ∑ i ∈ H, (S.1 i).card ≤ m := (Finset.sum_le_sum_of_subset (Finset.subset_univ H)).trans (size_cap S)
  have hc := sum_hit H hH S hs l.val (covering_log (Finset.card_pos.mpr hH) hcard hl)
  have h₁ : (2:ℝ)^l.val * (1/2) ≤ avg (fun D : Assign n m => (blockCountAbove v (seed l D) t : ℝ)) := by
    have he : (fun D : Assign n m => (blockCountAbove v (seed l D) t : ℝ)) =
        (fun D => ∑ b ∈ Finset.range (2 ^ l.val), atLeast v l b t D) := by
      funext D
      exact Finset.natCast_card_filter (fun b => t ≤ blockValue v (seed l D) b) _
    rw [he,avg_sum _ (fun b D => atLeast v l b t D)]
    have hle := Finset.sum_le_sum (s := Finset.range (2 ^ l.val)) (fun b hb =>
      single_block v hv t ht S H hh l (Finset.mem_range.mp hb) hc)
    simpa using hle
  have h₂ : (1:ℝ)/2^(l.val+1) ≤ levelProb (blockLevel m) l.val := by
    rw [level_simple]; apply le_add_of_nonneg_left; split <;> positivity
  apply le_trans _ (mul_le_mul h₂ h₁ (by positivity) (level_nn _ _))
  rw [pow_succ]
  exact le_of_eq (by field_simp;ring)

private theorem claim_5_11 {n m : ℕ} (hm : 1 ≤ m) (v : Profile n m) (hv : IsProfile v) (Sstar : Alloc n m)
    (hS : welfare v Sstar.1 = opt v) (t : ℝ) (ht : 0 < t) :
    Integrable (fun ω => (blockCountAbove v ω t : ℝ)) (blockMeasure n m) ∧
      Real.log ((m : ℝ) + 1) / (8 * (m : ℝ)) *
          ((Finset.univ.filter fun i => t ≤ v i (Sstar.1 i)).card : ℝ) ≤
        ∫ ω, (blockCountAbove v ω t : ℝ) ∂(blockMeasure n m) := by
  let H := Finset.univ.filter fun i => t ≤ v i (Sstar.1 i)
  let x := (H.card:ℝ) * Real.log ((m:ℝ)+1) / (2*m)
  let f := fun l (D : Assign n m) => (blockCountAbove v (seed l D) t : ℝ)
  have h := block_discrete f
  refine ⟨h.1,?_⟩
  apply le_trans _ (le_of_eq h.2.symm)
  have hnn : ∀ l, 0 ≤ levelProb (blockLevel m) l.val * avg (f l) := by
    intro l
    apply mul_nonneg (level_nn _ _)
    unfold f avg
    positivity
  by_cases hH : H.Nonempty
  · have hh : ∀ i ∈ H, t ≤ v i (Sstar.1 i) := fun _ hi => (Finset.mem_filter.mp hi).2
    have hc : H.card ≤ m := by
      have hh' : ∑ _i ∈ H, (1 : ℕ) ≤ ∑ i ∈ H, (Sstar.1 i).card := by
        apply Finset.sum_le_sum; intro i hi
        have hu := hh i hi
        by_contra! hn
        have hz := Finset.card_eq_zero.mp (show (Sstar.1 i).card = 0 by omega)
        rw [hz,(hv i).1] at hu
        linarith
      simp at hh'
      exact hh'.trans ((Finset.sum_le_sum_of_subset (Finset.subset_univ H)).trans (size_cap Sstar))
    have hlog : Real.log ((m:ℝ)+1) ≤ (blockLevel m : ℝ)+1 := by
      have hp : m+1 ≤ 2^(blockLevel m+1) := Nat.lt_pow_succ_log_self (by decide) m
      have hu := Real.log_le_log (by positivity : 0 < (m:ℝ)+1)
        (show (m:ℝ)+1 ≤ (2:ℝ)^(blockLevel m+1) by exact_mod_cast hp)
      rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hu
      nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) (blockLevel m)]
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    have hx : ⌈x⌉₊ ≤ blockLevel m + 1 := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_add,Nat.cast_one]
      apply (div_le_iff₀ (by positivity : 0 < 2*(m:ℝ))).mpr
      have hc' : (H.card:ℝ) ≤ m := by exact_mod_cast hc
      nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) H.card),
        mul_le_mul_of_nonneg_right hc' (show 0 ≤ (blockLevel m:ℝ)+1 by positivity)]
    let g := fun (l : ℕ) => if h : l < blockLevel m+1 then
      levelProb (blockLevel m) l * avg (f ⟨l,h⟩) else 0
    have he : (∑ l : Level m, levelProb (blockLevel m) l.val * avg (f l)) =
        ∑ l ∈ Finset.range (blockLevel m+1), g l := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro l _
      simp only [g,dif_pos l.isLt]
    rw [he]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f := g) (Finset.range_mono hx)
      (by intro l hl _; unfold g; rw [dif_pos (Finset.mem_range.mp hl)]; exact hnn ⟨l,Finset.mem_range.mp hl⟩))
    have hh' : ∑ _l ∈ Finset.range ⌈x⌉₊, (1:ℝ)/4 ≤ ∑ l ∈ Finset.range ⌈x⌉₊, g l := by
      apply Finset.sum_le_sum
      intro l hl
      have hl' := Finset.mem_range.mp hl
      have hlt := lt_of_lt_of_le hl' hx
      rw [show g l = _ from dif_pos hlt]
      exact level_hits v hv Sstar t ht H hH hh hc ⟨l,hlt⟩ (Nat.lt_ceil.mp hl')
    rw [Finset.sum_const, Finset.card_range,nsmul_eq_mul] at hh'
    apply le_trans _ hh'
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil x) (by norm_num : 0 ≤ (1:ℝ)/4))
    unfold x H
    exact le_of_eq (by ring)
  · have hz : H.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hH)
    change _ * (H.card:ℝ) ≤ _
    rw [hz,Nat.cast_zero,mul_zero]
    exact Finset.sum_nonneg fun l _ => hnn l
open LipStableCA

open ComplementFreeCA.CFRounding

private theorem first_spec {α : Type*} (ord : LinearOrder α) (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) : firstMaximizerOn ord s hs f ∈ s ∧
    (∀ b ∈ s, f b ≤ f (firstMaximizerOn ord s hs f)) ∧
    (∀ b ∈ s, (∀ c ∈ s, f c ≤ f b) → ord.le (firstMaximizerOn ord s hs f) b) := by
  classical
  letI := ord
  let D := s.filter fun a => ∀ b ∈ s, f b ≤ f a
  have hd : D.Nonempty := by
    obtain ⟨a,ha,hh⟩ := Finset.exists_max_image s f hs
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,hh⟩⟩
  have hx := Finset.mem_filter.mp (D.min'_mem hd)
  refine ⟨hx.1,hx.2,?_⟩
  intro b hb hh
  exact D.min'_le b (Finset.mem_filter.mpr ⟨hb,hh⟩)

private theorem winner_spec {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) (τ : ℝ) (z v : Fin n → ℝ) :
    winnerSet ord Q J τ z v ∈ feasibleFamily Q J ∧
    ∀ I ∈ feasibleFamily Q J, weightedValue τ z v I ≤ weightedValue τ z v (winnerSet ord Q J τ z v) := by
  have h := first_spec ord (feasibleFamily Q J) ⟨∅,empty_mem_feasibleFamily Q J⟩ (weightedValue τ z v)
  exact ⟨h.1,h.2.1⟩

private theorem feasible_erase {n m : ℕ} {Q : Fin n → Finset (Fin m)} {J I : Finset (Fin n)}
    (hI : I ∈ feasibleFamily Q J) (i : Fin n) : I.erase i ∈ feasibleFamily Q J := by
  classical
  obtain ⟨hsub,hd⟩ := Finset.mem_filter.mp hI
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans
    (Finset.mem_powerset.mp hsub)), fun a ha b hb => hd a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)⟩

private noncomputable def noBid {n m : ℕ} (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n))
    (τ : ℝ) (z v : Fin n → ℝ) (i : Fin n) :=
  ((feasibleFamily Q J).filter fun I => i ∉ I).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨empty_mem_feasibleFamily Q J, by simp⟩⟩ (weightedValue τ z v)

private theorem scal_identity {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) (τ : ℝ) (z v w : Fin n → ℝ) (i : Fin n)
    (he : ∀ j, j ≠ i → w j = v j) :
    Real.exp (τ*z i) * ((if i ∈ winnerSet ord Q J τ z w then v i else 0) - scalarPay ord Q J τ z w i) =
      weightedValue τ z v (winnerSet ord Q J τ z w) - noBid Q J τ z v i := by
  have hx : ∀ I : Finset (Fin n), i ∉ I → weightedValue τ z w I = weightedValue τ z v I := by
    intro I hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [he j (by rintro rfl; contradiction)]
  have hnb : noBid Q J τ z w i = noBid Q J τ z v i := by
    unfold noBid
    apply Finset.sup'_congr _ rfl
    exact fun I hI => hx _ (Finset.mem_filter.mp hI).2
  let I := winnerSet ord Q J τ z w
  have hw := winner_spec ord Q J τ z w
  by_cases hi : i ∈ I
  · have hu : weightedValue τ z v I = Real.exp (τ*z i)*v i + weightedValue τ z v (I.erase i) :=
      (Finset.add_sum_erase I (fun j => Real.exp (τ*z j) * v j) hi).symm
    change Real.exp (τ*z i) * ((if i ∈ I then v i else 0) - _) = weightedValue τ z v I - _
    rw [if_pos hi, scalarPay, if_pos hi]
    change _ * (v i - _ * (noBid Q J τ z w i - weightedValue τ z w (I.erase i))) = _
    rw [hnb,hx _ (Finset.notMem_erase _ _),hu,mul_sub,← mul_assoc,mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
    ring
  · have ho : noBid Q J τ z w i = weightedValue τ z w I := by
      apply le_antisymm
      · apply Finset.sup'_le
        exact fun J hJ => hw.2 J (Finset.mem_filter.mp hJ).1
      · exact Finset.le_sup' (f := weightedValue τ z w) (Finset.mem_filter.mpr ⟨hw.1,hi⟩)
    rw [scalarPay,if_neg hi,if_neg hi,← hnb,ho,hx I hi]
    simp [I]

private theorem lemma_3_2 {n m : ℕ} (ord : LinearOrder (Finset (Fin n))) (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n))
    {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1) (z : Fin n → ℝ) :
    ScalarTruthful (fun v => winnerSet ord Q J (tauOf ϵ) z v) (fun v => scalarPay ord Q J (tauOf ϵ) z v) ∧
    ∀ v : Fin n → ℝ, (∀ h, 0 ≤ v h) → ∀ i,
      0 ≤ (if i ∈ winnerSet ord Q J (tauOf ϵ) z v then v i else 0) - scalarPay ord Q J (tauOf ϵ) z v i ∧
        0 ≤ scalarPay ord Q J (tauOf ϵ) z v i := by
  let τ := tauOf ϵ
  constructor
  · intro i v x _ _
    apply le_of_mul_le_mul_left _ (Real.exp_pos (τ*z i))
    rw [scal_identity ord Q J τ z v (Function.update v i x) i (by intro j hj; simp [hj]),
      scal_identity ord Q J τ z v v i (fun _ _ => rfl)]
    apply sub_le_sub
    · exact (winner_spec ord Q J τ z v).2 _ (winner_spec ord Q J τ z (Function.update v i x)).1
    · exact le_rfl
  · intro v _ i
    have hw := winner_spec ord Q J τ z v
    constructor
    · apply nonneg_of_mul_nonneg_right _ (Real.exp_pos (τ*z i))
      rw [scal_identity ord Q J τ z v v i (fun _ _ => rfl)]
      apply sub_nonneg.mpr
      apply Finset.sup'_le
      exact fun I hI => hw.2 _ (Finset.mem_filter.mp hI).1
    · unfold scalarPay
      split
      · apply mul_nonneg (by positivity)
        apply sub_nonneg.mpr
        exact Finset.le_sup' (f := weightedValue τ z v) (Finset.mem_filter.mpr
          ⟨feasible_erase hw.1 i, Finset.notMem_erase _ _⟩)
      · exact le_rfl

open MeasureTheory

private theorem measurable_cases {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [Finite A] [MeasurableSingletonClass A] {S : Ω → A} (hs : Measurable S) (f : Ω → A → B)
    (hf : ∀ a, Measurable (fun ω => f ω a)) : Measurable (fun ω => f ω (S ω)) := by
  intro U hU
  have he : (fun ω => f ω (S ω)) ⁻¹' U = ⋃ a, S ⁻¹' {a} ∩ (fun ω => f ω a) ⁻¹' U := by
    ext ω
    simp
  rw [he]
  exact MeasurableSet.iUnion fun a => (hs (measurableSet_singleton a)).inter (hf a hU)

private theorem meas_first {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [Finite A]
    (ord : LinearOrder A) (s : Finset A) (hs : s.Nonempty) (f : Ω → A → ℝ)
    (hf : ∀ a, Measurable fun ω => f ω a) : Measurable fun ω => firstMaximizerOn ord s hs (f ω) := by
  classical
  letI := ord
  let w := fun ω => firstMaximizerOn ord s hs (f ω)
  have hw := fun ω => first_spec ord s hs (f ω)
  apply measurable_to_countable
  intro y
  have he : w ⁻¹' {w y} = ⋂ b : ↥s, {ω | f ω b ≤ f ω (w y)} ∩
      {ω | b.val < w y → f ω b < f ω (w y)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro h b
      rw [← h]
      refine ⟨(hw ω).2.1 _ b.property,?_⟩
      intro hb
      by_contra! hge
      exact (not_le.mpr hb) ((hw ω).2.2 _ b.property (fun c hc => ((hw ω).2.1 c hc).trans hge))
    · intro h
      have hle : w ω ≤ w y := (hw ω).2.2 _ (hw y).1 (fun c hc => (h ⟨c,hc⟩).1)
      apply le_antisymm hle
      by_contra! hlt
      exact not_lt_of_ge ((hw ω).2.1 _ (hw y).1) ((h ⟨w ω,(hw ω).1⟩).2 hlt)
  change MeasurableSet (w ⁻¹' {w y})
  rw [he]
  apply MeasurableSet.iInter; intro b
  apply (measurableSet_le (hf b.val) (hf (w y))).inter
  by_cases h : b.val < w y
  · simp only [h,true_implies]
    exact measurableSet_lt (hf b.val) (hf (w y))
  · simp [h]

private theorem measurable_weighted {n : ℕ} (τ : ℝ) (v : Fin n → ℝ) (I : Finset (Fin n)) :
    Measurable (fun z => weightedValue τ z v I) := by
  unfold weightedValue
  fun_prop

private theorem measurable_winner {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) (τ : ℝ) (v : Fin n → ℝ) :
    Measurable (fun z => winnerSet ord Q J τ z v) :=
  meas_first ord _ _ (fun z => weightedValue τ z v) (measurable_weighted τ v)

private theorem measurable_scalarpay {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) (τ : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    Measurable (fun z => scalarPay ord Q J τ z v i) := by
  let F := (feasibleFamily Q J).filter fun I => i ∉ I
  have hF : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨empty_mem_feasibleFamily Q J,by simp⟩⟩
  have hsup : Measurable (fun z => F.sup' hF (weightedValue τ z v)) := by
    have h := F.measurable_sup' hF (f := fun I z => weightedValue τ z v I)
      (fun I _ => measurable_weighted τ v I)
    convert h using 1
    funext z
    simp only [Finset.sup'_apply]
  unfold scalarPay
  let f := fun (z : Fin n → ℝ) (I : Finset (Fin n)) => if i ∈ I then
    (Real.exp (τ * z i))⁻¹ * (F.sup' hF (weightedValue τ z v) - weightedValue τ z v (I.erase i)) else 0
  apply measurable_cases (measurable_winner ord Q J τ v) f
  intro I
  by_cases h : i ∈ I
  · simp only [f, if_pos h]
    exact Measurable.mul (by fun_prop) (hsup.sub (measurable_weighted τ v _))
  · simp only [f, if_neg h]; exact measurable_const

private theorem rb_rule {n m : ℕ} (ord : LinearOrder (Finset (Fin n))) (v : Profile n m)
    (ω : BlockSeed n m) (i : Fin n) :
    ((randomBlock ord).alloc v ω).1 i =
      if (blockOffer ω i).Nonempty ∧ i ∈ blockWinners ord v ω i then blockOffer ω i else ∅ := by
  classical
  let A := fun h => if (blockOffer ω h).Nonempty ∧ h ∈ blockWinners ord v ω h then blockOffer ω h else ∅
  have ha : IsAllocation A := by
    intro a b hab
    unfold A
    split_ifs
    · next hx hy =>
        by_cases he : bidderBlock ω a = bidderBlock ω b
        · have hwin : blockWinners ord v ω a = blockWinners ord v ω b := by
            simp only [blockWinners, blockParticipants, blockOffer, he]
          have h := (winner_spec ord (fun _ => blockOffer ω a) (blockParticipants ω a)
            (tauOf (1/2)) ω.2.2 (fun j => v j (blockOffer ω a))).1
          have hdis := (Finset.mem_filter.mp h).2 a hx.2 b (by change b ∈ blockWinners ord v ω a; rw [hwin]; exact hy.2) hab
          have hq : blockOffer ω b = blockOffer ω a := by simp only [blockOffer,he]
          rw [hq]
          exact hdis
        · apply Finset.disjoint_left.mpr
          intro j hj hj'
          exact he ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hj').2)
    all_goals simp
  change (toAlloc A).1 i = A i
  have he : toAlloc A = ⟨A,ha⟩ := by
    change (if h : IsAllocation A then (⟨A,h⟩ : Alloc n m) else Alloc.empty n m) = _
    exact dif_pos ha
  rw [he]

private theorem lemma_5_7 {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Finset (Fin n))) :
    (randomBlock ord : Mechanism n m (BlockSeed n m)).Measurable ∧
    (randomBlock ord : Mechanism n m (BlockSeed n m)).PayMeasurable ∧
    (randomBlock ord : Mechanism n m (BlockSeed n m)).IsUT (blockMeasure n m) ∧
    (randomBlock ord : Mechanism n m (BlockSeed n m)).IsExPostIR (blockMeasure n m) := by
  let D := Fin (blockLevel m+1) × ((Fin m → Fin (2^blockLevel m)) × (Fin n → Fin (2^blockLevel m)))
  let d := fun ω : BlockSeed n m => (ω.1,ω.2.1)
  have hd : Measurable d := by unfold d; fun_prop
  let repl := fun (ω : BlockSeed n m) (a : D) => ((a.1,a.2,ω.2.2) : BlockSeed n m)
  have hv0 : ∀ (v : Profile n m), IsProfile v → ∀ j B, 0 ≤ v j B := by
    intro v hv j B
    have h := (hv j).2 ∅ B (Finset.empty_subset _)
    rwa [(hv j).1] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v _
    apply measurable_cases hd (fun ω a => (randomBlock ord).alloc v (repl ω a))
    intro a
    apply (measurable_of_finite (toAlloc (n := n) (m := m))).comp
    apply measurable_pi_lambda; intro i
    let w : BlockSeed n m := (a.1,a.2,fun _ => 0)
    have hw := measurable_winner ord (fun _ => blockOffer w i) (blockParticipants w i)
        (tauOf (1/2)) (fun j => v j (blockOffer w i))
    let f := fun I : Finset (Fin n) => if (blockOffer w i).Nonempty ∧ i ∈ I then blockOffer w i else ∅
    have hz : Measurable (fun ω : BlockSeed n m => ω.2.2) := by fun_prop
    exact (measurable_of_finite f).comp (hw.comp hz)
  · intro v _ i
    apply measurable_cases hd (fun ω a => (randomBlock ord).pay v (repl ω a) i)
    intro a
    let w : BlockSeed n m := (a.1,a.2,fun _ => 0)
    change Measurable (fun ω : BlockSeed n m => if (blockOffer w i).Nonempty then
      scalarPay ord (fun _ => blockOffer w i) (blockParticipants w i) (tauOf (1/2)) ω.2.2
        (fun j => v j (blockOffer w i)) i else 0)
    by_cases h : (blockOffer w i).Nonempty
    · simp only [if_pos h]
      exact (measurable_scalarpay _ _ _ _ _ _).comp (measurable_snd.comp measurable_snd)
    · simp [h]
  · apply Filter.Eventually.of_forall
    intro ω i v u hv hu
    rw [rb_rule,rb_rule]
    by_cases h : (blockOffer ω i).Nonempty
    · let V := fun j => v j (blockOffer ω i)
      have he : (fun j => Function.update v i u j (blockOffer ω i)) =
          Function.update V i (u (blockOffer ω i)) := by
        funext j; by_cases hj : j = i <;> simp [hj,V]
      have hn := hu.2 ∅ (blockOffer ω i) (Finset.empty_subset _)
      rw [hu.1] at hn
      have ht := (lemma_3_2 ord (fun _ => blockOffer ω i) (blockParticipants ω i)
        (by norm_num : (0 : ℝ) < 1/2) (by norm_num) ω.2.2).1 i V _ (fun j => hv0 v hv j _) hn
      simp only [randomBlock,blockWinners,h, true_and, if_pos, he, apply_ite (v i), show v i ∅ = 0 from (hv i).1]
      exact ht
    · simp [randomBlock,h]
  · intro v hv i
    apply Filter.Eventually.of_forall
    intro ω
    rw [rb_rule]
    by_cases h : (blockOffer ω i).Nonempty
    · have ht := (lemma_3_2 ord (fun _ => blockOffer ω i) (blockParticipants ω i)
        (by norm_num : (0 : ℝ) < 1/2) (by norm_num) ω.2.2).2
          (fun j => v j (blockOffer ω i)) (fun j => hv0 v hv j _) i
      simp only [randomBlock,blockWinners,h, true_and, if_pos, apply_ite (v i), show v i ∅ = 0 from (hv i).1]
      exact ht.1
    · simp [randomBlock,h,show v i ∅ = 0 from (hv i).1]
private theorem tau_pos {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1) : 0 < tauOf ϵ := by
  have h := Real.log_neg (by linarith : 0 < 1-ϵ) (by linarith)
  unfold tauOf
  linarith

private theorem weighted_guarantee {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1)
    (z : Fin n → ℝ) (hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i)
    (I : Finset (Fin n)) (hI : I ∈ feasibleFamily Q J) :
    (1-ϵ) * ∑ i ∈ I, v i ≤ ∑ i ∈ winnerSet ord Q J (tauOf ϵ) z v, v i := by
  let τ := tauOf ϵ
  have ht : 0 < τ := tau_pos h0 h1
  have he : Real.exp τ * (1-ϵ) = Real.exp (-τ) := by
    conv_lhs => rhs; rw [← Real.exp_log (by linarith : 0 < 1-ϵ)]
    rw [← Real.exp_add]
    congr 1
    unfold τ tauOf; ring
  apply le_of_mul_le_mul_left _ (Real.exp_pos τ)
  rw [← mul_assoc,he,Finset.mul_sum,Finset.mul_sum]
  have hw := (winner_spec ord Q J τ z v).2 I hI
  apply le_trans _ (le_trans hw _)
  · apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_right _ (hv i)
    exact Real.exp_le_exp.mpr (by nlinarith [(hz i).1])
  · apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_right _ (hv i)
    exact Real.exp_le_exp.mpr (by nlinarith [(hz i).2])

private theorem observation_5_10 {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Finset (Fin n))) (v : Profile n m)
    (hv : IsProfile v) (ω : BlockSeed n m) (hω : ∀ i, ω.2.2 i ∈ Set.Icc (-1 : ℝ) 1) :
    1 / 2 * ∑ b ∈ Finset.range (blockCount ω), blockValue v ω b ≤
      welfare v ((randomBlock ord : Mechanism n m (BlockSeed n m)).alloc v ω).1 := by
  let R := (randomBlock ord : Mechanism n m (BlockSeed n m)).alloc v ω
  let f := fun i => v i (R.1 i)
  have hnn : ∀ i B, 0 ≤ v i B := by
    intro i B
    have h := (hv i).2 ∅ B (Finset.empty_subset _)
    rwa [(hv i).1] at h
  have ht : ∀ b, 1/2 * blockValue v ω b ≤ ∑ i, if bidderBlock ω i = b then f i else 0 := by
    intro b
    unfold blockValue
    split
    · next h =>
        let J := Finset.univ.filter fun i => bidderBlock ω i = b
        let Q := fun _ : Fin n => itemBlock ω b
        let V := fun i => v i (itemBlock ω b)
        let W := winnerSet ord Q J (tauOf (1/2)) ω.2.2 V
        obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image J V h.2
        have he : J.sup' h.2 V = V a := le_antisymm (by apply Finset.sup'_le; exact hmax) (Finset.le_sup' V ha)
        have hfeas : {a} ∈ feasibleFamily Q J := by simp [feasibleFamily,ha]
        have hw : 1/2 * V a ≤ ∑ i ∈ W, V i := by
          simpa only [Finset.sum_singleton,show (1:ℝ)-1/2=1/2 by norm_num] using
            weighted_guarantee ord Q J (show (0 : ℝ)<1/2 by norm_num) (by norm_num) ω.2.2 hω V (fun i => hnn i _) _ hfeas
        change 1/2 * J.sup' h.2 V ≤ _
        rw [he,← Finset.sum_filter]
        apply hw.trans
        have hs : W ⊆ J := Finset.mem_powerset.mp (Finset.mem_filter.mp (winner_spec ord Q J (tauOf (1/2)) ω.2.2 V).1).1
        apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f := f) hs (fun i _ _ => hnn i _))
        apply Finset.sum_le_sum
        intro i hi
        have hb := (Finset.mem_filter.mp (hs hi)).2
        have ho : blockOffer ω i = itemBlock ω b := by rw [blockOffer,hb]
        have hj : blockParticipants ω i = J := by rw [blockParticipants,hb]
        have hwin : i ∈ blockWinners ord v ω i := by rw [blockWinners,ho,hj]; exact hi
        unfold f R
        rw [rb_rule,if_pos ⟨by rw [ho]; exact h.1,hwin⟩,ho]
    · rw [mul_zero]
      apply Finset.sum_nonneg; intro i _
      split; exact hnn _ _; exact le_rfl
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum (fun b _ => ht b))
  rw [Finset.sum_comm]
  have hi : ∀ i, bidderBlock ω i < blockCount ω := fun i => Nat.mod_lt _ (by unfold blockCount; positivity)
  simp only [Finset.sum_ite_eq,Finset.mem_range,hi,if_true]
  exact le_rfl

private def expectation (f : ℝ → ℝ) (x : ℝ) := Integrable f volume ∧ (∫ t, f t) = x

private theorem layer {x : ℝ} (hx : 0 ≤ x) : expectation (fun t => if 0 < t ∧ t ≤ x then 1 else 0) x := by
  have hi : Integrable ((Set.Ioc 0 x).indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp [Real.volume_Ioc]))
  have he : (fun t => if 0 < t ∧ t ≤ x then (1:ℝ) else 0) =
      (Set.Ioc 0 x).indicator (fun _ => (1:ℝ)) := by
    funext t; simp [Set.indicator,Set.mem_Ioc]
  rw [he]
  refine ⟨hi,?_⟩
  rw [integral_indicator_const _ measurableSet_Ioc,smul_eq_mul,mul_one,measureReal_def,
    Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hx]

private theorem layer_sum {A : Type} (s : Finset A) (f : A → ℝ → ℝ) (v : A → ℝ)
    (h : ∀ a ∈ s, expectation (f a) (v a)) :
    expectation (fun t => ∑ a ∈ s, f a t) (∑ a ∈ s, v a) := by
  have hi := fun a ha => (h a ha).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun a ha => (h a ha).2

private theorem layer_mul {f : ℝ → ℝ} {x : ℝ} (c : ℝ) (h : expectation f x) :
    expectation (fun t => c * f t) (c*x) := by
  exact ⟨h.1.const_mul _,by rw [integral_const_mul,h.2]⟩

private theorem layer_avg {A : Type} [Fintype A] (f : A → ℝ → ℝ) (v : A → ℝ)
    (h : ∀ a, expectation (f a) (v a)) :
    expectation (fun t => avg (fun a => f a t)) (avg v) :=
  layer_mul _ (layer_sum _ f v (fun a _ => h a))

private theorem block_nonneg {n m : ℕ} {v : Profile n m} (hv : IsProfile v) (ω : BlockSeed n m) (b : ℕ) :
    0 ≤ blockValue v ω b := by
  unfold blockValue
  split
  · next h =>
      obtain ⟨i,hi⟩ := h.2
      have hn := (hv i).2 ∅ (itemBlock ω b) (Finset.empty_subset _)
      rw [(hv i).1] at hn
      exact hn.trans (Finset.le_sup' (fun i => v i (itemBlock ω b)) hi)
  · exact le_rfl

private theorem level_total {n m : ℕ} (hm : 1 ≤ m) (v : Profile n m) (hv : IsProfile v) :
    Real.log ((m:ℝ)+1)/(8*m) * opt v ≤
      ∑ l : Level m, levelProb (blockLevel m) l.val * avg (fun D : Assign n m =>
      ∑ b ∈ Finset.range (blockCount (seed l D)), blockValue v (seed l D) b) := by
  obtain ⟨S,_,hs⟩ := Finset.exists_max_image Finset.univ (fun S : Alloc n m => welfare v S.1) Finset.univ_nonempty
  have ho : welfare v S.1 = opt v := le_antisymm (Finset.le_sup' (fun T : Alloc n m => welfare v T.1)
    (Finset.mem_univ S)) (by apply Finset.sup'_le; exact hs)
  let F := fun (i : Fin n) (t : ℝ) => if 0 < t ∧ t ≤ v i (S.1 i) then (1:ℝ) else 0
  let G := fun (l : Level m) (D : Assign n m) (t : ℝ) =>
    ∑ b ∈ Finset.range (blockCount (seed l D)), if 0 < t ∧ t ≤ blockValue v (seed l D) b then (1:ℝ) else 0
  let V := fun (l : Level m) (D : Assign n m) =>
    ∑ b ∈ Finset.range (blockCount (seed l D)), blockValue v (seed l D) b
  let c := Real.log ((m:ℝ)+1)/(8*m)
  have hl : expectation (fun t => c * ∑ i, F i t) (c * opt v) := by
    rw [←ho]
    apply layer_mul
    apply layer_sum Finset.univ F (fun i => v i (S.1 i))
    intro i _
    have hn := (hv i).2 ∅ (S.1 i) (Finset.empty_subset _)
    rw [(hv i).1] at hn
    exact layer hn
  have hr : expectation (fun t => ∑ l : Level m, levelProb (blockLevel m) l.val * avg (fun D => G l D t))
      (∑ l : Level m, levelProb (blockLevel m) l.val * avg (V l)) := by
    apply layer_sum _ (fun l t => levelProb (blockLevel m) l.val * avg (fun D => G l D t)) _
    intro l _
    apply layer_mul
    apply layer_avg (G l) (V l)
    intro D
    exact layer_sum _ (fun b t => if 0 < t ∧ t ≤ blockValue v (seed l D) b then (1:ℝ) else 0)
      (blockValue v (seed l D)) (fun b _ => layer (block_nonneg hv _ _))
  apply le_trans (le_of_eq hl.2.symm)
  apply le_trans _ (le_of_eq hr.2)
  apply integral_mono hl.1 hr.1
  intro t
  by_cases ht : 0 < t
  · have h := (claim_5_11 hm v hv S ho t ht).2
    have he := (block_discrete (n := n) (m := m) (fun l D => (blockCountAbove v (seed l D) t : ℝ))).2
    exact (by simpa [F,G,c,ht,blockCountAbove] using h.trans_eq he)
  · simp [F,G,ht,avg]

private theorem weight_ae : ∀ᵐ z ∂weightLaw, z ∈ Set.Icc (-1:ℝ) 1 := by
  rw [ae_iff]
  change weightLaw (Set.Icc (-1:ℝ) 1)ᶜ = 0
  rw [weightLaw,withDensity_apply _ measurableSet_Icc.compl]
  apply setLIntegral_eq_zero measurableSet_Icc.compl
  intro z hz
  simp [weightDensity,show z ∉ Set.Icc (-1:ℝ) 1 from hz]

private theorem block_support (n m : ℕ) : ∀ᵐ ω ∂blockMeasure n m, ∀ i, ω.2.2 i ∈ Set.Icc (-1:ℝ) 1 := by
  have h : ∀ᵐ z ∂weightMeasure n, ∀ i, z i ∈ Set.Icc (-1:ℝ) 1 := by
    apply ae_all_iff.mpr; intro i
    exact (measurePreserving_eval (fun _ => weightLaw) i).quasiMeasurePreserving.ae weight_ae
  unfold blockMeasure
  exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae h)

private theorem law_integral {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Mechanism n m Ω) {v : Profile n m} (hv : Measurable (M.alloc v))
    (f : Alloc n m → ℝ) : (∫ ω, f (M.alloc v ω) ∂μ) = ∑ T, M.law μ v T * f T := by
  rw [← integral_map hv.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro T _
  rw [smul_eq_mul, measureReal_def, Measure.map_apply hv (measurableSet_singleton _)]
  rfl

private theorem law_int {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → Alloc n m} (hA : Measurable A) (f : Alloc n m → ℝ) :
    Integrable (fun ω => f (A ω)) μ :=
  (integrable_map_measure (measurable_of_finite f).aestronglyMeasurable hA.aemeasurable).mp Integrable.of_finite

theorem solution {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Finset (Fin n))) (v : Profile n m)
    (hv : IsProfile v) :
    Real.log ((m : ℝ) + 1) / (16 * (m : ℝ)) * opt v ≤
      expectedWelfare v ((randomBlock ord : Mechanism n m (BlockSeed n m)).law (blockMeasure n m) v) := by
  let M := (randomBlock ord : Mechanism n m (BlockSeed n m))
  let μ := blockMeasure n m
  have hM := (lemma_5_7 hm ord).1 v hv
  have hf := law_int μ hM (fun S => welfare v S.1)
  let F := fun l (D : Assign n m) => ∑ b ∈ Finset.range (blockCount (seed l D)), blockValue v (seed l D) b
  obtain ⟨hi,ht⟩ := block_discrete F
  have hw : (∫ ω : BlockSeed n m, 1/2 * F ω.1 ω.2.1 ∂μ) ≤
      (∫ ω, welfare v (M.alloc v ω).1 ∂μ) := by
    apply integral_mono_ae (hi.const_mul _) hf
    filter_upwards [block_support n m] with ω hω
    exact observation_5_10 hm ord v hv ω hω
  rw [integral_const_mul,ht,law_integral μ M hM (fun S => welfare v S.1)] at hw
  apply le_trans _ hw
  apply le_trans _ (mul_le_mul_of_nonneg_left (level_total hm v hv) (by norm_num : (0:ℝ) ≤ 1/2))
  exact le_of_eq (by ring)
