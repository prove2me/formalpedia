-- Prove2me | solution 1 for LipStableCA.claim_5_11
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:33:05.316606+00:00
-- url     : https://prove2.me/submissions/3143b8fc-289c-48f9-ab07-4abc1e817161

import Definitions.hex_d2.hex_31.Def_LipStableCA_randomBlock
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

theorem solution {n m : ℕ} (hm : 1 ≤ m) (v : Profile n m) (hv : IsProfile v) (Sstar : Alloc n m)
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
