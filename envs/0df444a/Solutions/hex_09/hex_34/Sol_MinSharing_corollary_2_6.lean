-- Prove2me | solution 1 for MinSharing.corollary_2_6
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:19:22.063684+00:00
-- url     : https://prove2.me/submissions/92c435c3-30bf-4b0c-8857-7fb8290009ec

import Mathlib
import Theorems.hex_a0.hex_2c.Thm_MinSharing_lemma_2_3
import Definitions.hex_4e.hex_25.Def_MinSharing_Setting

open Finset Filter Topology MinSharing CompetitiveChores.RichFamily
set_option autoImplicit false
noncomputable section
namespace FairDivision

variable {n m : ℕ}
local notation "V" => Fin n → Fin m → ℝ

private def score (a x : Fin n → ℝ) := ∑ i, Real.exp (x i) * a i

private theorem minimizer {A : Type} [Fintype A] [Nonempty A] (a : A → Fin n → ℝ)
    (hn : 1 ≤ n) (ε B : ℝ) (hε : 0 < ε)
    (hl : ∀ x : Fin n → ℝ, ∑ i, x i = 0 → ∀ i, ∃ c, ε * Real.exp (x i) - B ≤ score (a c) x) :
    ∃ (x : Fin n → ℝ) (M : ℝ), (∑ i, x i = 0) ∧ (∀ c, score (a c) x ≤ M) ∧
      ∀ y : Fin n → ℝ, ∑ i, y i = 0 → ∃ c, M ≤ score (a c) y := by
  let f := fun x : Fin n → ℝ => univ.sup' univ_nonempty (fun c => score (a c) x)
  have cont : Continuous f := by
    refine Continuous.finset_sup'_apply (f := fun c => score (a c)) univ_nonempty ?_
    intro c _
    unfold score
    fun_prop
  let U := (f 0 + B) / ε
  let S : Set (Fin n → ℝ) := {x | ∑ i, x i = 0} ∩ {x | f x ≤ f 0}
  have sub : S ⊆ Set.Icc (fun _ => -(n : ℝ)*U) (fun _ => U) := by
    intro x hx
    have up (i : Fin n) : x i ≤ U := by
      obtain ⟨c, hc⟩ := hl x hx.1 i
      have he : score (a c) x ≤ f x := le_sup' (fun c => score (a c) x) (mem_univ c)
      have hf : f x ≤ f 0 := hx.2
      apply le_trans (b := Real.exp (x i)) (by linarith [Real.add_one_le_exp (x i)])
      exact (le_div_iff₀ hε).mpr (by linarith)
    refine ⟨fun i => ?_, up⟩
    have hall : ∑ j, x j = 0 := hx.1
    have hU : 0 ≤ U := by
      have h := sum_le_sum (s := univ) (fun j _ => up j)
      rw [hall, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      exact nonneg_of_mul_nonneg_right h (by exact_mod_cast hn : (0:ℝ) < n)
    have h := sum_le_sum (s := univ.erase i) (fun j _ => up j)
    rw [sum_erase_eq_sub (mem_univ i), hall, sum_const, nsmul_eq_mul] at h
    have he : ((univ.erase i).card : ℝ) ≤ n := by
      exact_mod_cast (by simpa using card_le_card (erase_subset i (univ : Finset (Fin n))) :
        (univ.erase i).card ≤ n)
    change -(n : ℝ)*U ≤ x i
    linarith [mul_le_mul_of_nonneg_right he hU]
  have compact : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_le cont continuous_const)) sub
  have zero : (0 : Fin n → ℝ) ∈ S := ⟨by simp, by simp⟩
  obtain ⟨x, hx, hmin⟩ := compact.exists_isMinOn ⟨0, zero⟩ cont.continuousOn
  refine ⟨x, f x, hx.1, fun c => le_sup' (fun c => score (a c) x) (mem_univ c), ?_⟩
  intro y hy
  obtain ⟨c, _, hc⟩ := exists_max_image univ (fun c => score (a c) y) univ_nonempty
  refine ⟨c, le_trans (b := f y) ?_ (sup'_le _ _ hc)⟩
  rcases le_total (f y) (f 0) with h|h
  · exact hmin (show y ∈ S from ⟨hy,h⟩)
  · exact le_trans (hmin zero) h

private theorem balance {A : Type} [Fintype A] (a : A → Fin n → ℝ)
    (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : ∑ i, x i = 0) (M : ℝ)
    (hu : ∀ c, score (a c) x ≤ M)
    (hl : ∀ y : Fin n → ℝ, ∑ i, y i = 0 → ∃ c, M ≤ score (a c) y) :
    (fun _ : Fin n => M / (n : ℝ)) ∈ convexHull ℝ
      ((fun c i => Real.exp (x i) * a c i) '' {c | score (a c) x = M}) := by
  classical
  by_contra h
  obtain ⟨L, r, hr, hr'⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) ((Set.toFinite _).image _ |>.isClosed_convexHull ℝ) h
  let b := fun i : Fin n => L (Pi.single i 1)
  have rep (z : Fin n → ℝ) : L z = ∑ i, z i * b i := by
    have e : z = ∑ i, z i • (Pi.single i 1 : Fin n → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
    conv => lhs; rw [e, map_sum]
    simp [map_smul, smul_eq_mul, b]
  rw [rep, ← mul_sum] at hr'
  let d := fun i => b i - (∑ j, b j) / (n : ℝ)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hd : ∑ i, d i = 0 := by
    simp [d, sum_sub_distrib, nsmul_eq_mul, mul_div_cancel₀ _ hn']
  let y := fun (t : ℝ) i => x i + t * d i
  have fall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ c, score (a c) (y t) < M := by
    rw [eventually_all]
    intro c
    let g := fun t => score (a c) (y t)
    have g0 : g 0 = score (a c) x := by simp [g,y]
    have deriv : HasDerivAt g (∑ i, Real.exp (x i) * a c i * d i) 0 := by
      unfold g score
      apply HasDerivAt.fun_sum
      intro i _
      have h1 := ((((hasDerivAt_id' (0:ℝ)).mul_const (d i)).const_add
        (x i)).exp).mul_const (a c i)
      simpa [y, mul_assoc, mul_comm, mul_left_comm] using h1
    rcases (hu c).eq_or_lt with he|he
    · have hL := hr _ (subset_convexHull ℝ _ (Set.mem_image_of_mem _ (show score (a c) x = M from he)))
      rw [rep] at hL
      have neg : (∑ i, Real.exp (x i) * a c i * d i) < 0 := by
        simp only [d, mul_sub, sum_sub_distrib, ← sum_mul]
        unfold score at he
        rw [he, ← mul_div_assoc, ← div_mul_eq_mul_div]
        linarith
      filter_upwards [deriv.tendsto_slope_zero_right.eventually (gt_mem_nhds neg),
        self_mem_nhdsWithin] with t ht ht'
      have hp : 0 < t := ht'
      change t⁻¹ * (g (0+t) - g 0) < 0 at ht
      rw [zero_add, g0, he] at ht
      exact lt_of_not_ge fun hh => (not_lt_of_ge (mul_nonneg (by positivity)
        (sub_nonneg.mpr hh))) ht
    · exact (deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (g0.trans_lt he))
  obtain ⟨t, ht⟩ := fall.exists
  obtain ⟨c,hc⟩ := hl (y t) (by simp [y, sum_add_distrib, ← mul_sum, hd, hx])
  exact (ht c).not_ge hc

private def pureU (v : V) (ε : ℝ) (c : Fin m → Fin n) (i : Fin n) :=
  (∑ o, if c o = i then v i o else 0) + ε

private theorem pureScore (v : V) (ε : ℝ) (c : Fin m → Fin n) (x : Fin n → ℝ) :
    score (pureU v ε c) x =
      (∑ o, Real.exp (x (c o)) * v (c o) o) + ∑ i, Real.exp (x i) * ε := by
  simp only [score,pureU,mul_add,sum_add_distrib,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp

private theorem adjusted (v : V) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ (w : Fin n → ℝ) (p : Fin m → ℝ) (M : ℝ) (z : V),
      (∀ i, 0 < w i) ∧ (∀ i o, w i * v i o ≤ p o) ∧ IsFeasible z ∧
      (∀ i o, 0 < z i o → w i * v i o = p o) ∧
      ∀ i, w i * (utilityProfile v z i + ε) = M := by
  classical
  let : NeZero n := ⟨by omega⟩
  let B := ∑ i, |∑ o, v i o|
  have low : ∀ x : Fin n → ℝ, ∑ i, x i = 0 → ∀ i, ∃ c,
      ε * Real.exp (x i) - B ≤ score (pureU v ε c) x := by
    intro x hx i
    obtain ⟨j, _, hj⟩ := exists_min_image univ x univ_nonempty
    have hj0 : x j ≤ 0 := by
      have he := sum_le_sum hj
      rw [hx, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at he
      exact nonpos_of_mul_nonpos_right he (by positivity : (0:ℝ) < n)
    have h1 : Real.exp (x j) ≤ 1 := Real.exp_le_one_iff.mpr hj0
    have h2 : |∑ o, v j o| ≤ B := single_le_sum
      (f := fun i => |∑ o, v i o|) (fun i _ => abs_nonneg _) (mem_univ j)
    have h3 : Real.exp (x i) * ε ≤ ∑ k, Real.exp (x k) * ε :=
      single_le_sum (f := fun k => Real.exp (x k) * ε) (fun k _ => by positivity) (mem_univ i)
    refine ⟨fun _ => j, ?_⟩
    rw [pureScore, ← mul_sum]
    linarith [abs_le.mp (show |Real.exp (x j) * ∑ o, v j o| ≤ B by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans h2) |>.1]
  obtain ⟨x,M,hx,hu,hl⟩ := minimizer (pureU v ε) hn ε B hε low
  let w := fun i => Real.exp (x i)
  choose g _ hg using fun o => exists_max_image univ (fun i => w i * v i o) univ_nonempty
  let p := fun o => w (g o) * v (g o) o
  have hp (i o) : w i * v i o ≤ p o := hg o i (mem_univ i)
  let S : Set (Fin n → ℝ) := {u | ∃ z : V, IsFeasible z ∧
    (∀ i o, 0 < z i o → w i * v i o = p o) ∧
    ∀ i, w i * (utilityProfile v z i + ε) = u i}
  have cv : Convex ℝ S := by
    rintro u ⟨z,hz,ez,uz⟩ u' ⟨y,hy,ey,uy⟩ a b ha hb hab
    refine ⟨fun i o => a * z i o + b * y i o, ⟨?_,?_⟩, ?_, ?_⟩
    · intro i o
      exact add_nonneg (mul_nonneg ha (hz.1 i o)) (mul_nonneg hb (hy.1 i o))
    · intro o
      simp only [sum_add_distrib, ← mul_sum, hz.2, hy.2, mul_one, hab]
    · intro i o h
      by_cases h1 : 0 < z i o
      · exact ez i o h1
      by_cases h2 : 0 < y i o
      · exact ey i o h2
      exact False.elim ((not_lt.mpr (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt h1))
        (mul_nonpos_of_nonneg_of_nonpos hb (le_of_not_gt h2)))) h)
    · intro i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul, ← uz, ← uy, utilityProfile,
        bundleUtility,mul_add, sum_add_distrib, mul_left_comm (v i _) a,
        mul_left_comm (v i _) b, ← mul_sum]
      linear_combination -w i * ε * hab
  have inc : ((fun c i => Real.exp (x i) * pureU v ε c i) ''
      {c | score (pureU v ε c) x = M}) ⊆ S := by
    rintro _ ⟨c,hc,rfl⟩
    change score (pureU v ε c) x = M at hc
    have le := (hu g).trans hc.ge
    rw [pureScore,pureScore,add_le_add_iff_right] at le
    have all : ∀ o, w (c o) * v (c o) o = p o := by
      intro o
      exact eq_of_le_of_not_lt (hp _ _) fun lt => le.not_gt (sum_lt_sum
        (fun j _ => hp (c j) j) ⟨o, mem_univ _, lt⟩)
    refine ⟨fun i o => if c o = i then 1 else 0, ⟨?_,?_⟩, ?_, ?_⟩
    · intro i o
      by_cases he : c o = i <;> simp [he]
    · intro o
      simp
    · intro i o h
      by_cases he : c o = i
      · subst i; exact all o
      · simp [he] at h
    · intro i
      simp [utilityProfile,bundleUtility,pureU,w]
  obtain ⟨z,hz,ez,uz⟩ := (convexHull_min inc cv) (balance (pureU v ε) hn x hx M hu hl)
  exact ⟨w,p,M / n,z,fun i => Real.exp_pos _,hp,hz,ez,uz⟩

private def mass (p : Fin m → ℝ) (z : V) (i : Fin n) := ∑ o, p o * z i o

private def extend (z : V) (x : ↥(consumptionGraph z) → ℝ) (i : Fin n) (o : Fin m) :=
  if h : (i,o) ∈ consumptionGraph z then x ⟨(i,o),h⟩ else 0

private theorem direction (z : V) (p : Fin m → ℝ) (hn : 1 ≤ n)
    (h : n + m ≤ (consumptionGraph z).card) :
    ∃ d : V, (∀ i o, ¬0 < z i o → d i o = 0) ∧ (∀ o, ∑ i, d i o = 0) ∧
      (∀ i, mass p d i = 0) ∧ ∃ i o, 0 < d i o := by
  classical
  let T : (↥(consumptionGraph z) → ℝ) →ₗ[ℝ] ((Fin n → ℝ) × (Fin m → ℝ)) :=
    { toFun := fun x => (mass p (extend z x), fun o => ∑ i, extend z x i o)
      map_add' := by
        intro x y
        have add (i o) : extend z (x+y) i o = extend z x i o + extend z y i o := by
          unfold extend
          split <;> simp
        ext <;> simp [mass, add, mul_add, sum_add_distrib]
      map_smul' := by
        intro c x
        have sm (i o) : extend z (c • x) i o = c * extend z x i o := by
          unfold extend
          split <;> simp
        ext <;> simp [mass, sm, mul_left_comm _ c, ← mul_sum] }
  have nk : LinearMap.ker T ≠ ⊥ := by
    rw [Ne,LinearMap.ker_eq_bot]
    intro inj
    have hd := T.finrank_le_finrank_of_injective inj
    have eq : Module.finrank ℝ (↥(consumptionGraph z) → ℝ) =
        Module.finrank ℝ ((Fin n → ℝ) × (Fin m → ℝ)) := by
      apply le_antisymm hd
      simpa [Module.finrank_prod, Module.finrank_pi] using h
    obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj
      (fun _ => 1, fun _ => 0)
    have left (i) : mass p (extend z x) i = 1 :=
      congrFun (congrArg Prod.fst hx) i
    have right (o) : ∑ i, extend z x i o = 0 := congrFun (congrArg Prod.snd hx) o
    have e : (∑ i, mass p (extend z x) i) = 0 := by
      unfold mass
      rw [sum_comm]
      simp [← mul_sum, right]
    simp [left] at e
    omega
  obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nk
  have pos : ∃ y, T y = 0 ∧ ∃ j, 0 < y j := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    change x j ≠ 0 at hj
    change T x = 0 at hx
    rcases hj.lt_or_gt with hneg|hpos
    · exact ⟨-x, by rw [map_neg,hx,neg_zero], j, neg_pos.mpr hneg⟩
    · exact ⟨x, hx, j, hpos⟩
  obtain ⟨y,hy,⟨⟨i,o⟩,hj⟩,hpos⟩ := pos
  refine ⟨extend z y, ?_, fun j => congrFun (congrArg Prod.snd hy) j,
    fun j => congrFun (congrArg Prod.fst hy) j, i, o, ?_⟩
  · intro j q hq
    simp [extend,consumptionGraph,hq]
  · simpa only [extend,dif_pos hj] using hpos

private theorem thin (z : V) (p : Fin m → ℝ) (hn : 1 ≤ n) (hz : IsFeasible z) :
    ∃ y : V, IsFeasible y ∧ mass p y = mass p z ∧
      consumptionGraph y ⊆ consumptionGraph z ∧ (consumptionGraph y).card < n+m := by
  classical
  let P (k : ℕ) := ∃ y : V, IsFeasible y ∧ mass p y = mass p z ∧
      consumptionGraph y ⊆ consumptionGraph z ∧ (consumptionGraph y).card = k
  have hp : ∃ k, P k := ⟨_,z,hz,rfl,Finset.Subset.refl _,rfl⟩
  obtain ⟨y,hy,hm,hs,hk⟩ := Nat.find_spec hp
  refine ⟨y,hy,hm,hs,?_⟩
  by_contra! h
  obtain ⟨d,supp,col,row,i,o,hio⟩ := direction y p hn h
  let I := univ.filter fun e : Fin n × Fin m => 0 < d e.1 e.2
  have hi : I.Nonempty := ⟨(i,o),mem_filter.mpr ⟨mem_univ _,hio⟩⟩
  obtain ⟨⟨j,q⟩,hj,hmin⟩ := exists_min_image I (fun e => y e.1 e.2 / d e.1 e.2) hi
  have hq : 0 < d j q := (mem_filter.mp hj).2
  let t := y j q / d j q
  have ht : 0 ≤ t := div_nonneg (hy.1 _ _) hq.le
  let u := fun l r => y l r - t * d l r
  have hu : IsFeasible u := by
    constructor
    · intro l r
      apply sub_nonneg.mpr
      rcases lt_or_ge 0 (d l r) with hpos|hneg
      · exact (le_div_iff₀ hpos).mp (hmin (l,r) (mem_filter.mpr ⟨mem_univ _,hpos⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos ht hneg).trans (hy.1 _ _)
    · intro r
      simp [u,sum_sub_distrib, ← mul_sum, col,hy.2]
  have mu : mass p u = mass p z := by
    rw [← hm]
    funext l
    have er := row l
    unfold mass at *
    simp only [u, mul_sub, mul_left_comm (p _) t, sum_sub_distrib, ← mul_sum, er,
      mul_zero,sub_zero]
  have sub : consumptionGraph u ⊆ consumptionGraph y := by
    rintro ⟨l,r⟩
    simp only [consumptionGraph, mem_filter, mem_univ,true_and]
    intro hpos
    by_contra neg
    simp [u,supp l r neg,neg] at hpos
  have lt : consumptionGraph u ⊂ consumptionGraph y := by
    refine ⟨sub,fun back => ?_⟩
    have yp : 0 < y j q := by
      by_contra hneg
      exact hq.ne' (supp j q hneg)
    have up : 0 < u j q := (mem_filter.mp (back (show (j,q) ∈ consumptionGraph y from
      mem_filter.mpr ⟨mem_univ _,yp⟩))).2
    simp [u,t,div_mul_cancel₀ _ hq.ne'] at up
  have hle := Nat.find_min' hp (show P (consumptionGraph u).card from
    ⟨u,hu,mu,sub.trans hs,rfl⟩)
  exact (card_lt_card lt).not_ge (hk.symm ▸ hle)

private theorem cheap (z : V) (hz : IsFeasible z)
    (hc : (consumptionGraph z).card < n + m) : numSharings z ≤ n-1 := by
  have he : numSharings z + m = (consumptionGraph z).card := by
    have eq : (consumptionGraph z).card =
        ∑ o, (univ.filter (fun i => 0 < z i o)).card := by
      unfold consumptionGraph
      have e := (sum_boole (R := ℕ) (fun p : Fin n × Fin m => 0 < z p.1 p.2) univ).symm
      rw [Nat.cast_id,Fintype.sum_prod_type,sum_comm] at e
      simpa using e
    rw [eq]
    unfold numSharings
    have hm : m = ∑ _ : Fin m, (1:ℕ) := by simp
    conv => lhs; rhs; rw [hm]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro o _
    apply Nat.sub_add_cancel
    apply card_pos.mpr
    by_contra h
    have he : ∀ i, z i o = 0 := by
      intro i
      exact le_antisymm (le_of_not_gt (fun hi => h ⟨i,mem_filter.mpr ⟨mem_univ _, hi⟩⟩))
        (hz.1 i o)
    simpa [he] using hz.2 o
  omega

private theorem approximate (v : V) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ z, IsParetoOptimal v z ∧ (consumptionGraph z).card < n+m ∧
      ∀ i j, bundleUtility v i (z j) - bundleUtility v i (z i) ≤ ε := by
  obtain ⟨w,p,M,z,hw,hp,hz,ez,uz⟩ := adjusted v hn ε hε
  obtain ⟨y,hy,hm,hs,hc⟩ := thin z p hn hz
  have ey (i o) (h : 0 < y i o) : w i * v i o = p o :=
    ez i o ((mem_filter.mp (hs (show (i,o) ∈ consumptionGraph y from
      mem_filter.mpr ⟨mem_univ _,h⟩))).2)
  have pay (u : V) (hu : IsFeasible u) (eu : ∀ i o, 0 < u i o → w i * v i o = p o)
      (i : Fin n) : w i * utilityProfile v u i = mass p u i := by
    unfold utilityProfile bundleUtility mass
    rw [mul_sum]
    refine sum_congr rfl fun o _ => ?_
    rcases (hu.1 i o).eq_or_lt with h|h
    · simp [← h]
    · rw [← mul_assoc, eu i o h]
  have eq (i : Fin n) : mass p y i + w i * ε = M := by
    rw [hm, ← pay z hz ez, ← mul_add, uz]
  refine ⟨y, (lemma_2_3 _ _ hy).mpr ⟨w,hw,fun i j o h => (hp j o).trans_eq (ey i o h).symm⟩,
    hc, ?_⟩
  intro i j
  have le : w i * bundleUtility v i (y j) ≤ mass p y j := by
    unfold bundleUtility mass
    rw [mul_sum]
    apply sum_le_sum
    intro o _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp _ _) (hy.1 j o)
  apply le_of_mul_le_mul_left _ (hw i)
  rw [mul_sub]
  have e : w i * bundleUtility v i (y i) = mass p y i := pay y hy ey i
  linarith [eq i, eq j, mul_pos (hw j) hε]

private theorem exactFair (v : V) (hn : 1 ≤ n) :
    ∃ z, IsParetoOptimal v z ∧ IsEF v z ∧ numSharings z ≤ n-1 := by
  classical
  let : NeZero n := ⟨by omega⟩
  let A := {G : Finset (Fin n × Fin m) // G ∈ fpoGraphs v ∧ G.card < n+m}
  let face := fun G : A => {z : V | ∀ i o, (i,o) ∉ G.val → z i o ≤ 0}
  let S := {z : V | IsFeasible z} ∩ ⋃ G : A, face G
  have closed : IsClosed S := by
    apply IsClosed.inter
    · unfold IsFeasible
      simp only [Set.ofPred_and, Set.ofPred_forall]
      exact IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun o =>
        isClosed_le continuous_const (by fun_prop))
        (isClosed_iInter fun o => isClosed_eq (by fun_prop) continuous_const)
    · apply isClosed_iUnion_of_finite
      intro G
      simp only [face,Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun o =>
        isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  have compact : IsCompact S := by
    apply (isCompact_Icc (a := (0 : V)) (b := (1 : V))).of_isClosed_subset closed
    intro z hz
    have h : IsFeasible z := hz.1
    exact ⟨h.1, fun i o => (single_le_sum (f := fun j => z j o)
      (fun j _ => h.1 j o) (mem_univ i)).trans_eq (h.2 o)⟩
  let env := fun z : V => univ.sup' univ_nonempty fun e : Fin n × Fin n =>
    bundleUtility v e.1 (z e.2) - bundleUtility v e.1 (z e.1)
  have cont : Continuous env := by
    refine Continuous.finset_sup'_apply (f := fun e : Fin n × Fin n => fun z : V =>
      bundleUtility v e.1 (z e.2) - bundleUtility v e.1 (z e.1)) univ_nonempty ?_
    intro e _
    unfold bundleUtility
    fun_prop
  have approx (ε : ℝ) (hε : 0 < ε) : ∃ z ∈ S, env z ≤ ε := by
    obtain ⟨z,hz,hc,he⟩ := approximate v hn ε hε
    let G : A := ⟨consumptionGraph z, ⟨z,hz,rfl⟩, hc⟩
    refine ⟨z, ⟨hz.1, Set.mem_iUnion.mpr ⟨G,?_⟩⟩, sup'_le _ _ (fun e _ => he e.1 e.2)⟩
    intro i o hi
    exact le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨z,hz,_⟩ := approx 1 one_pos
  obtain ⟨y,⟨hy,hface⟩,hmin⟩ := compact.exists_isMinOn ⟨z,hz⟩ cont.continuousOn
  change IsFeasible y at hy
  have he : env y ≤ 0 := by
    by_contra! h
    obtain ⟨u,hu,heu⟩ := approx (env y/2) (by positivity)
    have hle : env y ≤ env u := hmin hu
    linarith
  obtain ⟨G,hG⟩ := Set.mem_iUnion.mp hface
  have sub : consumptionGraph y ⊆ G.val := by
    rintro ⟨i,o⟩ hi
    exact of_not_not fun h => (not_lt_of_ge (hG i o h)) (mem_filter.mp hi).2
  obtain ⟨u,hu,eu⟩ := G.property.1
  obtain ⟨w,hw,hmax⟩ := (lemma_2_3 v u hu.1).mp hu
  refine ⟨(y), (lemma_2_3 _ _ hy).mpr ⟨w,hw,?_⟩, ?_, cheap y hy
    ((card_le_card sub).trans_lt G.property.2)⟩
  · intro i j o ho
    have hmem : (i,o) ∈ consumptionGraph u := eu.symm ▸
      (sub (show (i,o) ∈ consumptionGraph y from mem_filter.mpr ⟨mem_univ _,ho⟩))
    exact hmax i j o (mem_filter.mp hmem).2
  · intro i j
    apply sub_nonpos.mp
    exact le_trans (le_sup' (fun e : Fin n × Fin n =>
      bundleUtility v e.1 (y e.2) - bundleUtility v e.1 (y e.1)) (mem_univ (i,j))) he

end FairDivision

theorem solution (n m : ℕ) (hn : 1 ≤ n) (v : Fin n → Fin m → ℝ) :
    ∃ z, IsParetoOptimal v z ∧ IsEF v z ∧ IsProp v z ∧ numSharings z ≤ n - 1 := by
  obtain ⟨z,hz,he,hc⟩ := FairDivision.exactFair v hn
  refine ⟨z,hz,he,?_,hc⟩
  intro i
  have hs := sum_le_sum (s := univ) (fun j _ => he i j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  unfold bundleUtility at hs
  rw [sum_comm] at hs
  simp only [← mul_sum,hz.1.2,mul_one] at hs
  rw [one_div,inv_mul_le_iff₀ (by positivity : (0:ℝ)<n)]
  exact hs
