-- Prove2me | solution 1 for MetricMinTest.proposition_4_1
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T12:03:39.553854+00:00
-- url     : https://prove2.me/submissions/e9adf1e3-227e-40c0-b9ef-8c0e1f1b209d

import Definitions.hex_a5.hex_6e.Def_MetricMinTest_IsGapProfile
import Definitions.hex_3f.hex_22.Def_MetricMinTest_gapMetric
import Definitions.hex_74.hex_12.Def_MetricMinTest_kappa
import Definitions.hex_bc.hex_1c.Def_MetricMinTest_infoWorkload
import Definitions.hex_94.hex_cf.Def_MetricMinTest_certWorkload
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
set_option autoImplicit false

section

open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem lev_le_iff_agree {m b : ℕ} (x y : Fin m → Fin b) (t : ℕ) :
    lev x y ≤ t ↔ ∀ i : Fin m, t ≤ (i:ℕ) → x i = y i := by
  constructor
  · intro H i hi
    by_contra e
    unfold lev at H
    have B : (i:ℕ)+1 ≤ (Finset.univ.filter (fun j => x j ≠ y j)).sup (fun j => (j:ℕ)+1) :=
      Finset.le_sup (f := fun j : Fin m => (j:ℕ)+1) (by simp [e])
    omega
  · intro H
    unfold lev
    apply Finset.sup_le
    intro i hi
    have e := (Finset.mem_filter.mp hi).2
    exact Nat.succ_le_iff.mpr (lt_of_not_ge (fun h => e (H i h)))

theorem lev_symm_exact {m b : ℕ} (x y : Fin m → Fin b) : lev x y = lev y x := by
  unfold lev
  congr 1
  ext i
  simp [ne_comm]

theorem lev_self_exact {m b : ℕ} (x : Fin m → Fin b) : lev x x = 0 := by
  simp [lev]

theorem lev_eq_zero_iff {m b : ℕ} {x y : Fin m → Fin b} : lev x y = 0 ↔ x = y := by
  constructor
  · intro H
    funext i
    exact (lev_le_iff_agree x y 0).1 H.le i (Nat.zero_le _)
  · rintro rfl
    exact lev_self_exact _

theorem lev_triangle_exact {m b : ℕ} (x y z : Fin m → Fin b) :
    lev x z ≤ max (lev x y) (lev y z) := by
  apply (lev_le_iff_agree _ _ _).2
  intro i hi
  exact ((lev_le_iff_agree x y _).1 le_rfl i ((le_max_left _ _).trans hi)).trans
    ((lev_le_iff_agree y z _).1 le_rfl i ((le_max_right _ _).trans hi))

theorem lev_le_depth {m b : ℕ} (x y : Fin m → Fin b) : lev x y ≤ m :=
  (lev_le_iff_agree _ _ _).2 fun i hi => (not_le_of_gt i.isLt hi).elim


end MetricMinTest
end

section

open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

/-- Count the words agreeing with a fixed suffix by freely choosing the prefix. -/
noncomputable def levelBall {m b : ℕ} (x : Fin m → Fin b) (t : ℕ) : Finset (Fin m → Fin b) :=
  Finset.univ.filter (fun y => lev y x ≤ t)

theorem mem_levelBall {m b : ℕ} (x y : Fin m → Fin b) (t : ℕ) :
    y ∈ levelBall x t ↔ lev y x ≤ t := by simp [levelBall]

theorem card_levelBall {m b : ℕ} (x : Fin m → Fin b) {t : ℕ} (ht : t ≤ m) :
    (levelBall x t).card = b^t := by
  classical
  let e : ↥(levelBall x t) ≃ (Fin t → Fin b) :=
    { toFun := fun y i => y.val (Fin.castLE ht i)
      invFun := fun z => ⟨fun i => if h : (i:ℕ) < t then z ⟨i.val,h⟩ else x i,
        (mem_levelBall _ _ _).2 ((lev_le_iff_agree _ _ _).2 (by
          intro i hi
          exact dif_neg (not_lt_of_ge hi)))⟩
      left_inv := by
        intro y
        apply Subtype.ext
        funext i
        change (if h : (i:ℕ) < t then y.val (Fin.castLE ht ⟨i.val,h⟩) else x i) = y.val i
        split
        · rfl
        · exact ((lev_le_iff_agree y.val x t).1 ((mem_levelBall _ _ _).1 y.property)
            i (Nat.le_of_not_gt (by assumption))).symm
      right_inv := by
        intro z
        funext i
        change (if h : ((Fin.castLE ht i):ℕ) < t then z ⟨i.val,h⟩ else x (Fin.castLE ht i)) = z i
        rw [dif_pos (show ((Fin.castLE ht i):ℕ) < t from i.isLt)] }
  have H := Fintype.card_congr e
  simpa [Fintype.card_pi] using H

theorem levelBall_mono {m b : ℕ} (x : Fin m → Fin b) : Monotone (levelBall x) := by
  intro s t h y hy
  exact (mem_levelBall _ _ _).2 (((mem_levelBall _ _ _).1 hy).trans h)

theorem levelBall_all {m b : ℕ} (x : Fin m → Fin b) : levelBall x m = Finset.univ := by
  ext y
  simp [mem_levelBall,lev_le_depth]

theorem levelBall_zero {m b : ℕ} (x : Fin m → Fin b) : levelBall x 0 = {x} := by
  ext y
  simp [mem_levelBall,lev_eq_zero_iff]


end MetricMinTest
end

section
open Set
open scoped BigOperators
namespace MetricMinTest
theorem symmetric_info_optimum {ι : Type} [Fintype ι] (A : ι → ι → ℝ) (s : ℝ) (hs : 0 < s)
    (hSym : ∀ i j, A i j=A j i) (hRow : ∀ i, ∑ j, A i j=s) :
    sInf {W : ℝ | ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = W ∧
      ∀ i, 1 ≤ ∑ j, w j * A i j} = (Fintype.card ι:ℝ)/s := by
  let S : Set ℝ := {W : ℝ | ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = W ∧
      ∀ i, 1 ≤ ∑ j, w j * A i j}
  let K := (Fintype.card ι:ℝ)/s
  have Hup : K ∈ S := by
    refine ⟨fun _ => 1/s,fun _ => by positivity,?_,?_⟩
    · simp [K,div_eq_mul_inv,nsmul_eq_mul]
    · intro i
      rw [←Finset.mul_sum,hRow i,div_mul_cancel₀ _ hs.ne']
  have Hlo : ∀ W ∈ S, K ≤ W := by
    rintro W ⟨w,_,hW,hcover⟩
    have Hcol (j : ι) : ∑ i, A i j=s := by
      rw [show (∑ i, A i j) = ∑ i, A j i from
        Finset.sum_congr rfl (fun i _ => hSym i j)]
      exact hRow j
    have B : (Fintype.card ι:ℝ) ≤ s*W := by
      calc
        _ = ∑ _i : ι, (1:ℝ) := by simp
        _ ≤ ∑ i, ∑ j, w j * A i j := Finset.sum_le_sum (fun i _ => hcover i)
        _ = ∑ j, w j * s := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun j _ => by rw [←Finset.mul_sum,Hcol j])
        _ = s*W := by rw [←Finset.sum_mul,hW,mul_comm]
    exact (div_le_iff₀ hs).2 (by simpa only [mul_comm] using B)
  have HB : BddBelow S := ⟨K,Hlo⟩
  exact le_antisymm (csInf_le HB Hup) (le_csInf ⟨K,Hup⟩ Hlo)


end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem levCount_succ_exact (b t : ℕ) : levCount b (t+1) = (b:ℝ)^(t+1)-(b:ℝ)^t := by
  simp [levCount]

theorem levCount_nonneg {b : ℕ} (hb : 1 ≤ b) (t : ℕ) : 0 ≤ levCount b t := by
  cases t with
  | zero => simp [levCount]
  | succ k =>
    rw [levCount_succ_exact,pow_succ]
    have B : (1:ℝ) ≤ b := by exact_mod_cast hb
    exact sub_nonneg.mpr (le_mul_of_one_le_right (by positivity) B)


end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem finite_gap_antitone {m : ℕ} {γ : ℝ} {g : ℕ → ℝ} (hg : IsGapProfile m γ g) :
    ∀ {s t : ℕ}, s ≤ t → t ≤ m → g t ≤ g s := by
  intro s t H
  induction t with
  | zero => have E : s=0 := by omega
            rw [E]
            intro _
            exact le_rfl
  | succ t ih =>
    intro T
    by_cases E : s=t+1
    · rw [E]
    · have hst : s ≤ t := by omega
      exact (hg.2.1 t (by omega)).trans (ih hst (by omega))

theorem gap_at_depth_nonneg {m : ℕ} {γ : ℝ} {g : ℕ → ℝ} (hg : IsGapProfile m γ g)
    {t : ℕ} (ht : t ≤ m) : 0 ≤ g t := hg.2.2.trans (finite_gap_antitone hg ht le_rfl)

theorem general_shell_card {m b : ℕ} (hb : 1 ≤ b) (x : Fin m → Fin b) {t : ℕ} (ht : t+1 ≤ m) :
    ((levelBall x (t+1) \ levelBall x t).card:ℝ) = levCount b (t+1) := by
  rw [Finset.card_sdiff_of_subset (levelBall_mono x (Nat.le_succ t)),card_levelBall x ht,
    card_levelBall x ((Nat.le_succ t).trans ht),levCount_succ_exact]
  have H : b^t ≤ b^(t+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.cast_sub H]
  push_cast
  rfl

theorem general_level_sum {m b : ℕ} (hb : 1 ≤ b) (x : Fin m → Fin b) (F : ℕ → ℝ) :
    ∀ t ≤ m, (∑ y ∈ levelBall x t, F (lev y x)) =
      ∑ i ∈ Finset.range (t+1), levCount b i*F i := by
  intro t
  induction t with
  | zero => intro _
            simp [levelBall_zero,lev_self_exact,levCount]
  | succ t ih =>
    intro ht
    have Hsub : levelBall x t ⊆ levelBall x (t+1) := levelBall_mono x (Nat.le_succ t)
    have S := Finset.sum_sdiff (f := fun z => F (lev z x)) Hsub
    rw [ih ((Nat.le_succ t).trans ht)] at S
    have V : (∑ y ∈ levelBall x (t+1) \ levelBall x t, F (lev y x)) = levCount b (t+1)*F (t+1) := by
      calc
        _ = ∑ _y ∈ levelBall x (t+1) \ levelBall x t, F (t+1) := by
          apply Finset.sum_congr rfl
          intro y hy
          obtain ⟨hl,hu⟩ := Finset.mem_sdiff.1 hy
          rw [mem_levelBall] at hl hu
          rw [show lev y x=t+1 by omega]
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,general_shell_card hb x ht]
    rw [V] at S
    rw [Finset.sum_range_succ,←S,add_comm]

theorem kappa_pos_exact {b m : ℕ} (hb : 1 ≤ b) {γ : ℝ} (hγ : 0 < γ) {g : ℕ → ℝ}
    (hg : IsGapProfile m γ g) : 0 < kappa b m g := by
  unfold kappa
  have H0 : 0 ∈ Finset.range (m+1) := by simp
  have U := Finset.single_le_sum (f := fun i : ℕ => levCount b i*g i^2)
    (fun i _ => mul_nonneg (levCount_nonneg hb i) (sq_nonneg _)) H0
  rw [show levCount b 0*g 0^2=γ^2 by simp [levCount,hg.1]] at U
  exact (sq_pos_of_pos hγ).trans_le U

theorem general_info_exact {b m : ℕ} (hb : 1 ≤ b) {γ : ℝ} (hγ : 0 < γ) {g : ℕ → ℝ}
    (hg : IsGapProfile m γ g) :
    infoWorkload (gapMetric b m g) γ = (b:ℝ)^m/kappa b m g := by
  have E (i j : Fin m → Fin b) :
      (max (γ-gapMetric b m g i j) 0)^2 = g (lev i j)^2 := by
    unfold gapMetric
    rw [hg.1,sub_sub_cancel,max_eq_left (gap_at_depth_nonneg hg (lev_le_depth i j))]
  have H := symmetric_info_optimum
    (fun i j : Fin m → Fin b => (max (γ-gapMetric b m g i j) 0)^2)
    (kappa b m g) (kappa_pos_exact hb hγ hg)
    (fun i j => by rw [E,E,lev_symm_exact i j])
    (fun i => by
      simp_rw [E,lev_symm_exact i]
      rw [←levelBall_all i,general_level_sum hb i (fun t => g t^2) m le_rfl]
      rfl)
  simpa [infoWorkload,Fintype.card_pi] using H

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem general_level_attained {m b : ℕ} (hb : 2 ≤ b) (x : Fin m → Fin b) {t : ℕ} (ht : t ≤ m) :
    ∃ y, lev x y=t := by
  cases t with
  | zero => exact ⟨x,lev_self_exact x⟩
  | succ k =>
    have H := Finset.card_sdiff_of_subset (levelBall_mono x (Nat.le_succ k))
    rw [card_levelBall x ht,card_levelBall x ((Nat.le_succ k).trans ht)] at H
    have Hlt : b^k < b^(k+1) := by
      rw [pow_succ]
      exact lt_mul_of_one_lt_right (pow_pos (by omega) _) (by omega)
    have Hpos : 0 < (levelBall x (k+1) \ levelBall x k).card := by rw [H]; exact Nat.sub_pos_of_lt Hlt
    obtain ⟨y,hy⟩ := Finset.card_pos.mp Hpos
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.1 hy
    rw [mem_levelBall] at ha hb
    refine ⟨y,?_⟩
    rw [lev_symm_exact x y]
    omega

abbrev PositiveDepth (m : ℕ) (g : ℕ → ℝ) := {t : ℕ // t ≤ m ∧ 0 < g t}
noncomputable def unitPrice (b : ℕ) {m : ℕ} {g : ℕ → ℝ} (t : PositiveDepth m g) : ℝ :=
  1/((b:ℝ)^(t:ℕ)*g t^2)

theorem gap_at_depth {b m : ℕ} {γ : ℝ} {g : ℕ → ℝ} (hg : IsGapProfile m γ g) (i j : Fin m → Fin b) :
    γ-gapMetric b m g i j = g (lev i j) := by
  unfold gapMetric
  rw [hg.1,sub_sub_cancel]

theorem eligible_ball_of_level {b m : ℕ} {γ : ℝ} {g : ℕ → ℝ} (hg : IsGapProfile m γ g)
    (j y : Fin m → Fin b) (he : gapMetric b m g j y < γ) :
    ∃ k : PositiveDepth m g,
      g k=g (lev j y) ∧
      (Finset.univ.filter (fun i => gapMetric b m g i j ≤ gapMetric b m g j y)) = levelBall j k := by
  classical
  let t := lev j y
  have ht : t ≤ m := lev_le_depth _ _
  have gtp : 0 < g t := by
    change 0 < g (lev j y)
    rw [←gap_at_depth hg j y]
    linarith
  let U := (Finset.range (m+1)).filter (fun k => g t ≤ g k)
  have htU : t ∈ U := by simp [U,Nat.lt_succ_of_le ht]
  have NU : U.Nonempty := ⟨t,htU⟩
  let k := U.max' NU
  have K := Finset.mem_filter.1 (Finset.max'_mem U NU)
  have km : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp K.1)
  have tgk : g t ≤ g k := K.2
  have tk : t ≤ k := Finset.le_max' U t htU
  have G : g k = g t := le_antisymm (finite_gap_antitone hg tk km) tgk
  refine ⟨⟨k,km,gtp.trans_le tgk⟩,G,?_⟩
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_levelBall]
  have E : gapMetric b m g i j ≤ gapMetric b m g j y ↔ g t ≤ g (lev i j) := by
    unfold gapMetric t
    constructor <;> intro H <;> linarith
  rw [E]
  constructor
  · intro H
    have V : lev i j ∈ U := by simp [U,Nat.lt_succ_of_le (lev_le_depth i j),H]
    exact Finset.le_max' U _ V
  · intro H
    exact tgk.trans (finite_gap_antitone hg H km)

theorem unitPrice_bddBelow (b m : ℕ) (g : ℕ → ℝ) :
    BddBelow (range (unitPrice b : PositiveDepth m g → ℝ)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨t,rfl⟩
  unfold unitPrice
  positivity

theorem gap_price_per_point_lower {b m : ℕ} (hb : 2 ≤ b) {γ : ℝ} {g : ℕ → ℝ}
    (hg : IsGapProfile m γ g) (j y : Fin m → Fin b) (he : gapMetric b m g j y < γ) :
    (⨅ t : PositiveDepth m g, unitPrice b t) *
      ((Finset.univ.filter (fun i => gapMetric b m g i j ≤ gapMetric b m g j y)).card:ℝ)
      ≤ ((γ-gapMetric b m g j y)^2)⁻¹ := by
  obtain ⟨k,G,B⟩ := eligible_ball_of_level hg j y he
  rw [B,card_levelBall j k.property.1,gap_at_depth hg,←G]
  push_cast
  have E := ciInf_le (unitPrice_bddBelow b m g) k
  calc
    _ ≤ unitPrice b k * (b:ℝ)^(k:ℕ) := mul_le_mul_of_nonneg_right E (by positivity)
    _ = _ := by
      unfold unitPrice
      have HB : (0:ℝ)<b := by exact_mod_cast (by omega : 0<b)
      have HK := k.property.2
      field_simp [show (b:ℝ)^(k:ℕ) ≠ 0 by positivity,HK.ne']

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem general_certificate_exact {b m : ℕ} (hb : 2 ≤ b) {γ : ℝ} (hγ : 0 < γ) {g : ℕ → ℝ}
    (hg : IsGapProfile m γ g) :
    certWorkload (gapMetric b m g) γ =
      (b:ℝ)^m * ⨅ t : PositiveDepth m g, unitPrice b t := by
  classical
  let V := Fin m → Fin b
  let d := gapMetric b m g
  let E := Finset.univ.filter (fun p : V×V => d p.1 p.2 < γ)
  let Ball (p : V×V) := Finset.univ.filter (fun i : V => d i p.1 ≤ d p.1 p.2)
  let C (p : V×V) := ((γ-d p.1 p.2)^2)⁻¹
  let M := ⨅ t : PositiveDepth m g, unitPrice b t
  let N := (Fintype.card V:ℝ)
  let S : Set ℝ := {c | ∃ y : V×V → ℝ, (∀ p, 0 ≤ y p) ∧ (∑ p ∈ E, y p*C p)=c ∧
    ∀ i, 1 ≤ ∑ p ∈ E.filter (fun p => i ∈ Ball p), y p}
  have HB : (0:ℝ)<b := by exact_mod_cast (by omega : 0<b)
  have NN : N=(b:ℝ)^m := by simp [N,V,Fintype.card_pi]
  have NP : 0 < N := by rw [NN]; positivity
  let t0 : PositiveDepth m g := ⟨0,Nat.zero_le _,by rwa [hg.1]⟩
  letI : Nonempty (PositiveDepth m g) := ⟨t0⟩
  have M0 : 0 ≤ M := le_ciInf (by intro t; unfold unitPrice; positivity)
  have distDecl : certWorkload d γ = sInf S := by
    unfold certWorkload
    congr 1
    ext c
    simp only [S,E,Ball,C,Set.mem_setOf_eq,Finset.filter_filter,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  have low (c : ℝ) (hc : c ∈ S) : N*M ≤ c := by
    obtain ⟨y,h0,he,hcover⟩ := hc
    have H : N ≤ ∑ p ∈ E, y p * ((Ball p).card:ℝ) := by
      calc
        _ = ∑ _i : V, (1:ℝ) := by simp [N]
        _ ≤ ∑ i : V, ∑ p ∈ E.filter (fun p => i ∈ Ball p), y p :=
          Finset.sum_le_sum (fun i _ => hcover i)
        _ = _ := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro p _
          rw [←Finset.sum_filter]
          have K : Finset.univ.filter (fun i => i ∈ Ball p) = Ball p := by ext i; simp
          rw [K,Finset.sum_const,nsmul_eq_mul,mul_comm]
    calc
      _ = M*N := mul_comm _ _
      _ ≤ M*(∑ p ∈ E, y p*((Ball p).card:ℝ)) := mul_le_mul_of_nonneg_left H M0
      _ ≤ c := by
        rw [Finset.mul_sum,←he]
        apply Finset.sum_le_sum
        intro p hp
        have J := gap_price_per_point_lower hb hg p.1 p.2 (Finset.mem_filter.1 hp).2
        have K := mul_le_mul_of_nonneg_left J (h0 p)
        simpa only [M,Ball,C,d,mul_left_comm,mul_assoc] using K
  have up (t : PositiveDepth m g) : N*unitPrice b t ∈ S := by
    let pick (i : V) : V := Classical.choose (general_level_attained hb i t.property.1)
    have P (i : V) : lev i (pick i)=t := Classical.choose_spec (general_level_attained hb i t.property.1)
    let w : ℝ := ((b:ℝ)^(t:ℕ))⁻¹
    let y (p : V×V) : ℝ := if p.2=pick p.1 then w else 0
    have w0 : 0 ≤ w := by unfold w; positivity
    have y0 (p : V×V) : 0 ≤ y p := by unfold y; split <;> first | exact w0 | rfl
    have W (j : V) : γ-d j (pick j)=g t := by rw [gap_at_depth hg,P j]
    have Q (j : V) : d j (pick j) < γ := by
      have K := W j; linarith [t.property.2]
    refine ⟨y,y0,?_,?_⟩
    · simp only [E,Finset.sum_filter]
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ _j : V, w*((g t)^2)⁻¹ := by
          apply Finset.sum_congr rfl
          intro j _
          calc
            _ = (if d j (pick j) < γ then y (j,pick j)*C (j,pick j) else 0) := by
              apply Finset.sum_eq_single_of_mem (pick j) (Finset.mem_univ _)
              intro v _ hv
              by_cases H : d j v < γ <;> simp [H,y,hv]
            _ = _ := by simp [Q,y,C,W]
        _ = _ := by
          rw [Finset.sum_const,nsmul_eq_mul]
          unfold N w unitPrice
          simp only [Finset.card_univ,one_div,mul_inv]
    · intro i
      simp only [E,Finset.filter_filter,Finset.sum_filter]
      rw [Fintype.sum_prod_type]
      have row (j : V) : (if j ∈ levelBall i t then w else 0) ≤
          ∑ v : V, if d j v < γ ∧ i ∈ Ball (j,v) then y (j,v) else 0 := by
        by_cases H : j ∈ levelBall i t
        · have L : lev i j ≤ (t:ℕ) := by
            rw [lev_symm_exact i j]
            exact (mem_levelBall _ _ _).1 H
          have G := finite_gap_antitone hg L t.property.1
          have D : d i j ≤ d j (pick j) := by
            have T := gap_at_depth hg i j
            change γ-d i j = _ at T
            linarith [W j]
          have G' : i ∈ Ball (j,pick j) := by simp [Ball,D]
          rw [if_pos H]
          have Z := Finset.single_le_sum (s := Finset.univ)
            (f := fun v : V => if d j v < γ ∧ i ∈ Ball (j,v) then y (j,v) else 0)
            (fun v _ => by split <;> first | exact y0 _ | rfl) (Finset.mem_univ (pick j))
          simpa [Q,G',y] using Z
        · rw [if_neg H]
          exact Finset.sum_nonneg fun v _ => by split <;> first | exact y0 _ | rfl
      calc
        1 = ∑ j : V, if j ∈ levelBall i t then w else 0 := by
          rw [←Finset.sum_filter]
          have F : Finset.univ.filter (fun j => j ∈ levelBall i t) = levelBall i t := by ext j; simp
          rw [F,Finset.sum_const,nsmul_eq_mul,card_levelBall i t.property.1]
          push_cast
          unfold w
          exact (mul_inv_cancel₀ (show (b:ℝ)^(t:ℕ) ≠ 0 by positivity)).symm
        _ ≤ _ := Finset.sum_le_sum fun j _ => row j
  have HBdd : BddBelow S := ⟨N*M,low⟩
  have SN : S.Nonempty := ⟨_,up t0⟩
  rw [distDecl,←NN]
  change sInf S = N*M
  apply le_antisymm _ (le_csInf SN low)
  have U (t : PositiveDepth m g) : (sInf S)/N ≤ unitPrice b t :=
    (div_le_iff₀ NP).2 (by simpa only [mul_comm] using csInf_le HBdd (up t))
  exact (div_le_iff₀ NP).1 (show (sInf S)/N ≤ M from le_ciInf U) |>.trans_eq (mul_comm M N)

end MetricMinTest
end

section
set_option autoImplicit false
open MetricMinTest

theorem solution (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (γ : ℝ) (hγ : 0 < γ) (g : ℕ → ℝ)
    (hg : IsGapProfile m γ g) :
    infoWorkload (gapMetric b m g) γ = (b : ℝ) ^ m / kappa b m g ∧
    certWorkload (gapMetric b m g) γ =
      (b : ℝ) ^ m * ⨅ t : {t : ℕ // t ≤ m ∧ 0 < g t}, 1 / ((b : ℝ) ^ (t : ℕ) * g t ^ 2) := by
  exact ⟨general_info_exact (by omega) hγ hg,general_certificate_exact hb hγ hg⟩

end
