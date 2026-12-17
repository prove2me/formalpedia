-- Prove2me | solution 1 for SwitchbackFLD.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:51:25.263677+00:00
-- url     : https://prove2.me/submissions/bd10e12b-4cd5-468d-8b91-ee9fc8b64e87

import Theorems.hex_0b.hex_5a.Thm_SwitchbackFLD_expected_price_normalized_average
import Definitions.hex_f0.hex_be.Def_SwitchbackFLD_CutoffDemand
import Theorems.hex_c2.hex_8a.Thm_SwitchbackFLD_finite_first_acceptable_price_reward
import Theorems.hex_b9.hex_bc.Thm_SwitchbackFLD_lemma_2
import Theorems.hex_c1.hex_64.Thm_SwitchbackFLD_geometric_horizon_limit
open Finset SwitchbackFLD MeasureTheory Filter Topology
private def BoundedCohorts (V H : ℝ) (P : Population) : Prop :=
  Measurable P.arr ∧ Measurable P.val ∧ Measurable P.pat ∧ BeliefMeasurable P ∧
    (∀ ω, 1 ≤ P.arr ω) ∧ (∀ t : ℕ, 1 ≤ t → P.μ {ω | P.arr ω = t} ≤ ENNReal.ofReal H) ∧
    (∀ ω, 0 ≤ P.val ω ∧ P.val ω ≤ V) ∧ (∀ ω, 0 ≤ P.pat ω ∧ P.pat ω ≤ 1)


namespace SwitchbackFLD.Reconstruction

noncomputable def weight (q : Fin 3 → ℝ) (i l : Fin 3) : ℝ :=
  (![![1/q 0,0,0],![1,(q 1+q 2)/q 1,0],![1,1,1]] : Fin 3 → Fin 3 → ℝ) i l

theorem calibration (q : Fin 3 → ℝ) (hq : ∀ i,0<q i) (hs : ∑ i,q i=1)
    (i : Fin 3) (A : Finset (Fin 3)) (up : ∀ j ∈ A, ∀ l, j ≤ l → l ∈ A) :
    ∑ l ∈ A, q l*weight q i l = (∑ l ∈ A, q l)*(if i∈A then 1 else 0) := by
  have h0 := (hq 0).ne'
  have h1 := (hq 1).ne'
  have h01 : (0:Fin 3) ≤ 1 := by decide
  have h12 : (1:Fin 3) ≤ 2 := by decide
  have hsum : q 0+q 1+q 2=1 := by simpa [Fin.sum_univ_three,add_assoc] using hs
  have sumA (f : Fin 3 → ℝ) : (∑ l ∈ A,f l) = ∑ l : Fin 3, if l∈A then f l else 0 := by simp [← sum_filter]
  rw [sumA,sumA,Fin.sum_univ_three,Fin.sum_univ_three]
  have h01' := fun h => up 0 h 1 h01
  have h12' := fun h => up 1 h 2 h12
  have cancel : q 1*((q 1+q 2)/q 1)=q 1+q 2 := by field_simp
  fin_cases i <;> by_cases b0 : 0∈A <;> by_cases b1 : 1∈A <;> by_cases b2 : 2∈A <;>
    simp_all [weight,add_assoc] <;> linarith

theorem wait_bound (q : Fin 3 → ℝ) (hq : ∀ i,0<q i) (hs : ∑ i,q i=1)
    (i : Fin 3) (A : Finset (Fin 3)) (up : ∀ j ∈ A, ∀ l, j ≤ l → l ∈ A) (T s : ℕ) :
    let tag := if i∈A then (1:ℝ) else 0
    |(∑ j : Fin T → Fin 3, (∏ k,q (j k)) *
      ∑ t : Fin T, (if s ≤ t.val ∧ j t ∈ A ∧ ∀ k : Fin T, s ≤ k.val → k<t → j k∉A then weight q i (j t) else 0))
      - tag| ≤ (1-q 2)^(T-s) := by
  intro tag
  let r := ∑ i ∈ univ \ A,q i
  have hr : 0≤r := sum_nonneg fun j _ => (hq j).le
  have mass : r + ∑ i ∈ A,q i = 1 := (sum_sdiff (subset_univ A)).trans hs
  have qs : q 0+q 1+q 2=1 := by simpa [Fin.sum_univ_three,add_assoc] using hs
  have q2 : q 2 < 1 := by linarith [hq 0,hq 1]
  rw [finite_first_acceptable_price_reward q hs,calibration q hq hs i A up]
  by_cases hi : i∈A
  · have h2 := up i hi 2 (Fin.le_last i)
    have le : q 2 ≤ ∑ l ∈ A,q l := single_le_sum (f:=q) (fun j _ => (hq j).le) h2
    have rr : r ≤ 1-q 2 := by linarith
    have geom := geom_sum_mul_neg r (T-s)
    simp only [tag,if_pos hi,mul_one]
    change |(∑ l ∈ A,q l)*(∑ h ∈ range (T-s),r^h)-1| ≤ _
    have eq : (∑ l ∈ A,q l)*(∑ h ∈ range (T-s),r^h)-1 = -r^(T-s) := by
      rw [show (∑ l ∈ A,q l) = 1-r by linarith,mul_comm];linarith
    rw [eq,abs_neg,abs_of_nonneg (pow_nonneg hr _)]
    exact pow_le_pow_left₀ hr rr _
  · simp [tag,hi,sub_nonneg.mpr q2.le]

theorem Nhat_weight (p : ℝ) (q : Fin 3 → ℝ) (P : Population) (e d : ℝ) (T : ℕ) (j : ℕ → Fin 3) (i : Fin 3) :
    Nhat p q P e d T j i = (1/(T:ℝ))*∑ t ∈ Icc 1 T, totalSales (threeS p e) q d P j t * weight q i (j (t-1)) := by
  classical
  let C := totalSales (threeS p e) q d P j
  fin_cases i
  · change (1/((T:ℝ)*q 0))*(∑ t ∈ Icc 1 T,C t*(if j (t-1)=0 then 1 else 0)) = _
    rw [show 1/((T:ℝ)*q 0) = 1/(T:ℝ)*(1/q 0) by simp [div_eq_mul_inv,mul_comm],mul_assoc,Finset.mul_sum]
    congr 1;apply sum_congr rfl;intro t _
    generalize j (t-1)=l;fin_cases l <;> simp [weight,C,mul_comm]
  · change _ + _ = _
    rw [show (q 1+q 2)/((T:ℝ)*q 1) = 1/(T:ℝ)*((q 1+q 2)/q 1) by ring_nf, mul_assoc,← mul_add,Finset.mul_sum,← Finset.sum_add_distrib]
    congr 1;apply sum_congr rfl;intro t _
    generalize j (t-1)=l;fin_cases l <;> simp [weight,C,mul_comm]
  · change 1/(T:ℝ)*(∑ t ∈ Icc 1 T,C t) = _
    congr 1;apply sum_congr rfl;intro t _
    generalize j (t-1)=l;fin_cases l <;> simp [weight,C]
end SwitchbackFLD.Reconstruction
open Finset SwitchbackFLD MeasureTheory Filter Topology
namespace SwitchbackFLD.Reconstruction

theorem sum_periods (T : ℕ) (f : ℕ → ℝ) : (∑ t ∈ Icc 1 T,f t) = ∑ s : Fin T,f (s+1) := by
  rw [Fin.sum_univ_eq_sum_range (fun s => f (s+1)), show Icc 1 T = Ico 1 (T+1) by ext; simp, sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

noncomputable def cohortμ (P : Population) (s : ℕ) := P.μ.restrict {ω | P.arr ω = s+1}

theorem cohort_prob {V : ℝ} (P : Population) {H : ℝ} (hP : BoundedCohorts V H P) (s : ℕ) : IsFiniteMeasure (cohortμ P s) :=
  ⟨by simpa [cohortμ] using (hP.2.2.2.2.2.1 (s+1) (by omega)).trans_lt ENNReal.ofReal_lt_top⟩

theorem cohort_ae {V : ℝ} (P : Population) {H : ℝ} (hP : BoundedCohorts V H P) (s : ℕ) :
    ∀ᵐ ω ∂cohortμ P s, P.arr ω = s+1 := ae_restrict_mem (measurableSet_eq_fun hP.1 measurable_const)

noncomputable def pay (p e d : ℝ) (q : Fin 3 → ℝ) (P : Population) {T : ℕ}
    (i : Fin 3) (j : Fin T → Fin 3) (ω : P.Ω) : ℝ := by
  classical
  exact ∑ t : Fin T, if FirstBuyAt (threeS p e) q d P (extendPath j) ω (t+1) then weight q i (j t) else 0

private theorem sale_split (p e d V : ℝ) (q : Fin 3 → ℝ) (P : Population) {H : ℝ} (hP : BoundedCohorts V H P)
    (hm : SalesMeasurable (threeS p e) q d P) {T : ℕ} (j : Fin T → Fin 3) (t : Fin T) :
    totalSales (threeS p e) q d P (extendPath j) (t+1) =
      ∑ s : Fin T, (cohortμ P s).real {ω | FirstBuyAt (threeS p e) q d P (extendPath j) ω (t+1)} := by
  classical
  let B := {ω | FirstBuyAt (threeS p e) q d P (extendPath j) ω (t+1)}
  let D (s : Fin T) := B ∩ {ω | P.arr ω=s+1}
  have hB : MeasurableSet B := (hm _ _).1
  have union : B = ⋃ s ∈ (univ : Finset (Fin T)), D s := by
    ext ω;constructor
    · intro h
      have ha := hP.2.2.2.2.1 ω
      have hl : P.arr ω ≤ t+1 := h.1
      exact Set.mem_iUnion₂.mpr ⟨⟨P.arr ω-1,by omega⟩,mem_univ _,h,by dsimp;omega⟩
    · intro h;obtain ⟨s,_,h'⟩ := Set.mem_iUnion₂.mp h;exact h'.1
  change P.μ.real B = _
  calc
    _ = ∑ s : Fin T,P.μ.real (D s) := by
      conv_lhs => rw [union]
      apply measureReal_biUnion_finset
      · intro s _ l _ hne
        exact Set.disjoint_left.mpr fun ω hs hl => hne (Fin.ext (by have hh := hs.2.symm.trans hl.2;omega))
      · exact fun s _ => hB.inter (measurableSet_eq_fun hP.1 measurable_const)
      · intro s _;apply measure_ne_top_of_subset Set.inter_subset_right
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hP.2.2.2.2.2.1 _ (by omega))
    _ = _ := sum_congr rfl fun s _ => by simp only [cohortμ,measureReal_def,Measure.restrict_apply hB,D,B]

theorem pay_int (p e d V : ℝ) (q : Fin 3 → ℝ) (P : Population) {H : ℝ} (hP : BoundedCohorts V H P)
    (hm : SalesMeasurable (threeS p e) q d P) {T : ℕ} (j : Fin T → Fin 3) (s : ℕ) (i : Fin 3) :
    Integrable (pay p e d q P i j) (cohortμ P s) := by
  classical
  letI := cohort_prob P hP s
  apply integrable_finsetSum
  intro t _
  exact (integrable_const (weight q i (j t))).indicator (hm _ _).1

theorem weighted_path_mean (p e d V : ℝ) (q : Fin 3 → ℝ) (P : Population) {H : ℝ} (hP : BoundedCohorts V H P)
    (hm : SalesMeasurable (threeS p e) q d P) (T : ℕ) (i : Fin 3) :
    (∑ j : Fin T → Fin 3, (∏ t,q (j t))*Nhat p q P e d T (extendPath j) i) =
      (1/(T:ℝ))*∑ s : Fin T, ∫ ω, ∑ j : Fin T → Fin 3, (∏ t,q (j t))*pay p e d q P i j ω ∂cohortμ P s := by
  classical
  have expand (j : Fin T → Fin 3) (s : Fin T) :
      (∫ ω,pay p e d q P i j ω ∂cohortμ P s) =
      ∑ t : Fin T,(cohortμ P s).real {ω | FirstBuyAt (threeS p e) q d P (extendPath j) ω (t+1)} * weight q i (j t) := by
    letI := cohort_prob P hP s
    unfold pay
    rw [integral_finsetSum]
    · apply sum_congr rfl;intro t _
      exact integral_indicator_const (μ:=cohortμ P s) (weight q i (j t)) (hm _ _).1
    · intro t _;exact (integrable_const (weight q i (j t))).indicator (hm _ _).1
  have path (j : Fin T → Fin 3) : Nhat p q P e d T (extendPath j) i =
      1/(T:ℝ)*∑ s : Fin T, ∫ ω,pay p e d q P i j ω ∂cohortμ P s := by
    rw [Nhat_weight,sum_periods]
    simp only [Nat.add_sub_cancel,extendPath, dif_pos (Fin.isLt _),Fin.eta,expand,sale_split p e d V q P hP hm,Finset.sum_mul]
    congr 1;exact Finset.sum_comm
  have comm (j : Fin T → Fin 3) (x : ℝ) := mul_left_comm (∏ t,q (j t)) (1/(T:ℝ)) x
  simp only [path,comm, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro s _
  rw [integral_finsetSum]
  · simp [integral_const_mul]
  · exact fun j _ => (pay_int p e d V q P hP hm j s i).const_mul _

end SwitchbackFLD.Reconstruction
open Finset SwitchbackFLD MeasureTheory Filter Topology
namespace SwitchbackFLD.Reconstruction
noncomputable def tag (v z : ℝ) : ℝ := if z ≤ v then 1 else 0
noncomputable def coeffBound (q : Fin 3 → ℝ) (i : Fin 3) := 1 + ∑ l : Fin 3, |weight q i l|

theorem pay_bound (p e d : ℝ) (q : Fin 3 → ℝ) (P : Population) {T : ℕ} (i : Fin 3) (j : Fin T → Fin 3) (ω : P.Ω) :
    |pay p e d q P i j ω| ≤ ∑ l : Fin 3, |weight q i l| := by
  classical
  unfold pay
  by_cases h : ∃ t : Fin T, FirstBuyAt (threeS p e) q d P (extendPath j) ω (t+1)
  · obtain ⟨t,ht⟩ := h
    rw [Finset.sum_eq_single t,if_pos ht]
    · exact single_le_sum (f:=fun l => |weight q i l|) (fun l _ => abs_nonneg _) (mem_univ _)
    · intro k _ hk
      rw [if_neg];intro hb
      rcases lt_or_gt_of_ne hk with h|h
      · exact ht.2.2 _ hb.1 (by omega) hb.2.1
      · exact hb.2.2 _ ht.1 (by omega) ht.2.1
    · simp
  · rw [sum_eq_zero (fun t _ => if_neg (fun ht => h ⟨t,ht⟩)),abs_zero]
    exact sum_nonneg fun l _ => abs_nonneg _

theorem buyer_error (p e d V Γ r : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i, 0<q i) (hs : ∑ i,q i=1)
    (P : Population) {H : ℝ} (hP : BoundedCohorts V H P) (hΓ : Assumption1 Γ P) (he : 0<e)
    (hS : ∀ i,0≤threeS p e i) (hd : 0<d ∧ d<1) (hr : 0<r) (hsmall : Γ*max V p/(1-Γ)^2*d < r)
    {T : ℕ} (s : Fin T) (i : Fin 3) (ω : P.Ω) (harr : P.arr ω=s+1) :
    let z := fun l => threeCut p e q l (P.pat ω)
    let v := P.val ω
    |(∑ j : Fin T → Fin 3,(∏ t,q (j t))*pay p e d q P i j ω) - tag v (z i)| ≤
      coeffBound q i * (∑ l : Fin 3, (tag v (z l-r)-tag v (z l+r))) + (1-q 2)^(T-s.val) := by
  classical
  intro z v
  let S := threeS p e
  have rangeS (i) : 0 ≤ S i ∧ S i ≤ p := ⟨hS _,by fin_cases i <;> simp [S,threeS] <;> linarith⟩
  have anti : StrictAnti S := by intro x y h;fin_cases x <;> fin_cases y <;> simp_all [S,threeS,Fin.lt_def] <;> linarith
  have hpat := (hP.2.2.2.2.2.2.2 ω).1
  have ha := hΓ.2 ω
  have nonneg (l : Fin 3) : 0 ≤ tag v (z l-r)-tag v (z l+r) := by
    unfold tag;split_ifs <;> linarith
  have hc : 0 ≤ coeffBound q i := by unfold coeffBound; positivity
  have qsum : q 0+q 1+q 2 = 1 := by simpa [Fin.sum_univ_three,add_assoc] using hs
  have hq2 : 0 ≤ 1-q 2 := by linarith [hq 0,hq 1]
  let A := univ.filter (fun l => z l ≤ v)
  have mem (l) : l∈A ↔ z l ≤ v := by simp [A]
  have up : ∀ j∈A,∀ l,j≤l → l∈A := by
    intro j hj l hjl
    apply (mem l).mpr;apply le_trans _ ((mem j).mp hj)
    have hsl := anti.antitone hjl
    change S l + _ ≤ S j + _
    apply add_le_add hsl
    unfold optionValue
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hpat (sub_pos.mpr (ha.trans hΓ.1)).le)
    apply sum_le_sum;intro u _;gcongr
    exact (hq _).le
  by_cases good : ∀ l, z l+r ≤ v ∨ v < z l-r
  · have rule (j : Fin T → Fin 3) (k : Fin T) :
        BuysAt S q d P (extendPath j) ω (k+1) ↔ j k ∈ A := by
      let J := extendPath j
      have h := lemma_2 S q V p Γ rangeS anti hq hs hΓ.1 v (P.pat ω) (hP.2.2.2.2.2.2.1 ω)
        ⟨hpat,ha⟩ (P.post ω 2 S q d) d hd (fun t : Fin (k.val+1) => J t)
      have eq : J k = j k := by simp [J,extendPath,k.isLt]
      change (z (J k)+_ ≤ v → BuysAt S q d P J ω (k+1)) ∧ (v < z (J k)-_ → ¬BuysAt S q d P J ω (k+1)) at h
      have h' := good (j k)
      rw [mem]
      rcases h' with g|g
      · exact iff_of_true (h.1 (by rw [eq];linarith)) (by linarith)
      · exact iff_of_false (h.2 (by rw [eq];linarith)) (by linarith)
    have payeq (j : Fin T → Fin 3) : pay p e d q P i j ω =
        ∑ t : Fin T, if s.val ≤ t.val ∧ j t ∈ A ∧ ∀ k : Fin T, s.val ≤ k.val → k<t → j k∉A then weight q i (j t) else 0 := by
      apply sum_congr rfl;intro t _
      have eq : FirstBuyAt S q d P (extendPath j) ω (t+1) ↔
          s.val ≤ t.val ∧ j t ∈ A ∧ ∀ k : Fin T, s.val ≤ k.val → k<t → j k∉A := by
        constructor
        · rintro ⟨h,ht,hprev⟩
          exact ⟨by omega,(rule j t).mp ht,fun k hk hk' ha' => hprev (k+1) (by omega) (by omega) ((rule j k).mpr ha')⟩
        · rintro ⟨h,ht,hprev⟩
          refine ⟨by omega,(rule j t).mpr ht,?_⟩
          intro u hu hut hb
          let k : Fin T := ⟨u-1,by omega⟩
          have eku : k.val+1=u := by dsimp [k];omega
          exact hprev k (by dsimp [k];omega) (by change u-1<t.val;omega) ((rule j k).mp (eku.symm ▸ hb))
      exact if_congr eq rfl rfl
    simp_rw [payeq]
    have h := wait_bound q hq hs i A up T s.val
    change |_- (if i∈A then 1 else 0)| ≤ _ at h
    have tagEq : (if i∈A then (1:ℝ) else 0) = tag v (z i) := if_congr (mem i) rfl rfl
    rw [tagEq] at h
    exact h.trans (le_add_of_nonneg_left (mul_nonneg hc (sum_nonneg fun l _ => nonneg l)))
  · push Not at good
    obtain ⟨l,hl,hl'⟩ := good
    have one : 1 ≤ ∑ l : Fin 3, (tag v (z l-r)-tag v (z l+r)) := by
      calc
        _ = tag v (z l-r)-tag v (z l+r) := by simp [tag,hl',not_le.mpr hl]
        _ ≤ _ := single_le_sum (fun j _ => nonneg j) (mem_univ _)
    have ww : (∑ j : Fin T → Fin 3,∏ t,q (j t))=1 := by
      simpa [hs] using (Finset.prod_univ_sum (fun _ : Fin T => (univ : Finset (Fin 3))) (fun _ l => q l)).symm
    have hpay : |∑ j : Fin T → Fin 3,(∏ t,q (j t))*pay p e d q P i j ω| ≤ ∑ l : Fin 3, |weight q i l| := by
      calc
        _ ≤ _ := abs_sum_le_sum_abs ..
        _ ≤ ∑ j : Fin T → Fin 3, (∏ t,q (j t))*(∑ l : Fin 3, |weight q i l|) := sum_le_sum fun j _ => by
          rw [abs_mul,abs_of_nonneg (prod_nonneg fun t _ => (hq _).le)]
          exact mul_le_mul_of_nonneg_left (pay_bound ..) (prod_nonneg fun t _ => (hq _).le)
        _ = _ := by rw [← sum_mul,ww,one_mul]
    have htag : |tag v (z i)| ≤ 1 := by unfold tag;split_ifs <;> norm_num
    apply (abs_sub ..).trans
    calc
      _ ≤ coeffBound q i := by unfold coeffBound;linarith
      _ ≤ _ := (le_mul_of_one_le_right hc one).trans (le_add_of_nonneg_right (pow_nonneg hq2 _))
end SwitchbackFLD.Reconstruction
open Finset SwitchbackFLD MeasureTheory Filter Topology
namespace SwitchbackFLD.Reconstruction
private theorem cutoff_int (V : ℝ) (P : Population) {H : ℝ} (hP : BoundedCohorts V H P) (s : ℕ) (z : ℝ → ℝ)
    (hz : Measurable z) :
    Integrable (fun ω => tag (P.val ω) (z (P.pat ω))) (cohortμ P s) ∧
    (∫ ω,tag (P.val ω) (z (P.pat ω)) ∂cohortμ P s) = cutoffDemand P (s+1) z := by
  classical
  letI := cohort_prob P hP s
  let B := {ω | z (P.pat ω) ≤ P.val ω}
  have hB : MeasurableSet B := measurableSet_le (hz.comp hP.2.2.1) hP.2.1
  change Integrable (B.indicator fun _ => (1:ℝ)) _ ∧ (∫ ω,B.indicator (fun _ => (1:ℝ)) ω ∂_) = _
  refine ⟨(integrable_const 1).indicator hB,?_⟩
  rw [integral_indicator_const _ hB];simp only [smul_eq_mul,mul_one]
  unfold cohortμ cutoffDemand
  rw [measureReal_restrict_apply hB,Set.inter_comm];rfl

private theorem tails (Q : ℝ) (hQ : 0≤Q) (hq : Q<1) (T : ℕ) :
    (∑ s : Fin T, Q^(T-s.val)) ≤ 1/(1-Q) := by
  rw [Fin.sum_univ_eq_sum_range (fun s => Q^(T-s))]
  let t := (range T).image (T-·)
  calc
    _ = ∑ u ∈ t,Q^u := by
      rw [sum_image]
      intro i hi j hj h
      change T-i = T-j at h
      have := mem_range.mp hi; have := mem_range.mp hj; omega
    _ ≤ ∑' u : ℕ,Q^u := (summable_geometric_of_lt_one hQ hq).sum_le_tsum _ (fun u _ => pow_nonneg hQ u)
    _ = _ := by simpa [one_div] using (hasSum_geometric_of_lt_one hQ hq).tsum_eq

theorem finite_mean (p e d V Γ r : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i,0<q i) (hs : ∑ i,q i=1)
    (P : Population) {H : ℝ} (hP : BoundedCohorts V H P) (hΓ : Assumption1 Γ P) (he : 0<e) (hS : ∀ i,0≤threeS p e i)
    (hd : 0<d ∧ d<1) (hm : SalesMeasurable (threeS p e) q d P) (hr : 0<r)
    (hsmall : Γ*max V p/(1-Γ)^2*d<r) (T : ℕ) (i : Fin 3) :
    let av := fun l x => cesaro (fun t => cutoffDemand P t (fun g => threeCut p e q l g+x)) T
    |(∑ j : Fin T → Fin 3,(∏ t,q (j t))*Nhat p q P e d T (extendPath j) i)-av i 0| ≤
      coeffBound q i*(∑ l : Fin 3, (av l (-r)-av l r))+((max 0 H)*(1/q 2))/(T:ℝ) := by
  classical
  intro av
  let Z := threeCut p e q
  let tagx (l : Fin 3) (x : ℝ) (ω : P.Ω) := tag (P.val ω) (Z l (P.pat ω)+x)
  let c (s : ℕ) (l : Fin 3) (x : ℝ) := cutoffDemand P (s+1) (fun g => Z l g+x)
  let Y (ω : P.Ω) := ∑ j : Fin T → Fin 3, (∏ t,q (j t))*pay p e d q P i j ω
  let b := coeffBound q i
  have ti s l x : Integrable (tagx l x) (cohortμ P s) ∧ (∫ ω,tagx l x ω ∂cohortμ P s) = c s l x :=
    cutoff_int V P hP s (fun g => Z l g+x) (by dsimp [Z,threeCut,optionValue];fun_prop)
  have yi s : Integrable Y (cohortμ P s) := integrable_finsetSum _ fun j _ => (pay_int p e d V q P hP hm j s i).const_mul _
  have mm (s : Fin T) :
      |(∫ ω,Y ω ∂cohortμ P s)-c s i 0| ≤ b*(∑ l : Fin 3, (c s l (-r)-c s l r))+(max 0 H)*(1-q 2)^(T-s.val) := by
    let μ := cohortμ P s
    letI := cohort_prob P hP s.val
    let B (ω : P.Ω) := ∑ l : Fin 3,(tagx l (-r) ω - tagx l r ω)
    have bi : Integrable B μ := integrable_finsetSum _ fun l _ => (ti s l (-r)).1.sub (ti s l r).1
    have hbound : ∀ᵐ ω ∂μ, |Y ω-tagx i 0 ω| ≤ b * B ω + (1-q 2)^(T-s.val) := by
      filter_upwards [cohort_ae P hP s] with ω hω
      simpa only [Y,tagx,add_zero,B,sub_eq_add_neg,Z,b] using buyer_error p e d V Γ r q hq hs P hP hΓ he hS hd hr hsmall s i ω hω
    have step := integral_mono_ae (μ:=μ) ((yi s).sub (ti s i 0).1).abs ((bi.const_mul b).add (integrable_const _)) hbound
    rw [← (ti s i 0).2,← integral_sub (yi s) (ti s i 0).1]
    apply (abs_integral_le_integral_abs ..).trans
    apply step.trans
    simp only [Pi.add_apply]
    rw [integral_add (bi.const_mul b) (integrable_const _),integral_const_mul,integral_const]
    rw [smul_eq_mul]
    apply add_le_add
    swap
    · have hh : μ.real Set.univ ≤ max 0 H := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hP.2.2.2.2.2.1 (s+1) (by omega))
        simpa [μ,cohortμ,measureReal_def,ENNReal.toReal_ofReal',max_comm] using h
      apply mul_le_mul_of_nonneg_right hh
      have qs : q 0+q 1+q 2=1 := by simpa [Fin.sum_univ_three,add_assoc] using hs
      exact pow_nonneg (by linarith [hq 0,hq 1]) _
    apply le_of_eq
    congr 1
    unfold B
    rw [integral_finsetSum]
    · apply sum_congr rfl;intro l _
      rw [integral_sub (ti s l (-r)).1 (ti s l r).1,(ti s l (-r)).2,(ti s l r).2]
    · exact fun l _ => (ti s l (-r)).1.sub (ti s l r).1
  have avg (l x) : av l x = 1/(T:ℝ)*∑ s : Fin T,c s l x := by unfold av cesaro; rw [sum_periods]
  have qs : q 0+q 1+q 2=1 := by simpa [Fin.sum_univ_three,add_assoc] using hs
  have tail := tails (1-q 2) (by linarith [hq 0,hq 1]) (by linarith [hq 2]) T
  rw [weighted_path_mean p e d V q P hP hm,avg,← mul_sub,← sum_sub_distrib,abs_mul,abs_of_nonneg (by positivity : 0≤1/(T:ℝ))]
  calc
    _ ≤ (1/(T:ℝ)) * ∑ s : Fin T, (b*(∑ l : Fin 3,(c s l (-r)-c s l r))+(max 0 H)*(1-q 2)^(T-s.val)) :=
      mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun s _ => mm s)) (by positivity)
    _ = (1/(T:ℝ))*(b*∑ l : Fin 3, ∑ s : Fin T, (c s l (-r)-c s l r))+
        (1/(T:ℝ))*((max 0 H)*∑ s : Fin T,(1-q 2)^(T-s.val)) := by rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm,mul_add]
    _ ≤ _ := by
      simp only [avg,← mul_sub, ← mul_sum, sum_sub_distrib]
      have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tail (le_max_left 0 H)) (show 0≤1/(T:ℝ) by positivity)
      simp only [sub_sub_cancel] at hh
      rw [mul_left_comm (1/(T:ℝ)) b]
      apply add_le_add le_rfl
      convert! hh using 1 <;> ring
end SwitchbackFLD.Reconstruction
open SwitchbackFLD SwitchbackFLD.Reconstruction MeasureTheory Filter Topology
private theorem geosum_bound (d : ℝ) (hd : 0 < d) (hd' : d < 1) {f : ℕ → ℝ} {M : ℝ}
    (hf : ∀ k, |f k| ≤ M) : Summable (fun k => d*(1-d)^k * f k) :=
  Summable.of_norm_bounded (((summable_geometric_of_lt_one (sub_nonneg.mpr hd'.le) (sub_lt_self 1 hd)).mul_left d).mul_right M)
    (fun k => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hd.le (pow_nonneg (sub_nonneg.mpr hd'.le) _))]
                 exact mul_le_mul_of_nonneg_left (hf k) (mul_nonneg hd.le (pow_nonneg (sub_nonneg.mpr hd'.le) _)))

private theorem squeeze_param {f : ℝ → ℝ} {L : ℝ} {g h : ℝ → ℝ → ℝ} {l u : ℝ → ℝ}
    (lo : Tendsto l (𝓝[>] 0) (𝓝 L)) (hi : Tendsto u (𝓝[>] 0) (𝓝 L))
    (hl : ∀ r > 0, Tendsto (g r) (𝓝[>] 0) (𝓝 (l r)))
    (hu : ∀ r > 0, Tendsto (h r) (𝓝[>] 0) (𝓝 (u r)))
    (hb : ∀ r > 0, ∀ᶠ d in 𝓝[>] 0, g r d ≤ f d ∧ f d ≤ h r d) :
    Tendsto f (𝓝[>] 0) (𝓝 L) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and (lo.eventually_const_lt ha)).exists
    filter_upwards [(hl r hr).eventually_const_lt hr', hb r hr] with d hd hb'
    exact hd.trans_le hb'.1
  · intro a ha
    obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and (hi.eventually_lt_const ha)).exists
    filter_upwards [(hu r hr).eventually_lt_const hr', hb r hr] with d hd hb'
    exact hb'.2.trans_lt hd

private theorem random_sandwich (f : ℝ → ℕ → ℝ) (A B : ℝ → ℕ → ℝ) (l u : ℝ → ℝ) (L : ℝ)
    (hl : Tendsto l (𝓝[>] 0) (𝓝 L)) (hu : Tendsto u (𝓝[>] 0) (𝓝 L))
    (ha : ∀ r > 0, Tendsto (A r) atTop (𝓝 (l r))) (hb : ∀ r > 0, Tendsto (B r) atTop (𝓝 (u r)))
    (hbound : ∀ r > 0, ∀ᶠ d in 𝓝[>] 0, ∀ k, A r k ≤ f d k ∧ f d k ≤ B r k) :
    Tendsto (fun d => ∑' k : ℕ, d*(1-d)^k*f d k) (𝓝[>] 0) (𝓝 L) := by
  apply squeeze_param (g := fun r d => ∑' k, d*(1-d)^k*A r k) (h := fun r d => ∑' k, d*(1-d)^k*B r k) hl hu
    (fun r hr => geometric_horizon_limit _ _ (ha r hr)) (fun r hr => geometric_horizon_limit _ _ (hb r hr))
  intro r hr
  obtain ⟨M,hM⟩ := (Metric.isBounded_range_of_tendsto _ (ha r hr)).exists_norm_le
  obtain ⟨N,hN⟩ := (Metric.isBounded_range_of_tendsto _ (hb r hr)).exists_norm_le
  filter_upwards [hbound r hr,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with d H hd hd'
  change 0 < d at hd; change d < 1 at hd'
  have s := geosum_bound d hd hd' (f:=f d) (M:=max M N) (fun k => abs_le.mpr
    ⟨by have := hM _ ⟨k,rfl⟩; rw [Real.norm_eq_abs,abs_le] at this; grind,
     by have := hN _ ⟨k,rfl⟩; rw [Real.norm_eq_abs,abs_le] at this; grind⟩)
  exact ⟨(geosum_bound d hd hd' (fun k => hM _ ⟨k,rfl⟩)).tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (H k).1 (by positivity)) s,
    s.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (H k).2 (by positivity)) (geosum_bound d hd hd' (fun k => hN _ ⟨k,rfl⟩))⟩

private theorem reconstructed (p e V Γ : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i,0<q i) (hs : ∑ i,q i=1)
    (P : Population) {H : ℝ} (hP : BoundedCohorts V H P) (hΓ : Assumption1 Γ P) (he : 0<e) (hS : ∀ i,0≤threeS p e i)
    (hm : ∀ d : ℝ, 0<d → d<1 → SalesMeasurable (threeS p e) q d P)
    (profile : ∀ i : Fin 3, let z := threeCut p e q i
      (∀ᶠ x : ℝ in 𝓝 0, Tendsto (cesaro (fun t => cutoffDemand P t (fun g => z g+x)))
        atTop (𝓝 (avgCutoffDemand P (fun g => z g+x)))) ∧
      Tendsto (fun x => avgCutoffDemand P (fun g => z g+x)) (𝓝 0) (𝓝 (avgCutoffDemand P z))) :
    ∀ i : Fin 3,       Tendsto (fun d => swExp q d (fun T j => Nhat p q P e d T j i)) (𝓝[>] 0)
        (𝓝 (avgCutoffDemand P (threeCut p e q i))) := by
  intro i
  let z := threeCut p e q
  let D (i : Fin 3) (x : ℝ) (k : ℕ) := cesaro (fun t => cutoffDemand P t (fun g => z i g+x)) (k+1)
  let L (i : Fin 3) (x : ℝ) := avgCutoffDemand P (fun g => z i g+x)
  have hL (i : Fin 3) : Tendsto (L i) (𝓝 0) (𝓝 (L i 0)) := by simpa only [L,add_zero] using (profile i).2
  have hAll : ∀ᶠ x : ℝ in 𝓝 0, ∀ i : Fin 3, Tendsto (D i x) atTop (𝓝 (L i x)) := by
    apply Filter.eventually_all.mpr; intro i
    exact (profile i).1.mono fun x hx => hx.comp (tendsto_add_atTop_nat 1)
  obtain ⟨w,hw,hwin⟩ := Metric.mem_nhds_iff.mp hAll
  let R (r : ℝ) := min r (w/2)
  have pos r (hr : 0<r) : 0<R r := lt_min hr (by positivity)
  have small r : R r < w := (min_le_right ..).trans_lt (by linarith)
  have good {x} (hx : |x|<w) := hwin (show x ∈ Metric.ball (0:ℝ) w by simpa [Metric.mem_ball,Real.dist_eq] using hx)
  have tR : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    simpa [R,min_eq_left (show (0:ℝ) ≤ w/2 by positivity)] using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).min (tendsto_const_nhds (x:=w/2))
  let E (r : ℝ) (k : ℕ) := coeffBound q i*(∑ l : Fin 3,(D l (-R r) k-D l (R r) k))+((max 0 H)*(1/q 2))/((k+1:ℕ):ℝ)
  let b (r : ℝ) := coeffBound q i*(∑ l : Fin 3,(L l (-R r)-L l (R r)))
  have el r (hr : 0<r) : Tendsto (E r) atTop (𝓝 (b r)) := by
    have hm := good (x:=-R r) (by rw [abs_neg,abs_of_pos (pos r hr)];exact small r)
    have hp := good (x:=R r) (by rw [abs_of_pos (pos r hr)];exact small r)
    have h' := (tendsto_finsetSum Finset.univ (fun l _ => (hm l).sub (hp l))).const_mul (coeffBound q i)
    simpa only [E,b,add_zero,Function.comp_def] using h'.add ((tendsto_const_div_atTop_nhds_zero_nat ((max 0 H)*(1/q 2))).comp (tendsto_add_atTop_nat 1))
  have bl : Tendsto b (𝓝[>] 0) (𝓝 0) := by
    have tN : Tendsto (fun r => -R r) (𝓝[>] 0) (𝓝 0) := by simpa using tR.neg
    simpa [b,Function.comp_def] using (tendsto_finsetSum Finset.univ (fun l _ => ((hL l).comp tN).sub ((hL l).comp tR))).const_mul (coeffBound q i)
  have di := good (x:=0) (by simpa using hw) i
  let F (d : ℝ) (k : ℕ) := ∑ j : Fin (k+1) → Fin 3,(∏ t,q (j t))*Nhat p q P e d (k+1) (extendPath j) i
  have sandwich := random_sandwich F (fun r k => D i 0 k-E r k) (fun r k => D i 0 k+E r k)
    (fun r => L i 0-b r) (fun r => L i 0+b r) (L i 0)
    (by simpa using (tendsto_const_nhds (x:=L i 0)).sub bl)
    (by simpa using (tendsto_const_nhds (x:=L i 0)).add bl)
    (fun r hr => di.sub (el r hr)) (fun r hr => di.add (el r hr)) ?_
  · simpa only [swExp,F,L,z,add_zero] using sandwich
  · intro r hr
    let c := Γ*max V p/(1-Γ)^2
    have sc : ∀ᶠ d : ℝ in 𝓝[>] 0, c*d<R r := by
      apply (tendsto_nhdsWithin_of_tendsto_nhds (continuous_const.mul continuous_id).continuousAt.tendsto).eventually_lt_const
      simpa using pos r hr
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1)),sc] with d hd hd' hc
    change 0<d at hd;change d<1 at hd'
    intro k
    have h := finite_mean p e d V Γ (R r) q hq hs P hP hΓ he hS ⟨hd,hd'⟩ (hm d hd hd') (pos r hr) hc (k+1) i
    change |F d k-D i 0 k| ≤ E r k at h
    obtain ⟨l,u⟩ := abs_le.mp h
    exact ⟨by linarith,by linarith⟩

private theorem sale_bounds {K : ℕ} (S q : Fin (K+1) → ℝ) (V pbar Γ : ℝ) (P : Population)
    {H : ℝ} (hP : BoundedCohorts V H P) (hA : Assumption1 Γ P)
    (hS : ∀ i, 0 ≤ S i ∧ S i ≤ pbar) (hanti : StrictAnti S) (hq : ∀ i, 0 < q i)
    (hs : ∑ i, q i = 1) (i : Fin (K+1)) (d r : ℝ) (hd : 0 < d) (hd' : d < 1)
    (hsmall : Γ * max V pbar / (1-Γ)^2 * d < r) (t : ℕ) (ht : 1 ≤ t) (ι : ℕ → Fin (K+1)) (hi : ι (t-1) = i) :
      cutoffDemand P t (fun g => (S i + optionValue S q g (S i))+r) ≤ sameDaySales S q d P ι t ∧
      sameDaySales S q d P ι t ≤ cutoffDemand P t (fun g => (S i + optionValue S q g (S i))-r) := by
    let z (ω : P.Ω) := S i + optionValue S q (P.pat ω) (S i)
    let C := Γ * max V pbar / (1-Γ)^2
    change C*d < r at hsmall
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    change ι m = i at hi
    let buys := {ω | P.arr ω = m+1 ∧ BuysAt S q d P ι ω (m+1)}
    have dec (ω : P.Ω) := lemma_2 S q V pbar Γ hS hanti hq hs hA.1 (P.val ω) (P.pat ω)
        (hP.2.2.2.2.2.2.1 ω) ⟨(hP.2.2.2.2.2.2.2 ω).1, hA.2 ω⟩ (P.post ω K S q d) d ⟨hd,hd'⟩
        (fun j : Fin (m+1) => ι j)
    have rule (ω : P.Ω) : (z ω+C*d ≤ P.val ω → BuysAt S q d P ι ω (m+1)) ∧
        (P.val ω < z ω-C*d → ¬ BuysAt S q d P ι ω (m+1)) := by
      simpa only [BuysAt, show expHist S (fun j : Fin (m+1) => ι j) = pathHist S ι (m+1) from rfl, Fin.val_last,hi,z,C] using dec ω
    have mf {s : Set P.Ω} (hsub : s ⊆ {ω | P.arr ω = m+1}) : P.μ s ≠ ⊤ :=
      ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hP.2.2.2.2.2.1 _ (by omega))) (measure_mono hsub)
    constructor
    · apply ENNReal.toReal_mono (mf (fun _ h => h.1)) (measure_mono ?_)
      exact fun ω h => ⟨h.1, (rule ω).1 (by have hv : z ω+r ≤ P.val ω := h.2;linarith)⟩
    · apply ENNReal.toReal_mono (mf (fun _ h => h.1)) (measure_mono ?_)
      exact fun ω h => ⟨h.1, le_of_not_gt (fun (hn : P.val ω < z ω-r) => (rule ω).2 (by linarith) h.2)⟩
private theorem immediate (p e V Γ : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i,0<q i) (hs : ∑ i,q i=1)
    (P : Population) {H : ℝ} (hP : BoundedCohorts V H P) (hΓ : Assumption1 Γ P) (he : 0<e) (hS : ∀ i,0≤threeS p e i)
    (profile : ∀ i : Fin 3, let z := threeCut p e q i
      (∀ᶠ x : ℝ in 𝓝 0, Tendsto (cesaro (fun t => cutoffDemand P t (fun g => z g+x)))
        atTop (𝓝 (avgCutoffDemand P (fun g => z g+x)))) ∧
      Tendsto (fun x => avgCutoffDemand P (fun g => z g+x)) (𝓝 0) (𝓝 (avgCutoffDemand P z))) :
    ∀ i : Fin 3, Tendsto (fun d => swExp q d (fun T j => Nagg (threeS p e) q d P T j i))
      (𝓝[>] 0) (𝓝 (avgCutoffDemand P (threeCut p e q i))) := by
  intro i
  let S := threeS p e
  have hrange (i) : 0≤S i ∧ S i≤p := ⟨hS _,by fin_cases i <;> simp [S,threeS] <;> linarith⟩
  have anti : StrictAnti S := by intro x y h;fin_cases x <;> fin_cases y <;> simp_all [S,threeS,Fin.lt_def] <;> linarith
  let z := threeCut p e q
  let D (i : Fin 3) (x : ℝ) (k : ℕ) := cesaro (fun t => cutoffDemand P t (fun g => z i g+x)) (k+1)
  let L (i : Fin 3) (x : ℝ) := avgCutoffDemand P (fun g => z i g+x)
  have hL (i : Fin 3) : Tendsto (L i) (𝓝 0) (𝓝 (L i 0)) := by simpa only [L,add_zero] using (profile i).2
  have hAll : ∀ᶠ x : ℝ in 𝓝 0, ∀ i : Fin 3, Tendsto (D i x) atTop (𝓝 (L i x)) := by
    apply Filter.eventually_all.mpr; intro i
    exact (profile i).1.mono fun x hx => hx.comp (tendsto_add_atTop_nat 1)
  obtain ⟨w,hw,hwin⟩ := Metric.mem_nhds_iff.mp hAll
  let R (r : ℝ) := min r (w/2)
  have pos r (hr : 0<r) : 0<R r := lt_min hr (by positivity)
  have small r : R r < w := (min_le_right ..).trans_lt (by linarith)
  have good {x} (hx : |x|<w) := hwin (show x ∈ Metric.ball (0:ℝ) w by simpa [Metric.mem_ball,Real.dist_eq] using hx)
  have tR : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    simpa [R,min_eq_left (show (0:ℝ) ≤ w/2 by positivity)] using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).min (tendsto_const_nhds (x:=w/2))
  let F (d : ℝ) (k : ℕ) := ∑ j : Fin (k+1) → Fin 3,(∏ t,q (j t))*Nagg S q d P (k+1) (extendPath j) i
  have sandwich := random_sandwich F (fun r => D i (R r)) (fun r => D i (-R r))
    (fun r => L i (R r)) (fun r => L i (-R r)) (L i 0)
    ((hL i).comp tR) ((hL i).comp (by simpa using tR.neg))
    (fun r hr => good (x:=R r) (by rw [abs_of_pos (pos r hr)];exact small r) i)
    (fun r hr => good (x:=-R r) (by rw [abs_neg,abs_of_pos (pos r hr)];exact small r) i) ?_
  · simpa only [swExp,F,L,z,add_zero,S] using sandwich
  · intro r hr
    let c := Γ*max V p/(1-Γ)^2
    have sc : ∀ᶠ d : ℝ in 𝓝[>] 0, c*d<R r := by
      apply (tendsto_nhdsWithin_of_tendsto_nhds (continuous_const.mul continuous_id).continuousAt.tendsto).eventually_lt_const
      simpa using pos r hr
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1)),sc] with d hd hd' hc
    change 0<d at hd;change d<1 at hd'
    intro k
    have ord {a b : ℕ → (ℕ → Fin 3) → ℝ} (hab : ∀ t ∈ Finset.Icc 1 (k+1), ∀ j, j (t-1) = i → a t j ≤ b t j) :
        (∑ j : Fin (k+1) → Fin 3, (∏ l, q (j l)) * agg q (fun t => a t (extendPath j)) (extendPath j) (k+1) i) ≤
        ∑ j : Fin (k+1) → Fin 3, (∏ l, q (j l)) * agg q (fun t => b t (extendPath j)) (extendPath j) (k+1) i := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => (hq _).le)
      unfold agg
      apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (mul_nonneg (hq i).le (Nat.cast_nonneg _)))
      apply Finset.sum_le_sum
      intro t ht
      split_ifs with hh
      · simpa using hab t ht _ hh
      · simp
    dsimp only [D,F,Nagg]
    rw [← expected_price_normalized_average q hs i (hq i).ne' (fun t => cutoffDemand P t (fun g => z i g+R r)),
        ← expected_price_normalized_average q hs i (hq i).ne' (fun t => cutoffDemand P t (fun g => z i g+ -R r))]
    constructor
    · apply ord (a:=fun t _ => cutoffDemand P t (fun g => z i g+R r)) (b:=fun t j => sameDaySales S q d P j t)
      intro t ht j hj; simpa only [z,threeCut,S,sub_eq_add_neg] using (sale_bounds S q V p Γ P hP hΓ hrange anti hq hs i d (R r) hd hd' hc t (Finset.mem_Icc.mp ht).1 j hj).1
    · apply ord (b:=fun t _ => cutoffDemand P t (fun g => z i g+ -R r)) (a:=fun t j => sameDaySales S q d P j t)
      intro t ht j hj; simpa only [z,threeCut,S,sub_eq_add_neg] using (sale_bounds S q V p Γ P hP hΓ hrange anti hq hs i d (R r) hd hd' hc t (Finset.mem_Icc.mp ht).1 j hj).2

theorem solution (V Γ H d0 ρ ϵ0 pstar γ : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i, 0 < q i)
    (hqsum : ∑ i, q i = 1) (hp : 0 < pstar) (P : Population)
    (hP : IsWeightedCohort V Γ H d0 ρ ϵ0 pstar γ P)
    (hmeas : ∀ ϵ δ : ℝ, 0 < ϵ → (∀ i, 0 ≤ threeS pstar ϵ i) → 0 < δ → δ < 1 →
      SalesMeasurable (threeS pstar ϵ) q δ P) :
    ∃ ϵbar > (0 : ℝ), ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵbar → ∀ i : Fin 3,
      Tendsto (fun δ => |swExp q δ (fun T ι => Nhat pstar q P ϵ δ T ι i) -
          swExp q δ (fun T ι => Nagg (threeS pstar ϵ) q δ P T ι i)|) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ha,hv,hb,harr,val,pat,hg0,hg,hΓ,hH,_,_,_,mass,_,lim,hd,_,_⟩ := hP
  have model : BoundedCohorts V H P := ⟨ha,hv,by
      have eq : P.pat = (fun _ => γ) := funext pat
      rw [eq];exact measurable_const, hb,harr,mass,val,fun ω => pat ω ▸ ⟨hg0,(hg.trans hΓ).le⟩⟩
  refine ⟨pstar/2,by positivity,?_⟩
  intro e he hep i
  have hS (l) : 0≤threeS pstar e l := by fin_cases l <;> simp [threeS] <;> linarith
  let z := threeCut pstar e q
  have cs (l x t) : cutoffDemand P t (fun g => z l g+x) = staticDemand P t (z l γ+x) := by
    unfold cutoffDemand staticDemand
    congr 2;ext ω; simp [pat]
  have av (l x) : avgCutoffDemand P (fun g => z l g+x) = avgDemand P (z l γ+x) := by simp [avgCutoffDemand,avgDemand,cs]
  have prof (l : Fin 3) : (∀ᶠ x : ℝ in 𝓝 0, Tendsto (cesaro (fun t => cutoffDemand P t (fun g => z l g+x)))
      atTop (𝓝 (avgCutoffDemand P (fun g => z l g+x)))) ∧
      Tendsto (fun x => avgCutoffDemand P (fun g => z l g+x)) (𝓝 0) (𝓝 (avgCutoffDemand P (z l))) := by
    constructor
    · apply Filter.Eventually.of_forall;intro x
      obtain ⟨L,hL⟩ := lim (z l γ+x)
      simp only [cs,av,avgDemand,hL.limUnder_eq];exact hL
    · have eq : avgCutoffDemand P (z l) = avgDemand P (z l γ) := by simpa using av l 0
      simp only [av,eq]
      simpa [Function.comp_def] using (hd.continuous.tendsto (z l γ+0)).comp ((tendsto_const_nhds (x:=z l γ)).add (tendsto_id (x:=𝓝 (0:ℝ))))
  have ga : Assumption1 Γ P := ⟨hΓ,fun ω => pat ω ▸ hg⟩
  have a := reconstructed pstar e V Γ q hq hqsum P model ga he hS (hmeas e · he hS) prof i
  have b := immediate pstar e V Γ q hq hqsum P model ga he hS prof i
  simpa using (a.sub b).abs
