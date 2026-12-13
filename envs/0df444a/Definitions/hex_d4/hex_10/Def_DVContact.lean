-- Prove2me | Definitions.hex_d4.hex_10.Def_DVContact
-- name    : DVContact
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T03:10:58.14853+00:00
-- url     : https://prove2.me/theorems/d410a576-2900-5973-bfe7-833dfb82afbd
-- title:
--   Trial budget for a common channel construction
-- statement:
--   The regular and irregular parts of the mask distribution share one budget. Combining the row, tilt, completion and query estimates bounds the entropy deficit of a trial uniformly over the allowed inputs.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include CapacityGap.CatalogueWideBudget, CapacityGap.CatalogueWideIrregular, CapacityGap.NonadditiveMeanCoreTrial, CapacityGap.SMFiniteCompletion.

import Definitions.hex_01.hex_a5.Def_DVRows
import Definitions.hex_ce.hex_8f.Def_DVScore
import Definitions.hex_c2.hex_7a.Def_ECBase03
import Mathlib.Analysis.SpecialFunctions.Log.Base

section

/- CapacityGap.CatalogueWideBudget -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

variable {p m : ℕ} [Fact p.Prime]

/-- The list size and discarded irregular blocks each cost at most one
thousandth of a bit per coordinate. -/
theorem wide_row_losses (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L)
    (width : 2*sharpHalfWidth p ≤ m) :
    (Real.logb 2 (1+(m:ℝ)*Real.logb 2 p)+Real.logb 2 (NonadditiveList.weightedWordCutoff p)+Real.logb 2 p)/m ≤ 0.001 ∧
    (200/Real.sqrt m+10^6/((15/Q.L)*m))*Real.logb 2 p ≤ 0.001 := by
  let L := Q.L
  let M : ℝ := m
  let root := Real.sqrt M
  have lp : 0 < L := by dsimp [L]; linarith only [big]
  have L1 : 1 ≤ L := by dsimp [L]; linarith only [big]
  have bigp := Q.L_eq ▸ big
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have pp1 : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have sz : (p:ℝ)*L^18 ≤ M := by simpa only [L,Q.L_eq,M] using! (wide_width_scale bigp width).1
  have Lp : L ≤ (p:ℝ) := by dsimp only [L]; rw [Q.L_eq]; linarith only [Real.log_le_sub_one_of_pos pp]
  have sq : root^2=M := Real.sq_sqrt (Nat.cast_nonneg m)
  have root4 : L^4 ≤ root := by
    apply Real.le_sqrt_of_sq_le
    rw [←pow_mul]
    exact ((pow_le_pow_right₀ L1 (by decide : 4*2 ≤ 18)).trans
      (le_mul_of_one_le_left (pow_nonneg lp.le _) pp1)).trans sz
  have rL : L ≤ root := ((pow_one L).symm.le.trans (pow_le_pow_right₀ L1 (by decide : 1≤4))).trans root4
  have rp : 0 < root := lp.trans_le rL
  have mp : 0 < M := (pow_pos rp 2).trans_eq sq
  have rr : root ≤ M := by nlinarith only [sq,mul_nonneg rp.le (show 0≤root-1 by linarith)]
  have list := NonadditiveList.weighted_log_cutoff p bigp
  have count : Real.log (NonadditiveList.weightedWordCutoff p:ℝ) ≤ 300*p := by
    rw [Real.logb,div_le_iff₀ (Real.log_pos one_lt_two)] at list
    exact list.trans (mul_le_of_le_one_right (by positivity) (by linarith only [Real.log_two_lt_d9]))
  have l2 := Real.log_pos one_lt_two
  have l2lo : 0.69 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have bigL : 336 ≤ L := big
  have power : 10^8 ≤ L^4 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤336) bigL 4]
  have large : 10^8 ≤ root := power.trans root4
  have pScaled : 10^8*(p:ℝ) ≤ M := by
    apply le_trans _ sz
    nlinarith only [mul_le_mul_of_nonneg_left (power.trans (pow_le_pow_right₀ L1 (by decide : 4 ≤ 18))) pp.le]
  have logAlphabet : Real.logb 2 (p:ℝ) ≤ 2*L := by
    rw [Real.logb,←Q.L_eq,div_le_iff₀ l2]
    nlinarith only [mul_nonneg lp.le (show 0≤2*Real.log 2-1 by linarith only [l2lo])]
  constructor
  · have ins : 1+M*Real.logb 2 p ≤ 3*M^2 := by
      have a := mul_le_mul_of_nonneg_left logAlphabet mp.le
      have b := mul_le_mul_of_nonneg_left (rL.trans rr) mp.le
      nlinarith only [a,b,one_le_pow₀ (L1.trans (rL.trans rr)) (n:=2)]
    have lg := Real.log_le_log (show 0<1+M*Real.logb 2 p by
      rw [Real.logb,←Q.L_eq]; positivity) ins
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at lg
    have ln := Real.log_le_sub_one_of_pos rp
    change Real.log (Real.sqrt M) ≤ root-1 at ln
    rw [Real.log_sqrt mp.le] at ln
    have comparison : Real.log (1+M*Real.logb 2 p) ≤ 4*root := by
      norm_num only [Nat.cast_ofNat] at lg
      linarith only [lg,ln,Real.log_le_sub_one_of_pos (by norm_num : 0<(3:ℝ))]
    have space : 10^8*root ≤ M := by nlinarith only [mul_le_mul_of_nonneg_right large rp.le,sq]
    have allowed : 0.00069*M ≤ 0.001*Real.log 2*M :=
      mul_le_mul_of_nonneg_right (by linarith only [l2lo]) mp.le
    rw [div_le_iff₀ mp]
    apply (mul_le_mul_iff_of_pos_right l2).mp
    simp only [Real.logb,add_mul,div_mul_cancel₀ _ l2.ne']
    change Real.log (1+M*Real.logb 2 p)+Real.log (NonadditiveList.weightedWordCutoff p:ℝ)+Real.log p ≤ _
    rw [←Q.L_eq]
    linarith only [comparison,count,Lp,pScaled,space,allowed]
  · let u := 200/root+10^6/((15/L)*M)
    have u0 : 0≤u := by dsimp [u]; positivity
    have scale : 1000000*L ≤ root := by
      apply le_trans _ root4
      have factor := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤336) bigL 3
      have factor' : 1000000 ≤ L^3 := by linarith only [factor]
      nlinarith only [mul_le_mul_of_nonneg_right factor' lp.le]
    have uBound : u ≤ 201/root := by
      have num : (10^6:ℝ)*L/15 ≤ root := by linarith only [scale,lp]
      have cost : ((10^6:ℝ)*L/15)/M ≤ 1/root := by
        rw [div_le_div_iff₀ mp rp,one_mul]
        nlinarith only [mul_le_mul_of_nonneg_right num rp.le,sq]
      dsimp only [u]
      rw [show (10^6:ℝ)/((15/L)*M) = (10^6*L/15)/M by field_simp]
      linarith only [cost,show (200:ℝ)/root+1/root=201/root by ring]
    change u*Real.logb 2 p ≤ 0.001
    refine (mul_le_mul_of_nonneg_left logAlphabet u0).trans
      ((mul_le_mul_of_nonneg_right uBound (by positivity : 0≤2*L)).trans ?_)
    rw [div_mul_eq_mul_div,div_le_iff₀ rp]
    linarith only [scale,lp]

end Nonadditivity.DeterministicCatalogue

end
end

section

/- CapacityGap.CatalogueWideIrregular -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open LocalChart PhysicalSprinkling MaskDerivative Finset SchurRectangle MaskCounts
open scoped Classical Matrix
private abbrev Mask (m : ℕ) := Fin m → Bool

private def irregularMask {m : ℕ} (C : Mask m → Finset (Fin m)) (t : ℝ) (b c : Mask m) : ℝ :=
  let a := RegularMasks.color (bits (C b)) c
  if 0.47*(m:ℝ) ≤ (positions a 2).card ∧ ((positions a 1).card:ℝ) ≤ 0.501*t*m then 0 else 1

private theorem local_irregular {m : ℕ} (hm : 0 < m) (C : Mask m → Finset (Fin m))
    (inc : ∀ b, sites b ⊆ C b) {l t : ℝ} (hl : l ∈ Set.Icc (1/2) 0.5001)
    (ht : 0 < t) (small : t ≤ 0.045) (cost : mean (NonadditiveMeanCore.added C) l ≤ Real.sqrt m) :
    RegularMasks.joint l t (irregularMask C t) ≤ 200/Real.sqrt m+10^6/(t*m) := by
  let M : ℝ := m
  have mp : 0 < M := Nat.cast_pos.mpr hm
  let q := (1-l)*(1-t)
  let u := (1-l)*t
  have hl' : l ∈ Set.Icc 0 1 := ⟨by linarith only [hl.1], by linarith only [hl.2]⟩
  have ht' : t ∈ Set.Icc 0 1 := ⟨ht.le,by linarith only [small]⟩
  have qpos : q ∈ Set.Icc 0 1 := ⟨mul_nonneg (sub_nonneg.mpr hl'.2) (sub_nonneg.mpr ht'.2),
    mul_le_one₀ (by linarith only [hl'.1]) (sub_nonneg.mpr ht'.2) (by linarith only [ht'.1])⟩
  have upos : u ∈ Set.Icc 0 1 := ⟨mul_nonneg (sub_nonneg.mpr hl'.2) ht.le,
    mul_le_one₀ (by linarith only [hl'.1]) ht.le ht'.2⟩
  have qroom : 0.477 ≤ q := by
    dsimp [q]
    have := mul_le_mul (show 0.4999 ≤ 1-l by linarith only [hl.2])
      (show 0.955 ≤ 1-t by linarith only [small]) (by norm_num) (by linarith only [hl.2])
    linarith only [this]
  have uroom : u ≤ 0.5*t := mul_le_mul_of_nonneg_right (by linarith only [hl.1]) ht.le
  let Q (b : Mask m) : ℝ := if 0.002*M ≤ |count b-M*q| then 1 else 0
  let U (b : Mask m) : ℝ := if 0.001*t*M ≤ |count b-M*u| then 1 else 0
  let D (b : Mask m) := NonadditiveMeanCore.added C b/(0.005*M)
  have markov (b : Mask m) : 0 ≤ D b := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have point (b c : Mask m) : irregularMask C t b c ≤
      Q (RegularMasks.query b c)+U (RegularMasks.added b c)+D b := by
    have qn : 0 ≤ Q (RegularMasks.query b c) := by dsimp [Q]; split <;> norm_num
    have un : 0 ≤ U (RegularMasks.added b c) := by dsimp [U]; split <;> norm_num
    have one : irregularMask C t b c ≤ 1 := by dsimp [irregularMask]; split <;> norm_num
    by_cases qr : 0.002*M ≤ |count (RegularMasks.query b c)-M*q|
    · rw [show Q (RegularMasks.query b c)=1 by simp [Q,qr]]
      linarith only [one,un,markov b]
    by_cases ur : 0.001*t*M ≤ |count (RegularMasks.added b c)-M*u|
    · rw [show U (RegularMasks.added b c)=1 by simp [U,ur]]
      linarith only [one,qn,markov b]
    by_cases completion : 0.005*M ≤ NonadditiveMeanCore.added C b
    · have dge : 1 ≤ D b := (one_le_div (by positivity : 0 < 0.005*M)).mpr completion
      linarith only [one,qn,un,dge]
    have actual := RegularMasks.counts b c (C b) (inc b)
    have low : 0.47*M ≤ count (RegularMasks.query (bits (C b)) c) := by
      have after : count (RegularMasks.query b c)-NonadditiveMeanCore.added C b ≤
        count (RegularMasks.query (bits (C b)) c) := actual.1
      linarith only [after,(abs_lt.mp (lt_of_not_ge qr)).1,
        lt_of_not_ge completion,mul_le_mul_of_nonneg_left qroom mp.le]
    have high : count (RegularMasks.added (bits (C b)) c) ≤ 0.501*t*M := by
      linarith only [actual.2,(abs_lt.mp (lt_of_not_ge ur)).2,mul_le_mul_of_nonneg_left uroom mp.le]
    have good : irregularMask C t b c = 0 := by
      apply if_pos
      rw [RegularMasks.positions_query,RegularMasks.positions_added]
      exact ⟨by simpa only [count_eq_card,sites] using! low, by simpa only [count_eq_card,sites] using high⟩
    rw [good]
    linarith only [qn,un,markov b]
  have tailQ : mean Q q ≤ 62500/M := by
    have raw := MaskCounts.tail (m:=m) qpos (show 0 < 0.002*M by positivity)
    change (0.002*M)^2*mean Q q ≤ M*q*(1-q) at raw
    have variance : M*q*(1-q) ≤ M/4 := by nlinarith only [mul_nonneg mp.le (sq_nonneg (q-0.5))]
    calc
      _ ≤ (M/4)/(0.002*M)^2 := (le_div_iff₀ (by positivity)).mpr (by linarith only [raw,variance])
      _ = _ := by field_simp; ring
  have tailU : mean U u ≤ 500000/(t*M) := by
    have raw := MaskCounts.tail (m:=m) upos (show 0 < 0.001*t*M by positivity)
    change (0.001*t*M)^2*mean U u ≤ M*u*(1-u) at raw
    have variance : M*u*(1-u) ≤ M*(0.5*t) :=
      (mul_le_of_le_one_right (mul_nonneg mp.le upos.1) (by linarith only [upos.1])).trans
        (mul_le_mul_of_nonneg_left uroom mp.le)
    calc
      _ ≤ (M*(0.5*t))/(0.001*t*M)^2 := (le_div_iff₀ (by positivity)).mpr (by linarith only [raw,variance])
      _ = _ := by field_simp; ring
  have completion : mean D l ≤ 200/Real.sqrt m := by
    have repr : mean D l = mean (NonadditiveMeanCore.added C) l/(0.005*M) := by
      simp only [D,mean,mul_div_assoc,Finset.sum_div]
    rw [repr]
    apply (div_le_div_of_nonneg_right cost (by positivity)).trans_eq
    field_simp [mp.ne',(Real.sqrt_pos.mpr mp).ne']
    nlinarith only [Real.sq_sqrt mp.le]
  have summ := MemoryBudget.mean_le hl' fun b => MemoryBudget.mean_le ht' (point b)
  change RegularMasks.joint l t (irregularMask C t) ≤
    RegularMasks.joint l t (fun b c => Q (RegularMasks.query b c)+U (RegularMasks.added b c)+D b) at summ
  rw [IntegratedRecovery.joint_add,IntegratedRecovery.joint_add] at summ
  have cq : RegularMasks.joint l t (fun b c => Q (RegularMasks.query b c)) = mean Q q :=
    RegularMasks.query_law Q l t
  have cu : RegularMasks.joint l t (fun b c => U (RegularMasks.added b c)) = mean U u :=
    RegularMasks.added_law U l t
  have cd : RegularMasks.joint l t (fun b (_ : Mask m) => D b) = mean D l := by
    simp only [RegularMasks.joint,mean,← sum_mul,MaskCounts.normalized,one_mul]
  rw [cq,cu,cd] at summ
  have combine : 62500/M+500000/(t*M) ≤ 10^6/(t*M) := by
    field_simp [mp.ne',ht.ne']
    nlinarith only [small,mp.le, mul_le_mul_of_nonneg_right small mp.le]
  linarith only [summ,tailQ,tailU,completion,combine]

/-- Chebyshev for the two exact first-stage marginals and Markov for the
completion count, averaged over an arbitrary heterogeneous block sequence. -/
theorem wide_irregular_fraction {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
    (hm : 0<m) (hn : 0<n) (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L)
    (cost : ∀ j, mean (NonadditiveMeanCore.added (A j).C) Q.l ≤ Real.sqrt m) :
    let t := 15/Q.L
    RegularMasks.joint Q.l t (fun b c => ((currentRegularBlocks A t b c)ᶜ.card:ℝ))/(n:ℝ) ≤
      200/Real.sqrt m+10^6/(t*m) := by
  intro t
  have lp : 0<Q.L := by linarith only [big]
  have tp : 0<t := div_pos (by norm_num) lp
  have ts : t≤0.045 := (div_le_iff₀ lp).mpr (by linarith only [big])
  have prm := QualitativeParameters.wide_channel_parameters Q big
  let bad j := irregularMask (A j).C t
  let total := fun b c => ∑ j : Fin n, bad j (sectionMask b j) (sectionMask c j)
  have count (b c : Mask (n*m)) : (↑(currentRegularBlocks A t b c)ᶜ.card : ℝ) = total b c := by
    rw [show ((currentRegularBlocks A t b c)ᶜ.card:ℝ) =
      ∑ j, if j∈(currentRegularBlocks A t b c)ᶜ then (1:ℝ) else 0 from by
        rw [sum_boole,filter_mem_eq_inter,univ_inter]]
    apply sum_congr rfl
    intro j _
    simp only [bad,irregularMask,currentRegularBlocks,mem_compl,mem_filter,mem_univ,true_and,ite_not]
    rfl
  have commute {k : ℕ} (v : ℝ) (g : Fin n → Mask k → ℝ) :
      mean (fun b => ∑ j, g j b) v = ∑ j, mean (g j) v := by
    simp only [mean,mul_sum]; rw [sum_comm]
  have sumLaw : RegularMasks.joint Q.l t total = ∑ j, RegularMasks.joint Q.l t (bad j) := by
    dsimp only [RegularMasks.joint,total]
    simp_rw [commute]
    apply sum_congr rfl
    intro j _
    exact BlockAveraging.joint_marginal (bad j) j Q.l t
  simp_rw [count]
  rw [sumLaw,div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ)<n)]
  calc
    _ ≤ ∑ _ : Fin n, (200/Real.sqrt m+10^6/(t*m)) := sum_le_sum fun j _ =>
      local_irregular hm (A j).C (A j).contains ⟨prm.1,prm.2.1⟩ tp ts (cost j)
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end Nonadditivity.DeterministicEntropy.Physical

end
end

section

/- CapacityGap.NonadditiveMeanCoreTrial -/
noncomputable section
namespace Nonadditivity.NonadditiveMeanCore
open Finset MaskDerivative MaskCounts PhysicalSprinkling SprinkledMask QueryAccounting
open scoped Classical
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool

private theorem mean_sub (f g : Mask → ℝ) (l : ℝ) :
    mean (fun b => f b - g b) l = mean f l - mean g l := by
  simp only [mean, mul_sub, sum_sub_distrib]

/-- The completed mask has its original mean size plus the expected cost. -/
theorem mean_card (C : Mask → Finset (Fin m)) (inc : ∀ b, sites b ⊆ C b) (l : ℝ) :
    mean (fun b => ((C b).card : ℝ)) l = m*l + mean (added C) l := by
  have eq (b : Mask) : ((C b).card : ℝ) = count b + added C b := by
    rw [count_eq_card]
    change ((C b).card : ℝ) = ((sites b).card : ℝ) + (((C b).card-(sites b).card : ℕ) : ℝ)
    rw [Nat.cast_sub (card_le_card (inc b))]
    ring
  rw [show (fun b => ((C b).card : ℝ)) = (fun b => count b + added C b) from funext eq]
  simp only [mean, mul_add, sum_add_distrib]
  rw [← first l]
  rfl

private theorem point_cost (P : System p m d) (ρ : Entropy.DensityMatrix d)
    (C : Mask → Finset (Fin m)) (inc : ∀ b, sites b ⊆ C b) (b c : Mask) :
    let e := deficit P ρ (joinMask (bits (C b)) c) - deficit P ρ (joinMask b c)
    0 ≤ e ∧ e ≤ added C b * Real.log p := by
  -- Specialize the one-mask entropy estimate to a rule supported only at b.
  let atMask (a : Mask) := if a = b then C b else sites a
  have sub (a : Mask) : sites a ⊆ atMask a := by
    by_cases h : a=b
    · subst a; simpa only [atMask, if_true] using! inc b
    · simp [atMask, h]
  have bound (a : Mask) : (atMask a).card-(sites a).card ≤ (C b).card-(sites b).card := by
    by_cases h : a=b
    · subst a; simp [atMask]
    · simp [atMask, h]
  simpa only [atMask, if_true, added, Collision.trueSites, sites] using!
    PhysicalSprinkling.cost P ρ atMask sub _ bound b c

/-- The discrepancy in the two sprinkled expectations is at most the
one-use alphabet cost times the expected number of completion sites. -/
theorem coupling_mean (P : System p m d) (ρ : Entropy.DensityMatrix d)
    (C : Mask → Finset (Fin m)) (inc : ∀ b, sites b ⊆ C b)
    (l s : ℝ) (hl : l ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
    let f := deficit P ρ
    let gap := sprinkled f (fun b => bits (C b)) l s - mean f (l+(1-l)*s)
    0 ≤ gap ∧ gap ≤ mean (added C) l * Real.log p := by
  intro f gap
  let diff (b c : Mask) := f (joinMask (bits (C b)) c) - f (joinMask b c)
  have eq : gap = mean (fun b => mean (diff b) s) l := by
    dsimp only [gap, sprinkled, diff]
    rw [← mean_union]
    simp only [mean_sub]
    rfl
  have inner (b : Mask) : 0 ≤ mean (diff b) s ∧ mean (diff b) s ≤ Real.log p * added C b := by
    constructor
    · rw [← TrialBounds.mean_const (N := m) s 0]
      exact mean_mono hs fun c => (point_cost P ρ C inc b c).1
    · rw [← TrialBounds.mean_const (N := m) s (Real.log p * added C b)]
      exact mean_mono hs fun c => ((point_cost P ρ C inc b c).2).trans_eq (mul_comm _ _)
  rw [eq, mul_comm (mean _ _), ← TrialBounds.mean_scale]
  constructor
  · rw [← TrialBounds.mean_const (N := m) l 0]
    exact mean_mono hl fun b => (inner b).1
  · exact mean_mono hl fun b => (inner b).2

theorem core_bound_mean (l θ L D δ : ℝ) (hl : l ∈ Set.Icc 0 1) (hL : 0 ≤ L)
    (C : Mask → Finset (Fin m)) (r : ℝ) (inc : ∀ b, sites b ⊆ C b)
    (cost : mean (added C) l ≤ r) (S f : Mask → ℝ)
    (balance : ∀ b, 2*S b ≤ ((C b).card : ℝ)*L - 2*f b)
    (contact : (m : ℝ)*(l*θ-D/2-δ) ≤ mean f l) :
    mean (fun b => 2*S b) l ≤ (m : ℝ)*(l*(L-2*θ)+D+2*δ)+r*L := by
  have avg := mean_mono hl fun b => (balance b).trans_eq
    (show (C b).card*L-2*f b = L*(C b).card-2*f b by ring)
  rw [mean_sub, TrialBounds.mean_scale, TrialBounds.mean_scale, mean_card C inc l] at avg
  simp only [TrialBounds.mean_scale] at avg ⊢
  nlinarith only [avg, contact, mul_le_mul_of_nonneg_left cost hL]

theorem mass_lower_mean (C : Mask → Finset (Fin m)) (r l t : ℝ) (inc : ∀ b, sites b ⊆ C b)
    (cost : mean (added C) l ≤ r) (ht : t ≤ 1) :
    (1-t)*((m : ℝ)*(1-l)-r) ≤ average C l t (fun _ _ _ => 1) := by
  rw [thinning C l t (fun _ _ => 1)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht)
  have eq (b : Mask) : (∑ i, if i∈C b then 0 else (1:ℝ)) = (m:ℝ)-(C b).card := by
    have c := Finset.card_add_card_compl (C b)
    simp only [Fintype.card_fin] at c
    calc
      _ = ∑ i, if i∈(C b)ᶜ then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i∈C b <;> simp [hi]
      _ = ((C b)ᶜ.card : ℝ) := by rw [sum_boole, filter_mem_eq_inter, univ_inter]
      _ = _ := by exact sub_eq_of_eq_add (by exact_mod_cast c.symm.trans (Nat.add_comm _ _)) |>.symm
  simp_rw [eq]
  rw [mean_sub, TrialBounds.mean_const, mean_card C inc l]
  linarith

end Nonadditivity.NonadditiveMeanCore

end
end

section

/- CapacityGap.SMFiniteCompletion -/
noncomputable section
namespace Nonadditivity.SMFiniteCompletion
open Entropy PhysicalSprinkling NonadditiveMeanCore QueryAccounting SprinkledMask MaskDerivative
open scoped Classical Matrix

/-- The retained entropy in (S14), expressed by the exact core identity
2 S(β) = |C| log p − 2 f(C). All displayed rates are in bits per site. -/
theorem retained_entropy {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p N d) (ρ : DensityMatrix d)
    (C : (Fin N → Bool) → Finset (Fin N)) (inc : ∀ b, sites b ⊆ C b)
    {l k u c ε : ℝ} (hN : 0 < N) (hl : l ∈ Set.Icc 0 1) (hk : 0 < k)
    (overhead : 0 ≤ ε) (cost : mean (added C) l ≤ N*c) :
    let f := deficit P ρ
    let δ := l*Real.logb 2 ((p:ℝ)/k) - Real.logb 2 (1+((p:ℝ)-1)*u^2)/2
      + ε - mean f l / (N*Real.log 2)
    TrialBounds.memory C f (Real.log p) l / Real.log 2 ≤
      l*Real.logb 2 (k^2/(p:ℝ)) + Real.logb 2 (1+((p:ℝ)-1)*u^2)
        + c*Real.logb 2 p + 2*δ := by
  intro f δ
  let L := Real.log (p:ℝ)
  let S := fun b => ((C b).card*L - 2*f (bits (C b)))/2
  have size : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have ln2 := Real.log_pos one_lt_two
  have sat : (N:ℝ)*(l*Real.log ((p:ℝ)/k) - Real.log (1+((p:ℝ)-1)*u^2)/2
      - δ*Real.log 2) ≤ mean f l := by
    dsimp only [δ, Real.logb]
    field_simp
    nlinarith only [mul_nonneg size.le (mul_nonneg overhead ln2.le)]
  have budget := core_bound_mean l (Real.log ((p:ℝ)/k)) L
    (Real.log (1+((p:ℝ)-1)*u^2)) (δ*Real.log 2) hl (Real.log_natCast_nonneg p)
    C (N*c) inc cost S f (fun b => by
      have mono := (MaskLipschitz.nested P.U P.W P.card P.orth P.conj ρ _ _ (inc b)).1
      change 0 ≤ (state P ρ (bits (sites b))).vonNeumann - (state P ρ (bits (C b))).vonNeumann at mono
      rw [bits_sites] at mono
      dsimp only [S, f, deficit]
      linarith only [mono]) sat
  simp_rw [show ∀ b, 2*S b = (C b).card*L-2*f (bits (C b)) by intro b; dsimp [S]; ring] at budget
  have scaled := div_le_div_of_nonneg_right budget size.le
  have logRatio : L-2*Real.log ((p:ℝ)/k) = Real.log (k^2/(p:ℝ)) := by
    rw [Real.log_div hp.ne' hk.ne', Real.log_div (pow_pos hk 2).ne' hp.ne', Real.log_pow]
    dsimp only [L]
    ring
  rw [logRatio] at scaled
  apply (div_le_iff₀ ln2).mpr
  change _ / (N:ℝ) ≤ _
  convert! scaled using 1
  dsimp only [L, Real.logb]
  field_simp
  ring

/-- The finite gain and query divergence bounds for the actual output of a fixed input on N coordinates.
The parameter c bounds the expected added fraction (1/√m in the SM).
The query average divides by the mean number of eligible sites. -/
theorem enlarged_mask {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p N d) (ρ : DensityMatrix d)
    (C : (Fin N → Bool) → Finset (Fin N)) (inc : ∀ b, sites b ⊆ C b)
    {l t c : ℝ} (hN : 0 < N) (hl : 0 < l) (hl' : l < 1)
    (ht : 0 < t) (ht' : 2*t ≤ 1) (cost : mean (added C) l ≤ N*c)
    (hasQuery : 0 < average C l t (fun _ _ _ => 1)) :
    let h := fun s => mean (deficit P ρ) s / (N * Real.log 2)
    let A := sprinkled (deficit P ρ) (fun b => bits (C b)) l
    let mask := fun b u => joinMask (bits (C b)) u
    let D := fun b u i => Affinity.relativeEntropy
      (state P ρ (Function.update (mask b u) i true)) (state P ρ (mask b u))
    let meanD := average C l t D / average C l t (fun _ _ _ => 1) / Real.log 2
    let θ := (1-l)*t
    θ * deriv h l - c*Real.logb 2 p ≤ (A t-A 0)/(N*Real.log 2) ∧
      (θ-t*c)*meanD ≤ h (l+2*θ)-h (l+θ)+c*Real.logb 2 p := by
  intro h A mask D meanD θ
  let f := deficit P ρ
  let profile := mean f
  let mass := average C l t (fun _ _ _ => 1)
  have scale : 0 < (N:ℝ)*Real.log 2 := mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos one_lt_two)
  have time : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.le,by linarith⟩
  have density : l ∈ Set.Icc (0:ℝ) 1 := ⟨hl.le,hl'.le⟩
  have hθ : 0 < θ := mul_pos (sub_pos.mpr hl') ht
  have cv := MaskConvexity.deficit_convex P.U P.W P.card P.orth P.conj P.mul ρ
  have upperDensity : l + θ ≤ 1 := by
    dsimp [θ]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl'.le) (sub_nonneg.mpr time.2)]
  have tangent := cv.deriv_le_slope density (y := l+θ)
    ⟨by linarith,upperDensity⟩ (by linarith) (mean_hasDerivAt f l).differentiableAt
  change deriv profile l ≤ slope profile l (l+θ) at tangent
  rw [slope_def_field,add_sub_cancel_left,le_div_iff₀ hθ] at tangent
  have compare (s : ℝ) (hs : s ∈ Set.Icc 0 1) :
      0 ≤ A s-profile (l+(1-l)*s) ∧ A s-profile (l+(1-l)*s) ≤ (N*c)*Real.log p := by
    have hcs := coupling_mean P ρ C inc l s density hs
    exact ⟨hcs.1, hcs.2.trans (mul_le_mul_of_nonneg_right cost (Real.log_natCast_nonneg p))⟩
  have atZero := (compare 0 ⟨le_rfl,zero_le_one⟩).2
  have atOne : 0 ≤ A t-profile (l+θ) := (compare t time).1
  have atTwo := (compare (2*t) ⟨by linarith, ht'⟩).2
  rw [show (1-l)*(2*t)=2*θ by dsimp [θ]; ring] at atTwo
  simp only [mul_zero,add_zero] at atZero
  have normalizedSlope : deriv h l = deriv profile l / (N*Real.log 2) :=
    (((mean_hasDerivAt f l).differentiableAt.hasDerivAt).div_const _).deriv
  constructor
  · rw [normalizedSlope, Real.logb, le_div_iff₀ scale]
    field_simp
    nlinarith only [atZero,atOne,tangent]
  have completedConvex := SprinkledMask.convex f (fun b => bits (C b)) l density
    (MaskConvexity.deficit_supermodular P.U P.W P.card P.orth P.conj P.mul ρ)
  have second := completedConvex.deriv_le_slope time (y := 2*t) ⟨by linarith,ht'⟩
    (by linarith) (EnlargedContact.derivative f _ l t).differentiableAt
  change deriv A t ≤ slope A t (2*t) at second
  rw [slope_def_field,show 2*t-t=t by ring,le_div_iff₀ ht] at second
  have nonneg : 0 ≤ average C l t D := by
    suffices 0 ≤ average C l t D / (N:ℝ) by
      simpa using! (le_div_iff₀ (Nat.cast_pos.mpr hN : (0:ℝ)<N)).mp this
    rw [← QueryLaw.sum]
    apply Finset.sum_nonneg
    intro a _
    have off : mask a.1 a.2.1 a.2.2.val = false := a.2.2.property
    apply mul_nonneg (QueryLaw.weight_pos C density time a)
    have adj := (MaskLipschitz.adjacent P.U P.W P.card P.orth P.conj
      (mask a.1 a.2.1) a.2.2.val ρ).1
    simp only [← off,Function.update_eq_self] at adj
    rw [show D a.1 a.2.1 a.2.2.val = _ from eligible_identity P ρ _ _ off]
    dsimp only [deficit,state]
    linarith only [adj]
  have avgD : average C l t D = (1-t)*deriv A t := relative_entropy P ρ C l t
  have massBound := mass_lower_mean C (N*c) l t inc cost time.2
  have scaled := mul_le_mul_of_nonneg_right massBound (div_nonneg nonneg hasQuery.le)
  change (1-t)*((N:ℝ)*(1-l)-N*c)*(average C l t D/mass) ≤ mass*(average C l t D/mass) at scaled
  have cancel : mass*(average C l t D/mass) = average C l t D := by
    field_simp [show mass ≠ 0 from hasQuery.ne']
  rw [cancel,avgD] at scaled
  have timeLeft : 0 < 1-t := by linarith
  have weighted : ((N:ℝ)*(1-l)-N*c)*((1-t)*deriv A t/mass) ≤ deriv A t := by
    apply (mul_le_mul_iff_of_pos_left timeLeft).mp
    rwa [← mul_assoc]
  have bound := mul_le_mul_of_nonneg_left weighted ht.le
  have raw : (θ-t*c)*(average C l t D/mass)*N ≤
      profile (l+2*θ)-profile (l+θ)+(N*c)*Real.log p := by
    rw [avgD]
    dsimp only [θ]
    nlinarith only [bound,second,atOne,atTwo]
  change (θ-t*c)*(average C l t D/mass/Real.log 2) ≤
    profile (l+2*θ)/(N*Real.log 2)-profile (l+θ)/(N*Real.log 2)+c*Real.logb 2 p
  rw [Real.logb]
  apply (mul_le_mul_iff_of_pos_right scale).mp
  convert! raw using 1 <;> field_simp

end Nonadditivity.SMFiniteCompletion

end
end

section

/- CapacityGap.CatalogueWideTrial -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open LocalChart PhysicalSprinkling MaskDerivative SprinkledMask QueryAccounting RegularMasks
open Entropy Affinity Finset DeterministicCatalogue
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin (n*m) → Bool

set_option maxHeartbeats 3000000 in
/-- The entropy deficit of the physical mask channel is uniformly short of its
purity ceiling. The input may be singular and entangled across any positive
number of distinct good blocks. The moment overhead is measured in nats. -/
theorem wide_mask_deficit (h₂ : (2:ZMod p)≠0) (Y : CoreTensor.Representation (F A) d)
    (hd : Fintype.card (Fin (n*m) → ZMod p)=Fintype.card d*Fintype.card d)
    (Q : QualitativeParameters.Bounds p) (big : 336≤Q.L) (hm : 0<m) (hn : 0<n)
    (large : 2*sharpHalfWidth p ≤ m) (ρ : DensityMatrix d) (η : ℝ) (hη : 0≤η)
    (size : ∀ j, mean (NonadditiveMeanCore.added (A j).C) Q.l ≤ Real.sqrt m)
    (lists : ∀ j, NonadditiveList.OnWeightedForm (A j).J (NonadditiveList.weightedWordCutoff p))
    (rad : (∑ v, Q.u^(univ.filter (fun i => v i≠0)).card *
        Complex.normSq (ρ.matrix * Y.W v).trace) ≤
      Real.exp (((n*m:ℕ):ℝ)*(η+Real.log (1+Q.k*Q.u^2)/2))) :
    mean (deficit (system A h₂ Y hd) ρ) Q.l ≤ ((n*m:ℕ):ℝ)*
      (Q.l*Q.theta - Real.log (1+Q.k*Q.u^2)/2 + η - Real.log 2*sharpShortfall p) := by
  by_contra! near
  let N := n*m
  let S := system A h₂ Y hd
  let C := completion A
  let f := deficit S ρ
  let l2 := Real.log 2
  let ε := η/l2
  let t := 15/Q.L
  let r := 1/Real.sqrt m
  let θ := (1-Q.l)*t
  let x := ((10^6*Q.L)^4)⁻¹
  let s := sharpShortfall p
  let W := Q.theta/l2
  let ellB := Q.L/l2
  let h (v : ℝ) := mean f v/((N:ℝ)*l2)
  let δ := Q.l*W-Real.logb 2 (1+Q.k*Q.u^2)/2+ε-h Q.l
  have lpos : 0<l2 := Real.log_pos one_lt_two
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have lp : 0<Q.L := by linarith only [big]
  have HN : 0<N := Nat.mul_pos hn hm
  have Npos : 0<(N:ℝ) := Nat.cast_pos.mpr HN
  have mp : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  have hl : 0<Q.l := by linarith only [Q.retention_lo]
  have hl' : Q.l<1 := by linarith only [Q.retention_hi]
  have ht : 0<t := div_pos (by norm_num) lp
  obtain ⟨half,high,_,_⟩ := QualitativeParameters.wide_channel_parameters Q big
  have ht' : t ≤ 0.045 := (div_le_iff₀ lp).mpr (by linarith only [big])
  have hθ : 0<θ := mul_pos (sub_pos.mpr hl') ht
  have hθ' : Q.l+2*θ≤0.55 := by
    have θt : θ≤0.5*t := mul_le_mul_of_nonneg_right (by linarith only [half]) ht.le
    linarith only [high,ht',θt]
  have hL : Q.l∈Set.Icc 0 1 := ⟨hl.le,hl'.le⟩
  have hT : t∈Set.Icc 0 1 := ⟨ht.le,by linarith only [ht']⟩
  have Wbits : Real.logb 2 ((p:ℝ)/Q.root)=W := by rw [Real.logb,←Q.theta_eq]
  have ellBits : Real.logb 2 (p:ℝ)=ellB := by rw [Real.logb,←Q.L_eq]
  have radial : ∑ v, Q.u^(univ.filter (fun i => v i≠0)).card*Complex.normSq (ρ.matrix*S.W v).trace ≤
      (2:ℝ)^((N:ℝ)*(Real.logb 2 (1+Q.k*Q.u^2)/2+ε)) := by
    apply rad.trans_eq
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    dsimp only [ε,l2,Real.logb,N]
    field_simp
    ring
  have slack : δ ≤ s := by
    change (N:ℝ)*(Q.l*Q.theta-Real.log (1+Q.k*Q.u^2)/2+η-l2*s) < mean f Q.l at near
    change Q.l*(Q.theta/l2)-(Real.log (1+Q.k*Q.u^2)/l2)/2+η/l2-mean f Q.l/((N:ℝ)*l2) ≤ s
    apply (mul_le_mul_iff_of_pos_right (mul_pos Npos lpos)).mp
    field_simp [Npos.ne',lpos.ne']
    linarith only [near]
  have bigp : 336 ≤ Real.log (p:ℝ) := Q.L_eq ▸ big
  have localTests := SMFiniteTilt.wide_original_effects S ρ Q HN bigp radial
  try dsimp only at localTests
  rw [Wbits,←Q.L_eq] at localTests
  obtain ⟨E, physical, accepted⟩ := localTests slack
  let L (b : Mask) (i : Fin N) := E (b,i)
  have denominator : 0 < (10^6:ℝ)*Q.L := by positivity
  have ω : 0 < 4/(10^6*Q.L) := div_pos (by norm_num) denominator
  have clip : (2:ℝ)^(-(4/(10^6*Q.L))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr ω.le)
  have tests (b : Mask) (i : Fin N) : 0≤L b i ∧ L b i≤1 ∧
      (MaskAction.conditionalChannel (Function.update b i true) S.U).map (L b i)=L b i ∧
      (MaskAction.conditionalChannel b S.U).map (L b i) ≤ (Q.root/p) • 1 := by
    obtain ⟨pos,con,pack,fixed⟩ := physical (b,i)
    have unit : (2:ℝ)^(-(4/(10^6*Q.L))) • (1:Mat d) ≤ 1 := by
      simpa only [one_smul] using! (smul_le_smul_of_nonneg_right clip
        (Matrix.PosSemidef.one.nonneg (n:=d) (𝕜:=ℂ)))
    exact ⟨pos,con.trans unit,fixed,by simpa only [inv_div] using! pack⟩
  obtain ⟨R,packed,word,info,errEq⟩ := sharp_common_record A h₂ Y hd ρ L Q.l t Q.root hL hT Q.root_pos tests
  obtain ⟨fracBound,wordBound,divPos,divBound,infoBound,errBudget⟩ := current_trial_budget Q big large
  let count := average C Q.l t (fun _ _ _ => 1)
  have cost : mean (NonadditiveMeanCore.added C) Q.l ≤ (N:ℝ)*r := by
    rw [show C=completion A from rfl,completion_mean]
    have med : ∑ j, mean (NonadditiveMeanCore.added (A j).C) Q.l ≤ (n:ℝ)*Real.sqrt m := by
      simpa using! sum_le_sum (s:=univ) (fun j _ => size j)
    refine med.trans_eq ?_
    dsimp only [N,r]
    rw [Nat.cast_mul]
    field_simp [(Real.sqrt_pos.mpr mp).ne']
    exact Real.sq_sqrt mp.le
  have frac : 0.47 ≤ count/(N:ℝ) := by
    have mass := NonadditiveMeanCore.mass_lower_mean C ((N:ℝ)*r) Q.l t (contains A) cost hT.2
    apply (le_div_iff₀ Npos).mpr
    calc
      _ ≤ ((1-t)*(1-Q.l-r))*(N:ℝ) := mul_le_mul_of_nonneg_right fracBound.le Npos.le
      _ = _ := by ring
      _ ≤ _ := mass
  have countP : 0<count := by
    have := (le_div_iff₀ Npos).mp frac
    linarith only [this,Npos]
  let mask (b c : Mask) := joinMask (bits (C b)) c
  let D (b c : Mask) (i : Fin N) := relativeEntropy (state S ρ (Function.update (mask b c) i true)) (state S ρ (mask b c))
  let meanD := average C Q.l t D/count/l2
  let err (b c : Mask) (i : Fin N) := residualRejection (state S ρ (mask b c)) (L b i) (Q.root/p)
  let old (b : Mask) (i : Fin N) := 1-((state S ρ (Function.update b i true)).matrix*L b i).trace.re
  let oldMean := average C Q.l t (fun b _ i => old b i)/count
  have sec := SMPhysicalSecants.wide_mask_secants S ρ Q HN big hθ hθ' radial
  try dsimp only at sec
  rw [Wbits] at sec
  have gains : W-2*x ≤ deriv h Q.l ∧ h (Q.l+2*θ)-h (Q.l+θ)≤θ*W+11.68*θ^2+s+2*θ*x := sec slack
  have enlarged := SMFiniteCompletion.enlarged_mask S ρ C (contains A) HN hl hl' ht
    (by linarith only [ht']) cost countP
  have wordLower : 5.40 ≤ R.wordRate Q.l t/l2 := by
    have w := enlarged.1
    have base : 5.40 ≤ (sprinkled f (fun b => bits (C b)) Q.l t-sprinkled f (fun b => bits (C b)) Q.l 0)/((N:ℝ)*l2) := by
      apply le_trans _ w
      rw [ellBits]
      exact wordBound.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left
        gains.1 hθ.le) _)
    have lower := div_le_div_of_nonneg_right word lpos.le
    change 5.40 ≤ R.wordRate Q.l t/l2
    apply base.trans
    apply le_trans _ lower
    simp only [TrialBounds.gain,TrialBounds.gain_eq,div_div]
    exact le_rfl
  have divUpper : meanD ≤ W+6*t := by
    have e := enlarged.2
    change (θ-t*r)*meanD ≤ h (Q.l+2*θ)-h (Q.l+θ)+r*Real.logb 2 p at e
    rw [ellBits] at e
    have room := (div_le_iff₀ divPos).mp divBound
    change 11.68*θ^2+s+2*θ*x+(ellB+t*W)*r ≤ 6*t*(θ-t*r) at room
    apply (mul_le_mul_iff_of_pos_left divPos).mp
    nlinarith only [gains.2,e,room]
  have infoUpper : R.infoRate Q.l t/l2 ≤ 1.03 := by
    have cap := SMFiniteCompletion.retained_entropy S ρ C (contains A) (k:=Q.root) (u:=Q.u)
      HN hL Q.root_pos (div_nonneg hη lpos.le) cost
    try dsimp only at cap
    rw [←Q.k_eq,Wbits,ellBits] at cap
    change TrialBounds.memory C f (Real.log p) Q.l/l2 ≤
      Q.l*Real.logb 2 (Q.root^2/p)+Real.logb 2 (1+Q.k*Q.u^2)+r*ellB+2*δ at cap
    have sqr : Q.root^2≤(p:ℝ) := by rw [Q.root_eq]; exact_mod_cast Nat.sqrt_le' p
    have sign := Real.logb_nonpos (by norm_num : 1<(2:ℝ))
      (div_nonneg (sq_nonneg Q.root) pp.le) ((div_le_one pp).mpr sqr)
    have moment := Real.logb_le_logb_of_le (by norm_num : 1<(2:ℝ))
      (show 0<1+Q.k*Q.u^2 by nlinarith only [mul_nonneg Q.kpos.le (sq_nonneg Q.u)])
      (show 1+Q.k*Q.u^2≤2.03 by linarith only [Q.moment_weight])
    apply (div_le_div_of_nonneg_right info lpos.le).trans
    exact cap.trans (le_trans (by linarith only [mul_nonpos_of_nonneg_of_nonpos hl.le sign,moment,slack]) infoBound)
  have oldUpper : oldMean ≤ 13/(10^6*Q.L) := by
    have pos (b : Mask) (i : Fin N) : 0 ≤ old b i := by
      let a := state S ρ (Function.update b i true)
      have bound := trace_mono a.matrix a.positive (tests b i).2.1
      simpa only [old,Matrix.mul_one,a.normalized,Complex.one_re,sub_nonneg] using! bound
    have subset := sharp_omitted_subset C (contains A) hL hT HN hl' old pos
    have qa := subset.trans (mul_le_mul_of_nonneg_left accepted (sub_nonneg.mpr hL.2))
    change average C Q.l t (fun b _ i => old b i)/(N:ℝ) ≤ (1-Q.l)*(3*(4/(10^6*Q.L))) at qa
    apply (div_le_iff₀ countP).mpr
    have qr := (div_le_iff₀ Npos).mp qa
    have mass := (le_div_iff₀ Npos).mp frac
    have scaled := mul_le_mul_of_nonneg_left mass (div_nonneg (by norm_num : (0:ℝ)≤13) denominator.le)
    apply qr.trans (le_trans _ scaled)
    rw [←mul_assoc (13/(10^6*Q.L)) 0.47 (N:ℝ)]
    apply mul_le_mul_of_nonneg_right _ Npos.le
    field_simp [denominator.ne']
    linarith only [half]
  have shifted := sharp_shift_on_queries S ρ C (contains A) L err
    (fun b i => ⟨(tests b i).1,(tests b i).2.1,(tests b i).2.2.1⟩)
    Q.l t Q.root hL hT HN countP (fun b c i _ => by
      dsimp only [err,residualRejection,mask]
      rw [sub_sub_cancel]
      field_simp [Q.root_pos.ne'])
  have normalizedError := current_translated_error Q big divUpper oldUpper shifted
  have errUpper : R.errorRate Q.l t ≤ (1-(2:ℝ)^(-6*t)+27/10^6+5/Real.sqrt p)/2 := by
    have subset := sharp_omitted_subset C (contains A) hL hT HN hl' (fun _ _ => 1) (fun _ _ => zero_le_one)
    simp only [mul_one] at subset
    change count/(N:ℝ) ≤ (1-Q.l)*(∑ j : Mask × Fin N, SMFiniteBin.omittedWeight Q.l j) at subset
    rw [(SMFiniteBin.omitted_probability HN hL.1 hl').2,mul_one] at subset
    have atMost : count/(N:ℝ) ≤ 1/2 := by linarith only [subset,half]
    have one := Real.rpow_le_one_of_one_le_of_nonpos (x:=(2:ℝ)) one_le_two (show -6*t≤0 by linarith only [ht])
    have e0 : 0≤1-(2:ℝ)^(-6*t)+27/10^6+5/Real.sqrt p := by
      linarith only [one,show 0≤(5:ℝ)/Real.sqrt p by positivity]
    change R.errorRate Q.l t = average C Q.l t err/(N:ℝ) at errEq
    rw [errEq,show average C Q.l t err/(N:ℝ) = (average C Q.l t err/count)*(count/N) by field_simp [countP.ne']]
    exact (mul_le_mul_of_nonneg_right normalizedError (div_nonneg countP.le Npos.le)).trans
      ((mul_le_mul_of_nonneg_left atMost e0).trans_eq (by ring))
  have wordCut : 0 < NonadditiveList.weightedWordCutoff p := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨countCost,irregularCost⟩ := wide_row_losses Q big large
  let fraction := joint Q.l t (fun b c => ((currentRegularBlocks A t b c)ᶜ.card:ℝ))/(n:ℝ)
  have fractionBound := wide_irregular_fraction A hm hn Q big size
  have irregular : fraction*(0.424*Q.L)/l2 ≤ 0.000424 := by
    have loss := (mul_le_mul_of_nonneg_right fractionBound
      (show 0≤Real.logb 2 (p:ℝ) by rw [ellBits]; exact div_nonneg lp.le lpos.le)).trans irregularCost
    rw [ellBits] at loss
    change fraction*(Q.L/l2) ≤ 0.001 at loss
    linarith only [loss,show fraction*(0.424*Q.L)/l2=0.424*(fraction*(Q.L/l2)) by ring]
  have countLoss : currentPerBlock p m (NonadditiveList.weightedWordCutoff p)/m/l2 ≤ 0.000424 := by
    have logp : Real.log p ≤ Real.logb 2 p := by
      rw [Real.logb,le_div_iff₀ lpos]
      exact mul_le_of_le_one_right (Real.log_natCast_nonneg p) (by linarith only [Real.log_two_lt_d9])
    have cost := Real.logb_le_logb_of_le one_lt_two (show 0<1+(m:ℝ)*Real.log p by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_left logp mp.le) 1)
    have bound := (div_le_div_of_nonneg_right (add_le_add_left
      (add_le_add_left cost (Real.logb 2 (NonadditiveList.weightedWordCutoff p))) (Real.logb 2 p)) mp.le).trans countCost
    calc
      _ = 0.424*((Real.logb 2 (1+(m:ℝ)*Real.log p) +
          Real.logb 2 (NonadditiveList.weightedWordCutoff p)+Real.logb 2 p)/m) := by
        dsimp only [currentPerBlock,l2,Real.logb]
        ring
      _ ≤ 0.424 * 0.001 := mul_le_mul_of_nonneg_left bound (by norm_num)
      _ = _ := by norm_num
  have row := wide_record_lower A hm hn Q big wordCut lists R packed
  rw [←Q.L_eq] at row
  change 0.424*R.wordRate Q.l t - (currentPerBlock p m (NonadditiveList.weightedWordCutoff p)/m + fraction*(0.424*Q.L)) -
    1.07*t*Q.theta*R.errorRate Q.l t ≤ R.infoRate Q.l t at row
  have bitRow :=
    div_le_div_of_nonneg_right row lpos.le
  have qr : 1.07*t*W*R.errorRate Q.l t ≤ 0.985 :=
    (mul_le_mul_of_nonneg_left errUpper (show 0≤1.07*t*W by dsimp only [W]; exact mul_nonneg (mul_nonneg (by norm_num) ht.le) (div_nonneg (by linarith only [Q.rate,lp]) lpos.le))).trans errBudget
  have bitEq : (0.424*R.wordRate Q.l t - (currentPerBlock p m (NonadditiveList.weightedWordCutoff p)/m + fraction*(0.424*Q.L)) -
      1.07*t*Q.theta*R.errorRate Q.l t)/l2 =
      0.424*(R.wordRate Q.l t/l2)-currentPerBlock p m (NonadditiveList.weightedWordCutoff p)/m/l2-fraction*(0.424*Q.L)/l2-
      1.07*t*W*R.errorRate Q.l t := by dsimp only [W]; ring
  rw [bitEq] at bitRow
  have lower : 1.30 < R.infoRate Q.l t/l2 := by
    linarith only [bitRow,wordLower,irregular,countLoss,qr]
  linarith only [lower,infoUpper]
end Nonadditivity.DeterministicEntropy.Physical

end
end


