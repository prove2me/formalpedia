-- Prove2me | solution 1 for OAI.MetricKMedian.FixedBatch.masked_biased_linear_bound_s53
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-31T07:12:40.485344+00:00
-- url     : https://prove2.me/submissions/ccafe040-876b-47ed-b55a-aa279fec63dd

import Mathlib
import Definitions.hex_76.hex_cc.Def_OAIQ053K012
import Definitions.hex_7c.hex_54.Def_OAIQ053K018
import Definitions.hex_ce.hex_f3.Def_OAIQ053K020

section
-- module Solutions.OAIQ053_KM.KMedian_Geometry_ChunkCharges
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
namespace MetricKMedian.FixedBatch
open Finset PhysicalPotential Analytic
variable {I E H : Type*} [DecidableEq I] [DecidableEq E] [Fintype E]
  [DecidableEq H] [Fintype H]

omit [DecidableEq E] [Fintype E] in
                                                                  
theorem partition_alive_sums (U : Finset E) (erase : E → Finset I) (full S : Finset I)
    (hp : (U : Set E).PairwiseDisjoint erase) (hu : U.biUnion erase=full)
    (g : ℝ) (d : I → ℝ) :
    (∑ e ∈ U, mass g (S ∩ erase e))=mass g (S ∩ full) ∧
    (∑ e ∈ U, PhysicalPotential.cost g d (S ∩ erase e))=PhysicalPotential.cost g d (S ∩ full) := by
  have hp' : (U : Set E).PairwiseDisjoint (fun e => S ∩ erase e) := by
    intro e he f hf hne
    exact (hp he hf hne).mono inter_subset_right inter_subset_right
  have hu' : U.biUnion (fun e => S ∩ erase e)=S ∩ full := by
    rw [← hu]
    ext i
    simp only [mem_biUnion, mem_inter]
    constructor
    · rintro ⟨e, he, hi, hie⟩
      exact ⟨hi, e, he, hie⟩
    · rintro ⟨hi, e, he, hie⟩
      exact ⟨e, he, hi, hie⟩
  constructor
  · simp only [mass, ← mul_sum]
    rw [← Nat.cast_sum, ← card_biUnion hp', hu']
  · exact (hu' ▸ sum_biUnion (f := fun i => g*d i) hp').symm

end MetricKMedian.FixedBatch
end
end

end OAI
end

section
-- module Solutions.OAIQ053_KM.KMedian_Process_SourceBalance
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
namespace MetricKMedian.SourceBalance
open Finset
variable {I : Type*} [Fintype I]

 theorem amount_eq_negative (m : I → ℝ) (hm : ∑ i, m i=Fintype.card I) :
    amount m=∑ i ∈ negative m, (m i-1) := by
  have hzero : (∑ i, (1-m i))=0 := by rw [sum_sub_distrib,hm]; simp
  have hp : ∀ i, max (1-m i) 0-max (m i-1) 0=1-m i := by
    intro i
    by_cases h : m i ≤ 1
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_right (by linarith only [h]),max_eq_left (by linarith only [h])]
      ring
  have hs := congrArg (fun f : I → ℝ => ∑ i, f i) (funext hp)
  simp only [sum_sub_distrib,hzero] at hs
  rw [amount,negative,sum_filter]
  have he : (∑ i, max (m i-1) 0)=∑ i, if 1 < m i then m i-1 else 0 := by
    apply sum_congr rfl
    intro i _
    split_ifs with hi
    · exact max_eq_left (sub_nonneg.mpr hi.le)
    · exact max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))
  linarith only [hs,he]

end MetricKMedian.SourceBalance
end
end

end OAI
end

section
-- module Solutions.OAIQ053_KM.KMedian_Process_HeavyActions
attribute [-instance] _root_.OAI.MetricKMedian.PCP.LocalRelation.instDecidableEqVars
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
namespace MetricKMedian.FixedBatch
open Finset PhysicalPotential
variable {I : Type*} [DecidableEq I] [Fintype I]

 theorem ordinary_heavyActions (Full : Actions I I) (H : Finset I) (e : HeavyAction Full H) :
    e ∈ (heavyActions Full H).ordinary ↔ e.isLeft := by simp [heavyActions]

omit [Fintype I] in
 theorem heavyParent_membership (Full : Actions I I) (H : Finset I) (e : HeavyAction Full H) :
    heavyParent Full H e ∈ H ↔ ¬ e.isLeft := by
  cases e with
  | inl h => simp [heavyParent, h.property]
  | inr p => simp [heavyParent, p.property.1]

 theorem same_parent_eraser (Full : Actions I I) (H : Finset I)
    (e f : HeavyAction Full H) {i : I}
    (hpar : heavyParent Full H e=heavyParent Full H f)
    (he : i ∈ (heavyActions Full H).erase e) (hf : i ∈ (heavyActions Full H).erase f) : e=f := by
  cases e with
  | inl e =>
    cases f with
    | inl f => exact congrArg Sum.inl (Subtype.ext hpar)
    | inr f =>
      change e.val=f.val.1 at hpar
      exact (e.property (hpar.symm ▸ f.property.1)).elim
  | inr e =>
    cases f with
    | inl f =>
      change e.val.1=f.val at hpar
      exact (f.property (hpar ▸ e.property.1)).elim
    | inr f =>
      have he' : i=e.val.2 := mem_singleton.mp he
      have hf' : i=f.val.2 := mem_singleton.mp hf
      exact congrArg Sum.inr (Subtype.ext (Prod.ext hpar (he'.symm.trans hf')))

 theorem heavy_partition_disjoint (Full : Actions I I) (H : Finset I) (h : I) :
    (↑(univ.filter (fun e => heavyParent Full H e=h)) : Set (HeavyAction Full H)).PairwiseDisjoint
      (heavyActions Full H).erase := by
  intro e he f hf hne
  apply disjoint_left.mpr
  intro i hie hif
  exact hne (same_parent_eraser Full H e f
    ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) hie hif)

 theorem heavy_partition_union (Full : Actions I I) (H : Finset I) (h : I) :
    (univ.filter (fun e => heavyParent Full H e=h)).biUnion (heavyActions Full H).erase=Full.erase h := by
  ext i
  simp only [mem_biUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨e, he, hi⟩
    cases e with
    | inl e => exact he ▸ hi
    | inr e =>
      change e.val.1=h at he
      have hi' : i=e.val.2 := mem_singleton.mp hi
      exact he ▸ (hi'.symm ▸ e.property.2)
  · intro hi
    by_cases hh : h ∈ H
    · exact ⟨.inr ⟨(h,i), hh, hi⟩, rfl, mem_singleton_self _⟩
    · exact ⟨.inl ⟨h,hh⟩, rfl, hi⟩

 theorem heavy_nonheavy_fiber (Full : Actions I I) (H : Finset I) {h : I} (hh : h ∉ H) :
    univ.filter (fun e => heavyParent Full H e=h)=({Sum.inl ⟨h,hh⟩} : Finset (HeavyAction Full H)) := by
  classical
  apply Finset.ext
  intro e
  rw [Finset.mem_singleton]
  simp only [mem_filter, mem_univ, true_and]
  cases e with
  | inl e => simp only [heavyParent, Sum.inl.injEq, Subtype.ext_iff]
  | inr e =>
    constructor
    · intro he
      change e.val.1=h at he
      exact (hh (he ▸ e.property.1)).elim
    · intro he
      cases he

end MetricKMedian.FixedBatch
end
end

end OAI
end

section
-- module Solutions.OAIQ053_KM.KMedian_Process_UnbalancedActions
attribute [-instance] _root_.OAI.MetricKMedian.PCP.LocalRelation.instDecidableEqVars
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
namespace MetricKMedian.FixedBatch
open Finset PhysicalPotential
variable {I E : Type*} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

 theorem mass_eq_one_iff {g : ℝ} {Δ n : ℕ} (hg : 0 < g) (hunit : g*(Δ:ℝ)=1) :
    g*(n:ℝ)=1 ↔ n=Δ := by
  rw [← hunit,mul_right_inj' (ne_of_gt hg)]
  exact Nat.cast_inj

 theorem heavy_inl_balanced (Full : Actions I I) (H : Finset I) (Δ : ℕ) {h : I}
    (hh : h ∉ H) : Sum.inl (⟨h,hh⟩ : {i : I // i ∉ H}) ∈
      balancedActions (heavyActions Full H) Δ ↔ (Full.erase h).card=Δ := by
  constructor
  · intro he
    exact (mem_filter.mp he).2
  · intro hc
    apply mem_filter.mpr
    exact ⟨(ordinary_heavyActions Full H _).mpr rfl,hc⟩

 theorem heavy_mass_fiber (Full : Actions I I) (H : Finset I) (g : ℝ) (h : I) :
    (∑ e ∈ univ.filter (fun e => heavyParent Full H e=h),
      mass g ((heavyActions Full H).erase e))=mass g (Full.erase h) := by
  have hh := (partition_alive_sums (univ.filter (fun e => heavyParent Full H e=h))
    (heavyActions Full H).erase (Full.erase h) univ
    (heavy_partition_disjoint Full H h) (heavy_partition_union Full H h) g (fun _ => 0)).1
  simpa only [univ_inter] using hh

theorem masked_mass_fiber (G : I → Finset I) (H : Finset I) (Δ : ℕ) {g : ℝ}
    (hg : 0 < g) (hunit : g*(Δ:ℝ)=1)
    (hH : ∀ h ∈ H, 1 < mass g ((graphActions G).erase h)) (h : I) :
    (∑ e ∈ univ.filter (fun e => heavyParent (graphActions G) H e=h),
      mass g (countErase (heavyActions (graphActions G) H) Δ e))=
    if mass g ((graphActions G).erase h)=1 then 0 else mass g ((graphActions G).erase h) := by
  by_cases hh : h ∈ H
  · have hn : mass g ((graphActions G).erase h) ≠ 1 := ne_of_gt (hH h hh)
    rw [ite_eq_right hn,← heavy_mass_fiber (graphActions G) H g h]
    apply sum_congr rfl
    intro e he
    have heh : heavyParent (graphActions G) H e ∈ H := (mem_filter.mp he).2 ▸ hh
    have ho : e ∉ (heavyActions (graphActions G) H).ordinary := by
      rw [ordinary_heavyActions]
      exact (heavyParent_membership _ _ _).mp heh
    have hb : e ∉ balancedActions (heavyActions (graphActions G) H) Δ :=
      fun hb => ho (mem_filter.mp hb).1
    rw [countErase,ite_eq_right hb]
  · rw [heavy_nonheavy_fiber (graphActions G) H hh,sum_singleton]
    have hb : Sum.inl (⟨h,hh⟩ : {i : I // i ∉ H}) ∈
        balancedActions (heavyActions (graphActions G) H) Δ ↔
        mass g ((graphActions G).erase h)=1 := by
      rw [heavy_inl_balanced (graphActions G) H Δ hh]
      exact (mass_eq_one_iff hg hunit).symm
    by_cases hm : mass g ((graphActions G).erase h)=1
    · rw [ite_eq_left hm,countErase,ite_eq_left (hb.mpr hm),mass,card_empty,Nat.cast_zero,mul_zero]
    · rw [ite_eq_right hm,countErase,ite_eq_right (fun he => hm (hb.mp he))]
      rfl

 theorem masked_opening_fiber (G : I → Finset I) (H : Finset I) (Δ : ℕ) {g : ℝ}
    (hg : 0 < g) (hunit : g*(Δ:ℝ)=1) (h : I) :
    (∑ e ∈ univ.filter (fun e => heavyParent (graphActions G) H e=h),
      countOpening (heavyActions (graphActions G) H) Δ e)=
    if h ∉ H ∧ mass g ((graphActions G).erase h) ≠ 1 then 1 else 0 := by
  by_cases hh : h ∈ H
  · rw [ite_eq_right (fun he => he.1 hh)]
    apply sum_eq_zero
    intro e he
    have heh : heavyParent (graphActions G) H e ∈ H := (mem_filter.mp he).2 ▸ hh
    have ho : e ∉ (heavyActions (graphActions G) H).ordinary := by
      rw [ordinary_heavyActions]
      exact (heavyParent_membership _ _ _).mp heh
    exact ite_eq_right (fun he => ho he.1)
  · rw [heavy_nonheavy_fiber (graphActions G) H hh,sum_singleton]
    simp only [countOpening, ordinary_heavyActions, heavy_inl_balanced (graphActions G) H Δ hh,
      Sum.isLeft_inl, true_and, hh, not_false_eq_true, mass, ne_eq,
      mass_eq_one_iff hg hunit]

end MetricKMedian.FixedBatch
end
end

end OAI
end

section
-- module Solutions.OAIQ053_KM.KMedian_Process_CountSource
attribute [-instance] _root_.OAI.MetricKMedian.PCP.LocalRelation.instDecidableEqVars
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
namespace MetricKMedian.SourceBalance
open Finset
variable {I : Type*} [Fintype I]

omit [Fintype I] in
 theorem bias_lower (m : I → ℝ) {p φ : ℝ} (hp : 0 ≤ p) (hφ : 0 ≤ φ) (i : I) :
    p ≤ bias m p φ i := by
  unfold bias
  split_ifs <;> nlinarith only [mul_nonneg hp hφ]

 theorem sum_biased_imbalance (m : I → ℝ) (p φ : ℝ) (hm : ∑ i, m i=Fintype.card I) :
    (∑ i, (1-m i)*bias m p φ i)=-p*φ*amount m := by
  have hpoint : ∀ i, (1-m i)*bias m p φ i=
      (1-m i)*p-φ*p*(if 1 < m i then m i-1 else 0) := by
    intro i
    unfold bias
    split_ifs <;> ring
  simp_rw [hpoint]
  rw [sum_sub_distrib, ← sum_mul, ← mul_sum]
  have hn : (∑ i, if 1 < m i then m i-1 else 0)=amount m := by
    simpa only [negative, sum_filter] using (amount_eq_negative m hm).symm
  rw [hn]
  have hz : (∑ i, (1-m i))=0 := by rw [sum_sub_distrib,hm]; simp
  rw [hz]
  ring

end MetricKMedian.SourceBalance

namespace MetricKMedian.FixedBatch
open Finset PhysicalPotential SourceBalance
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem graph_mass_sum (G : I → Finset I) {Δ : ℕ} {g : ℝ}
    (hG : ∀ i, (G i).card=Δ) (hunit : g*(Δ:ℝ)=1) :
    (∑ h, mass g ((graphActions G).erase h))=(Fintype.card I:ℝ) := by
  have hc : ∀ h, mass g ((graphActions G).erase h)=∑ i, if h ∈ G i then g else 0 := by
    intro h
    rw [← sum_filter]
    simp only [mass, graphActions, sum_const, nsmul_eq_mul]
    exact mul_comm _ _
  simp_rw [hc]
  rw [sum_comm]
  have hi : ∀ i, (∑ h, if h ∈ G i then g else 0)=(1:ℝ) := by
    intro i
    rw [← sum_filter]
    simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,hG]
    linarith only [hunit]
  simp_rw [hi]
  simp

 theorem masked_biased_linear_bound_s53_oai (G : I → Finset I) (H : Finset I) {Δ : ℕ} {g p φ : ℝ}
    (hg : 0 < g) (hunit : g*(Δ:ℝ)=1) (hG : ∀ i, (G i).card=Δ)
    (hp : 0 ≤ p) (hφ : 0 ≤ φ)
    (hH : ∀ h ∈ H, 1 < mass g ((graphActions G).erase h)) :
    (∑ e, (countOpening (heavyActions (graphActions G) H) Δ e-
      mass g (countErase (heavyActions (graphActions G) H) Δ e))*
        bias (fun h => mass g ((graphActions G).erase h)) p φ (heavyParent (graphActions G) H e)) ≤
    -p*φ*amount (fun h => mass g ((graphActions G).erase h)) := by
  let m := fun h => mass g ((graphActions G).erase h)
  rw [← sum_biased_imbalance m p φ (graph_mass_sum G hG hunit),
    ← sum_fiberwise univ (heavyParent (graphActions G) H)]
  apply sum_le_sum
  intro h _
  have heq : (∑ e ∈ univ.filter (fun e => heavyParent (graphActions G) H e=h),
      (countOpening (heavyActions (graphActions G) H) Δ e-
      mass g (countErase (heavyActions (graphActions G) H) Δ e))*
        bias m p φ (heavyParent (graphActions G) H e)) =
      ((if h ∉ H ∧ m h ≠ 1 then 1 else 0)-(if m h=1 then 0 else m h))*bias m p φ h := by
    calc
      _ = (∑ e ∈ univ.filter (fun e => heavyParent (graphActions G) H e=h),
          (countOpening (heavyActions (graphActions G) H) Δ e-
            mass g (countErase (heavyActions (graphActions G) H) Δ e)))*bias m p φ h := by
        rw [sum_mul]
        apply sum_congr rfl
        intro e he
        rw [(mem_filter.mp he).2]
      _ = _ := by rw [sum_sub_distrib, masked_opening_fiber G H Δ hg hunit,
        masked_mass_fiber G H Δ hg hunit hH]
  rw [heq]
  have hb : 0 ≤ bias m p φ h := hp.trans (bias_lower m hp hφ h)
  apply mul_le_mul_of_nonneg_right _ hb
  by_cases hm : m h=1
  · simp only [hm,ne_eq,not_true_eq_false,and_false,ite_false,ite_true,sub_self]
    norm_num
  · rw [ite_eq_right hm]
    by_cases hh : h ∈ H
    · rw [ite_eq_right (fun he => he.1 hh)]; linarith
    · rw [ite_eq_left ⟨hh,hm⟩]

end MetricKMedian.FixedBatch
end
end

end OAI
end

theorem solution.{u_1} : type_of% @OAI.MetricKMedian.FixedBatch.masked_biased_linear_bound_s53_oai.{u_1} := @OAI.MetricKMedian.FixedBatch.masked_biased_linear_bound_s53_oai.{u_1}
