-- Prove2me | solution 1 for Gaps246.prime_grid_limit_50
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T07:30:39.629887+00:00
-- url     : https://prove2.me/submissions/0395b7a9-63c8-484d-ad8d-aa6ba103a307

import Theorems.hex_95.hex_e0.Thm_Gaps246_prime_grid_cumulative
import Theorems.hex_e1.hex_0a.Thm_Gaps246_product_grid_quadrature
import Definitions.hex_51.hex_d9.Def_PG246_PrimeGrid
import Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open PG246Weights
open Filter
open scoped Topology PrimeGaps

open Metric Bornology
namespace EuclideanSpace
open scoped PrimeGaps
open Metric
theorem scaledStdSimplex_subset_closedBall {k : ℕ} {s : ℝ} :
    𝓡(k, s) ⊆ closedBall 0 s := fun x hx ↦ by
  simp_rw [mem_closedBall_zero_iff, norm_eq, Real.norm_eq_abs, abs_of_nonneg (hx.1 _)]
  grw [sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hx.1 i]
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (sum_nonneg fun i _ ↦ hx.1 i)] using hx.2

theorem isClosed_scaledStdSimplex {k : ℕ} {s : ℝ} : IsClosed (𝓡(k, s)) := by
  rw [scaledStdSimplex, Set.ofPred_and, Set.ofPred_forall]
  refine .inter (isClosed_iInter fun _ ↦ isClosed_le ?_ ?_) <| isClosed_le ?_ ?_ <;> fun_prop

theorem isCompact_scaledStdSimplex {k : ℕ} {s : ℝ} : IsCompact (𝓡(k, s)) :=
  isCompact_of_isClosed_isBounded isClosed_scaledStdSimplex <|
    isBounded_closedBall.subset scaledStdSimplex_subset_closedBall

end EuclideanSpace
/- Slice insertion identity adapted from Axiom Math's PrimeGapsLib
(Gap246/Variational/Marginal, Apache 2.0). -/
namespace GridEval
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000
theorem sliceInsert_eq_insertNth {n : ℕ} (i : Fin (n + 1)) (s : ℝ)
    (t : EuclideanSpace ℝ (Fin n)) :
    sliceInsert (n + 1) i s (fun j ↦ t j) = i.insertNth s (fun j ↦ t j) := by
  funext j
  refine Fin.succAboveCases i ?_ ?_ j
  · -- j = i: `sliceInsert` picks the `= i` branch, `insertNth` gives `s`.
    simp only [sliceInsert, Fin.insertNth_apply_same, lt_irrefl, dif_neg,
      not_false_eq_true, dif_pos]
  · -- j = i.succAbove k: `insertNth` gives `t k`; `sliceInsert` also picks `t k`.
    intro k
    rw [Fin.insertNth_apply_succAbove]
    simp only [sliceInsert]
    rcases lt_or_ge (k : ℕ) (i : ℕ) with hk | hk
    · -- below the insertion point: `succAbove` is `castSucc`, index unchanged.
      have hji : ((i.succAbove k : Fin (n + 1)) : ℕ) = (k : ℕ) := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by exact_mod_cast hk)]; rfl
      rw [dif_pos (by omega)]
      exact congrArg (fun idx : Fin n ↦ t idx) (Fin.ext hji)
    · -- at or above: `succAbove` is `succ`, index is `k+1`, minus one is `k`.
      have hji : ((i.succAbove k : Fin (n + 1)) : ℕ) = (k : ℕ) + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by exact_mod_cast hk)]; rfl
      have hidx : ((i.succAbove k : Fin (n + 1)) : ℕ) - 1 = (k : ℕ) := by omega
      rw [dif_neg (by omega), dif_neg (by omega)]
      exact congrArg (fun idx : Fin n ↦ t idx) (Fin.ext hidx)
def node (R : ℝ) (n : ℕ) := Real.log n / Real.log R
def wt (S : ℝ) (n : ℕ) := (1 / (n.totient : ℝ)) / S

lemma axisProps (δ θ ε : ℝ) (hb : 0 < θ/2-δ) (he : 0 ≤ ε) :
    let T := fun N => gridAxis N δ θ ε
    let a := fun N => wt (gridScale N δ θ)
    let t := fun N => node (radius N δ θ)
    (∀ᶠ N in atTop, (∀ n ∈ T N, 0 ≤ a N n ∧ t N n ∈ Set.Icc 0 (1+ε)) ∧
      ∀ i ∈ T N, ∀ j ∈ T N, i ≤ j → t N i ≤ t N j) ∧
    (∀ z ∈ Set.Icc 0 (1+ε), Tendsto (fun N => ∑ n ∈ T N with t N n ≤ z, a N n) atTop (𝓝 z)) ∧
    Tendsto (fun N => ∑ n ∈ T N, a N n) atTop (𝓝 (1+ε)) := by
  intro T a t
  have hr : ∀ᶠ N in atTop, 1 < radius N δ θ :=
    ((eventually_gt_atTop (1:ℝ)).natCast_atTop).mono fun N hn => Real.one_lt_rpow hn hb
  have aux {R : ℝ} (hR : 1 < R) (n : ℕ) (hn : 1 ≤ n) (z : ℝ) :
      node R n ≤ z ↔ n ≤ ⌊R^z⌋₊ := by
    have h := zero_lt_one.trans hR
    rw [node,div_le_iff₀ (Real.log_pos hR),← Real.log_rpow h,
      Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos h z),
      Nat.le_floor_iff (Real.rpow_nonneg h.le z)]
  have hpos (N n) (hn : n ∈ T N) : 1 ≤ n := (mem_Icc.mp (mem_filter.mp hn).1).1
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hr] with N hR
    have hL := Real.log_pos hR
    constructor
    · intro n hn
      have h := hpos N n hn
      have hs : 0 ≤ gridScale N δ θ := by unfold gridScale; positivity
      exact ⟨by unfold a wt; positivity,div_nonneg (Real.log_nonneg (by exact_mod_cast h)) hL.le,
        (aux hR n h _).mpr (mem_Icc.mp (mem_filter.mp hn).1).2⟩
    · intro i hi j hj hij
      have := hpos N i hi
      exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast hij)) hL.le
  · intro z hz
    refine (Gaps246.prime_grid_cumulative δ θ z hb hz.1).congr' ?_
    filter_upwards [hr] with N hR
    have hh : (T N).filter (fun n => t N n ≤ z) =
        (Icc 1 ⌊radius N δ θ ^ z⌋₊).filter (fun n => n.Coprime (W N)) := by
      ext n
      constructor
      · intro hn
        obtain ⟨hn,hz'⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos _ _ hn,(aux hR n (hpos _ _ hn) _).mp hz'⟩,(mem_filter.mp hn).2⟩
      · intro hn
        obtain ⟨hn,hc⟩ := mem_filter.mp hn
        obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
        have h := (aux hR n hn1 _).mpr hn2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1,(aux hR n hn1 _).mp (h.trans hz.2)⟩,hc⟩,h⟩
    rw [hh,sum_div]
    rfl
  · refine (Gaps246.prime_grid_cumulative δ θ (1+ε) hb (by linarith)).congr' ?_
    exact Eventually.of_forall fun N => by dsimp only; rw [sum_div]; rfl

lemma oneAxis (T : Finset ℕ) (a t : ℕ → ℝ) (f : ℝ → ℝ) :
    (∑ r ∈ Fintype.piFinset (fun _ : Fin 1 => T), f (t (r 0)) * ∏ i, a (r i)) =
    ∑ n ∈ T, f (t n) * a n := by
  symm
  refine sum_bij (fun n _ (_ : Fin 1) => n) (fun n hn => Fintype.mem_piFinset.mpr fun _ => hn)
    (fun n _ m _ h => congrFun h 0) ?_ ?_
  · intro r hr
    exact ⟨r 0,Fintype.mem_piFinset.mp hr 0,funext fun i => by rw [Subsingleton.elim i 0]⟩
  · intro n hn
    simp

lemma oneInt (c : ℝ) (f : ℝ → ℝ) :
    (∫ x in Set.Icc (0:Fin 1 → ℝ) (fun _ => c), f (x 0)) = ∫ s in Set.Icc 0 c, f s := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hp : MeasurePreserving e volume volume := volume_preserving_funUnique _ _
  rw [← hp.setIntegral_preimage_emb e.measurableEmbedding f (Set.Icc 0 c)]
  have he : e ⁻¹' Set.Icc 0 c = Set.Icc (0:Fin 1 → ℝ) (fun _ => c) := by
    ext x
    change (0 ≤ x 0 ∧ x 0 ≤ c) ↔ _
    exact ⟨fun h => ⟨fun i => by rw [Subsingleton.elim i 0]; exact h.1,
      fun i => by rw [Subsingleton.elim i 0]; exact h.2⟩,fun h => ⟨h.1 0,h.2 0⟩⟩
  rw [he]
  rfl

lemma ae_sum_ne {n : ℕ} (hn : 0 < n) (b : ℝ) :
    ∀ᵐ x : Fin n → ℝ, (∑ i, x i) ≠ b := by
  let S : AffineSubspace ℝ (Fin n → ℝ) :=
    { carrier := {x | ∑ i, x i = b}
      smul_vsub_vadd_mem' := by
        intro c x y z hx hy hz
        change ∑ i, x i = b at hx
        change ∑ i, y i = b at hy
        change ∑ i, z i = b at hz
        change ∑ i, (c • (x - y) + z) i = b
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sum_add_distrib,
          ← mul_sum,sum_sub_distrib,hx,hy,hz,sub_self,mul_zero,zero_add] }
  have hs : S ≠ ⊤ := by
    intro he
    have h (x : Fin n → ℝ) : ∑ i, x i = b := by
      change x ∈ S
      rw [he]; trivial
    have h0 := h (fun _ => 0)
    have h1 := h (fun _ => 1)
    simp at h0 h1
    have hn' : 0 < (n:ℝ) := by positivity
    linarith
  exact ae_iff.mpr (by simpa only [not_not] using
    (show volume {x : Fin n → ℝ | (∑ i, x i) = b} = 0 from Measure.addHaar_affineSubspace volume S hs))

def ins {n : ℕ} (m : Fin (n+1)) (x : Fin n → ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin (n+1)) :=
  WithLp.toLp 2 (m.insertNth s x)

lemma ins_lim {n : ℕ} (m : Fin (n+1)) {x : Fin n → ℝ} {s : ℝ}
    {y : ℕ → Fin n → ℝ} {u : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 x)) (hu : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun N => ins m (y N) (u N)) atTop (𝓝 (ins m x s)) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).symm.continuous.continuousAt.tendsto.comp
    (f := fun N => m.insertNth (u N) (y N))
  apply tendsto_pi_nhds.mpr
  intro i
  refine Fin.succAboveCases m ?_ ?_ i
  · simpa only [Fin.insertNth_apply_same] using hu
  · intro j
    simpa only [Fin.insertNth_apply_succAbove] using tendsto_pi_nhds.mp hy j

lemma sliceInt {n : ℕ} (m : Fin (n+1)) (ε : ℝ) (he : 0 ≤ ε)
    (F : EuclideanSpace ℝ (Fin (n+1)) → ℝ) (hs : Function.support F ⊆ enlargedSimplex (n+1) ε) :
    (∫ x in Set.Icc (0:Fin n → ℝ) (fun _ => 1+ε),
      if (∑ i, x i) ≤ 1-ε then (∫ s in Set.Icc 0 (1+ε), F (ins m x s))^2 else 0) =
      jEps (n+1) ε m F := by
  let Q := Set.Icc (0:Fin n → ℝ) (fun _ => 1+ε)
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hmp : MeasurePreserving (⇑e.symm) volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hcl : IsClosed (shrunkenSlice (n+1) ε) := by
    unfold shrunkenSlice
    rw [EuclideanSpace.scaledStdSimplex, Set.ofPred_and, Set.ofPred_forall]
    refine .inter (isClosed_iInter fun _ ↦ isClosed_le ?_ ?_) <| isClosed_le ?_ ?_ <;> fun_prop
  unfold jEps
  rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding _ Q,
    ← integral_indicator ((show MeasurableSet Q from isCompact_Icc.measurableSet).preimage e.symm.measurable),
    ← integral_indicator hcl.measurableSet]
  congr 1
  funext x
  by_cases hx : x ∈ shrunkenSlice (n+1) ε
  · have hq : e.symm x ∈ Q := by
      refine ⟨hx.1,fun i => ?_⟩
      exact (single_le_sum (f := fun j => x j) (fun j _ => hx.1 j) (mem_univ i)).trans
        (hx.2.trans (by linarith : 1-ε ≤ 1+ε))
    rw [Set.indicator_of_mem (Set.mem_preimage.mpr hq),Set.indicator_of_mem hx]
    change (if (∑ i, x i) ≤ 1-ε then _ else _) = _
    split
    case isFalse h => exact (h hx.2).elim
    congr 1
    rw [← integral_indicator measurableSet_Icc,← integral_indicator measurableSet_Ici]
    congr 1
    funext s
    unfold ins
    by_cases h : s ∈ Set.Icc 0 (1+ε)
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (Set.mem_Ici.mpr h.1)]
      rw [show sliceInsert (n+1) m s x.ofLp = m.insertNth s x.ofLp from sliceInsert_eq_insertNth m s x]
      <;> rfl
    rw [Set.indicator_of_notMem h]
    by_cases h' : s ∈ Set.Ici 0
    · rw [Set.indicator_of_mem h']
      rw [show sliceInsert (n+1) m s x.ofLp = m.insertNth s x.ofLp from sliceInsert_eq_insertNth m s x]
      symm
      by_contra hn
      have hh := hs hn
      have hle := single_le_sum (f := fun j => ((m.insertNth s x.ofLp : Fin (n+1) → ℝ)) j)
        (fun j _ => hh.1 j) (mem_univ m)
      exact h ⟨h',by simpa only [Fin.insertNth_apply_same] using hle.trans hh.2⟩
    · rw [Set.indicator_of_notMem h']
  · rw [Set.indicator_of_notMem hx]
    by_cases hq : e.symm x ∈ Q
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hq)]
      change (if (∑ i, x i) ≤ 1-ε then _ else _) = 0
      exact if_neg (fun h => hx ⟨hq.1,h⟩)
    · rw [Set.indicator_of_notMem (show x ∉ e.symm ⁻¹' Q from hq)]

def marginal {n : ℕ} (T : Finset ℕ) (a t : ℕ → ℝ) (m : Fin (n+1))
    (F : EuclideanSpace ℝ (Fin (n+1)) → ℝ) (x : Fin n → ℝ) :=
  ∑ j ∈ T, F (ins m x (t j)) * a j

lemma splitSum {n : ℕ} (T : Finset ℕ) (m : Fin (n+1)) (f : (Fin (n+1) → ℕ) → ℝ) :
    (∑ r ∈ Fintype.piFinset (fun _ : Fin (n+1) => T), f r) =
    ∑ d ∈ Fintype.piFinset (fun _ : Fin n => T), ∑ j ∈ T, f (m.insertNth j d) := by
  rw [← sum_product']
  symm
  refine sum_bij (fun p _ => m.insertNth p.2 p.1) ?_ ?_ ?_ (by intros; rfl)
  · intro p hp
    obtain ⟨hd,hj⟩ := mem_product.mp hp
    apply Fintype.mem_piFinset.mpr
    intro i
    refine Fin.succAboveCases m ?_ ?_ i
    · simpa using hj
    · intro l
      simpa using Fintype.mem_piFinset.mp hd l
  · intro p _ q _ h
    obtain ⟨h1,h2⟩ := Fin.insertNth_inj.mp h
    exact Prod.ext h2 h1
  · intro r hr
    refine ⟨(m.removeNth r,r m),mem_product.mpr ⟨Fintype.mem_piFinset.mpr
      (fun i => Fintype.mem_piFinset.mp hr (m.succAbove i)), Fintype.mem_piFinset.mp hr m⟩,?_⟩
    exact Fin.insertNth_self_removeNth _ _

lemma term (x y u v p S : ℝ) (n : ℕ) :
    x*y / (v*(u*p)) / S^(n+2) =
      (y*(1/v/S)) * (x*(1/u/S)) * ((1/p)/S^n) := by
  simp only [pow_add,div_eq_mul_inv,mul_inv_rev,one_mul,inv_pow]
  ring

lemma gridIdentity {n : ℕ} (m : Fin (n+1)) (T : Finset ℕ) (ht : ∀ i ∈ T, 1 ≤ i)
    (R S ε : ℝ) (hR : 1 < R) (F : EuclideanSpace ℝ (Fin (n+1)) → ℝ) :
    (∑ r ∈ Fintype.piFinset (fun _ : Fin (n+1) => T) with
      (∏ i ∈ univ.erase m, (r i : ℝ)) ≤ R ^ (1-ε),
    ∑ a ∈ T,
      F (WithLp.toLp 2 (fun i => node R (r i))) *
      F (WithLp.toLp 2 (fun i => node R (Function.update r m a i))) /
      (((a.totient:ℝ)) * ∏ i, ((r i).totient:ℝ))) / S^(n+2) =
    ∑ d ∈ Fintype.piFinset (fun _ : Fin n => T),
      (if (∑ i, node R (d i)) ≤ 1-ε then
        marginal T (wt S) (node R) m F (fun i => node R (d i)) ^ 2 else 0) *
        ∏ i, wt S (d i) := by
  classical
  rw [sum_filter,splitSum T m,sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hp (i) : (0:ℝ) < d i := by exact_mod_cast (show 0 < d i from ht _ (Fintype.mem_piFinset.mp hd i))
  have cut (j : ℕ) : (∏ i ∈ univ.erase m, (((m.insertNth j d : Fin (n+1) → ℕ) i : ℕ):ℝ)) ≤ R^(1-ε) ↔
      (∑ i, node R (d i)) ≤ 1-ε := by
    have eq : (∏ i ∈ univ.erase m, (((m.insertNth j d : Fin (n+1) → ℕ) i : ℕ):ℝ)) = ∏ i, (d i:ℝ) := by
      let g := fun i => if i = m then (1:ℝ) else ((m.insertNth j d : Fin (n+1) → ℕ) i:ℝ)
      have hh := Fin.prod_univ_succAbove g m
      rw [← mul_prod_erase _ g (mem_univ m)] at hh
      simp only [g, if_true, one_mul, Fin.succAbove_ne, if_false,Fin.insertNth_apply_succAbove] at hh
      rw [← hh]
      exact prod_congr rfl fun i hi => (if_neg (mem_erase.mp hi).1).symm
    rw [eq,← Real.log_le_log_iff (prod_pos (fun i _ => hp i)) (by positivity),
      Real.log_prod (fun i _ => (hp i).ne'),Real.log_rpow (by linarith)]
    unfold node
    rw [← sum_div,div_le_iff₀ (Real.log_pos hR)]
  have ev (j : ℕ) : WithLp.toLp 2 (fun i => node R ((m.insertNth j d : Fin (n+1) → ℕ) i)) =
      ins m (fun i => node R (d i)) (node R j) := by
    ext i
    refine Fin.succAboveCases m ?_ ?_ i <;> simp [ins]
  have up (j a : ℕ) : Function.update (m.insertNth j d : Fin (n+1) → ℕ) m a = m.insertNth a d := by
    rw [← Fin.insertNth_removeNth,Fin.removeNth_insertNth]
  have den (j : ℕ) : (∏ i, (((m.insertNth j d : Fin (n+1) → ℕ) i).totient:ℝ)) =
      (j.totient:ℝ) * ∏ i, ((d i).totient:ℝ) := by
    rw [Fin.prod_univ_succAbove _ m]
    simp
  simp_rw [cut,up,ev,den]
  split
  · rename_i h
    simp only [if_pos h,marginal,pow_two,sum_mul_sum,sum_div,sum_mul,mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
    unfold wt
    rw [prod_div_distrib,prod_div_distrib,prod_const_one,prod_const,card_univ,Fintype.card_fin]
    exact term _ _ _ _ _ _ _
  · rename_i h
    simp [h]

lemma single {n : ℕ} (hn : 0 < n) (m : Fin (n+1)) (δ θ ε : ℝ)
    (hb : 0 < θ/2-δ) (he : 0 ≤ ε)
    (F : EuclideanSpace ℝ (Fin (n+1)) → ℝ) (hf : Continuous F)
    (hs : Function.support F ⊆ enlargedSimplex (n+1) ε)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |F x| ≤ M) :
    let T := fun N => gridAxis N δ θ ε
    let a := fun N => wt (gridScale N δ θ)
    let t := fun N => node (radius N δ θ)
    Tendsto (fun N => ∑ d ∈ Fintype.piFinset (fun _ : Fin n => T N),
      (if (∑ i, t N (d i)) ≤ 1-ε then
        marginal (T N) (a N) (t N) m F (fun i => t N (d i)) ^ 2 else 0) *
        ∏ i, a N (d i)) atTop (𝓝 (jEps (n+1) ε m F)) := by
  intro T a t
  obtain ⟨ht,hcdf,ha⟩ := axisProps δ θ ε hb he
  let c := 1+ε
  have hc : 0 < c := by unfold c; linarith
  let f := fun N (x : Fin n → ℝ) => if (∑ i, x i) ≤ 1-ε then
      marginal (T N) (a N) (t N) m F x ^ 2 else 0
  let g := fun x : Fin n → ℝ => if (∑ i, x i) ≤ 1-ε then
      (∫ s in Set.Icc 0 c, F (ins m x s))^2 else 0
  rw [← sliceInt m ε he F hs]
  refine Gaps246.product_grid_quadrature T a t c hc ht hcdf f g ((M*(c+1))^2) (sq_nonneg _) ?_ ?_
  · filter_upwards [ht,ha.eventually (gt_mem_nhds (show 1+ε < c+1 by unfold c; linarith))] with N hN htot
    intro x _
    unfold f
    split
    · rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      unfold marginal
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_of_lt htot) hM)
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have hj' : 0 ≤ a N j := (hN.1 j hj).1
      rw [abs_mul,abs_of_nonneg hj']
      exact mul_le_mul_of_nonneg_right (hbound _) hj'
    · simpa only [abs_zero] using sq_nonneg (M*(c+1))
  · filter_upwards [ae_sum_ne hn (1-ε)] with x hx
    intro _ y hy
    have hy' : Tendsto (fun N => ∑ i, y N i) atTop (𝓝 (∑ i, x i)) :=
      tendsto_finsetSum _ fun i _ => tendsto_pi_nhds.mp hy i
    rcases lt_or_gt_of_ne hx with h|h
    · have hlim : Tendsto (fun N => marginal (T N) (a N) (t N) m F (y N)) atTop
          (𝓝 (∫ s in Set.Icc 0 c, F (ins m x s))) := by
        have hq := Gaps246.product_grid_quadrature T a t c hc ht hcdf
          (fun N (z : Fin 1 → ℝ) => F (ins m (y N) (z 0)))
          (fun z => F (ins m x (z 0))) M hM (Eventually.of_forall fun _ _ _ => hbound _)
          (Eventually.of_forall fun z _ u hu => (hf.tendsto _).comp (ins_lim m hy (tendsto_pi_nhds.mp hu 0)))
        rw [oneInt c (fun s => F (ins m x s))] at hq
        refine hq.congr' (Eventually.of_forall fun N => ?_)
        exact oneAxis (T N) (a N) (t N) (fun s => F (ins m (y N) s))
      unfold g
      rw [if_pos h.le]
      refine (hlim.pow 2).congr' ?_
      filter_upwards [hy'.eventually (gt_mem_nhds h)] with N hN
      exact (if_pos (le_of_lt hN)).symm
    · unfold g
      rw [if_neg h.not_ge]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hy'.eventually (lt_mem_nhds h)] with N hN
      exact (if_neg (not_le_of_gt hN)).symm
end
end GridEval
open GridEval
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4000 in
theorem solution
    (ε θ : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (ht : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hh : θ < 1 / 2) (hr : 1 + ε < 1 / θ)
    (F : EuclideanSpace ℝ (Fin 50) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) F)
    (hs : Function.support F ⊆ enlargedSimplex 50 ε)
    (δ : ℝ) (hd : δ ∈ Set.Ioo (0 : ℝ) (θ / 2))
    : Tendsto (fun N : ℕ => gridPrime 50 N δ θ ε F / gridScale N δ θ ^ 51)
        atTop (𝓝 (∑ m, jEps 50 ε m F)) := by
  classical
  have hb : 0 < θ/2-δ := sub_pos.mpr hd.2
  have hc : IsCompact (enlargedSimplex 50 ε) := EuclideanSpace.isCompact_scaledStdSimplex
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hbound : ∀ x, |F x| ≤ |M| := by
    intro x
    by_cases hz : F x = 0
    · simp [hz]
    simpa only [Real.norm_eq_abs] using (hM x (hs hz)).trans (le_abs_self _)
  have hl := tendsto_finsetSum (univ : Finset (Fin 50)) (fun m _ =>
    GridEval.single (n := 49) (by decide) m δ θ ε hb he F hf.continuous hs |M| (abs_nonneg _) hbound)
  refine hl.congr' ?_
  filter_upwards [(eventually_gt_atTop (1:ℝ)).natCast_atTop] with N hN
  have hr' : 1 < radius N δ θ := Real.one_lt_rpow hN hb
  unfold gridPrime
  dsimp only
  rw [sum_div]
  refine sum_congr rfl fun m _ => ?_
  exact (gridIdentity (n := 49) m (gridAxis N δ θ ε)
    (fun i hi => (mem_Icc.mp (mem_filter.mp hi).1).1)
    (radius N δ θ) (gridScale N δ θ) ε hr' F).symm
