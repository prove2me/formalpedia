-- Prove2me | solution 1 for ExPostPrivacy.whitehouse_theorem_5_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:36:38.36546+00:00
-- url     : https://prove2.me/submissions/1e6d64a2-2bff-4b9d-9aeb-b55025d6133f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_2f.hex_b8.Thm_ExPostPrivacy_selected_prefix_density
import Theorems.hex_db.hex_a1.Thm_ExPostPrivacy_jump_hit_mass
import Theorems.hex_15.hex_8a.Thm_ExPostPrivacy_whitehouse_theorem_D_1
import Definitions.hex_43.hex_01.Def_ExPostPrivacy_Reduced

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

open ExPostPrivacy
private def markAt (k : ℕ) (z : Marks) : ℝ × ℝ :=
  if h : k < z.1 then z.2 ⟨k,h⟩ else 0

private theorem marks_meas {Y : Type} [MeasurableSpace Y] {f : Marks → Y}
    (h : ∀ n, Measurable (fun x : Fin n → ℝ × ℝ => f ⟨n,x⟩)) : Measurable f := by
  intro A hA
  apply MeasurableSpace.measurableSet_iInf.mpr
  exact fun n => h n hA

private theorem jumps_meas (η U : ℝ) :
    Measurable (fun p : ℝ≥0 × JumpSeed => jumps η U p.1 p.2) := by
  have hm (k : ℕ) : Measurable (markAt k) := by
    apply marks_meas
    intro n
    by_cases h : k < n
    · simpa [markAt,h] using measurable_pi_apply (⟨k,h⟩ : Fin n) (X := fun _ => ℝ × ℝ)
    · simp [markAt,h,measurable_const]
  have hn : Measurable (fun z : Marks => z.1) := marks_meas (fun _ => measurable_const)
  let f (n : ℕ) (p : ℝ≥0 × JumpSeed) := p.2.1 + ∑ i : Fin n,
    let r := jumpTime η U (markAt i.val p.2.2).1
    if r ≤ p.1 then r * (markAt i.val p.2.2).2 else 0
  have hf (n : ℕ) : Measurable (f n) := by
    apply Measurable.add measurable_snd.fst
    apply Finset.measurable_fun_sum
    intro i _
    have hz : Measurable (fun p : ℝ≥0 × JumpSeed => markAt i.val p.2.2) := (hm i.val).comp measurable_snd.snd
    have hr : Measurable (fun p : ℝ≥0 × JumpSeed => jumpTime η U (markAt i.val p.2.2).1) :=
      measurable_const.mul (hz.fst.mul measurable_const).exp
    exact Measurable.ite (measurableSet_le hr measurable_fst.coe_nnreal_real)
      (hr.mul hz.snd) measurable_const
  have h : Measurable (fun p : ℕ × (ℝ≥0 × JumpSeed) => f p.1 p.2) :=
    measurable_from_prod_countable_right hf
  have hh : Measurable (fun p : ℝ≥0 × JumpSeed => f p.2.2.1 p) :=
    h.comp ((hn.comp measurable_snd.snd).prodMk measurable_id)
  convert hh using 1
  funext p
  unfold jumps f
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [markAt,dif_pos i.isLt]

private theorem first_meas {X Y : Type} [MeasurableSpace Y] (G : Trials X Y)
    (x : X) (n : ℕ) : MeasurableSet (G.first x n) := by
  have hhit (i : ℕ) : MeasurableSet {z | G.hit x z i} := by
    have hs : Measurable (fun z : RandomTrial Y => G.scale i z.1) :=
      (G.meas i).comp measurable_fst
    exact measurableSet_le (measurable_const.add
      ((jumps_meas G.η G.U).comp (hs.prodMk measurable_snd.fst)))
      (((G.score_meas i x).comp ((measurable_pi_apply i).comp measurable_fst)).add
        ((measurable_const.mul hs.coe_nnreal_real).mul
          ((measurable_pi_apply i).comp measurable_snd.snd)))
  refine (hhit n).inter (show MeasurableSet {z | ∀ i < n, ¬ G.hit x z i} from ?_)
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (hhit i).compl

private theorem release_apply {X Y : Type} [MeasurableSpace Y] (G : Trials X Y)
    (M : X → Measure (ℕ → Y)) (ν : Measure (ℕ → ℝ)) (x : X)
    {A : Set (ℕ × (ℕ → Y))} (hA : MeasurableSet A) :
    G.release M ν x A = G.experiment M ν x
      (⋃ n, {z : RandomTrial Y | (n, clip n z.1) ∈ A} ∩ G.first x n) := by
  have hm (n : ℕ) : Measurable (fun z : RandomTrial Y => (n,clip n z.1)) :=
    measurable_const.prodMk (measurable_pi_lambda _ fun i =>
      (measurable_pi_apply (min i n)).comp measurable_fst)
  have hd : Pairwise (Function.onFun Disjoint
      (fun n => {z : RandomTrial Y | (n,clip n z.1) ∈ A} ∩ G.first x n)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hz hz'
    rcases lt_or_gt_of_ne hij with h|h
    · exact hz'.2.2 i h hz.2.1
    · exact hz.2.2 j h hz'.2.1
  rw [Trials.release, Measure.sum_apply _ hA,
    measure_iUnion hd (fun n => (hm n hA).inter (first_meas G x n))]
  apply tsum_congr
  intro n
  rw [Measure.map_apply (hm n) hA, Measure.restrict_apply (hm n hA)]
  rfl




theorem solution {X Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (adj : X → X → Prop) (M : X → Measure (ℕ → Y)) (hm : ∀ x, IsProbabilityMeasure (M x))
    (G : Trials X Y) (hs : G.sensitive adj) (ν : Measure (ℕ → ℝ)) (hn : Fresh ν) :
    let L := G.release M ν
    (∀ x, L x Set.univ ≤ 1) ∧
    ∀ x x', adj x x' → ∀ᵐ y ∂(L x),
      ENNReal.ofReal (Real.exp (-G.price y.1 y.2)) *
        (prefixLaw M y.1 x').rnDeriv (prefixLaw M y.1 x) y.2 ≤
          (L x').rnDeriv (L x) y := by
  have ht (x : X) : Pairwise (Function.onFun Disjoint (G.first x)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hz hz'
    rcases lt_or_gt_of_ne hij with h|h
    · exact hz'.2 i h hz.1
    · exact hz.2 j h hz'.1
  have hc (x : X) (n : ℕ) (w v : ℕ → Y) (z : JumpSeed × (ℕ → ℝ))
      (h : clip n w = clip n v) :
      ((w,z) ∈ G.first x n ↔ (v,z) ∈ G.first x n) := by
    have hh (i : ℕ) (hi : i ≤ n) : w i = v i := by
      simpa [clip,min_eq_left hi] using congrFun h i
    have hk (i : ℕ) (hi : i ≤ n) : G.hit x (w,z) i ↔ G.hit x (v,z) i := by
      have hu := G.past i w v (fun j hj => hh j (hj.le.trans hi))
      simp only [Trials.hit,hu,hh i hi]
    exact and_congr (hk n le_rfl) (forall_congr' fun i =>
      forall_congr' fun hi => not_congr (hk i hi.le))
  rcases isEmpty_or_nonempty X with h|h
  · exact ⟨fun x => isEmptyElim x,fun x => isEmptyElim x⟩
  obtain ⟨w⟩ := nonempty_of_isProbabilityMeasure (M (Classical.choice h))
  have hu : G.η ≤ G.U := (G.bounds 0 w).1.trans (G.bounds 0 w).2
  have hj := (whitehouse_theorem_D_1 G.η G.U G.floor_pos hu).1
  have hv := hn.1
  exact selected_prefix_density adj M hm ((jumpLaw G.η G.U).prod ν) (by infer_instance)
    id (G.first) (first_meas G) ht hc G.price
    (fun i => measurable_const.div (G.meas i).coe_nnreal_real)
    (jump_hit_mass adj G hs ν hn)
    Prod.mk (fun _ => measurable_const.prodMk measurable_id)
    Prod.fst Prod.snd measurable_fst measurable_snd
    (fun _ _ => rfl) (fun _ _ => rfl) (G.release M ν) (fun x _ h => release_apply G M ν x h)
