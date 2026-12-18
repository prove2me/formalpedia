-- Prove2me | solution 1 for SimpleDynMech.coordinate_cut_replacement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:24:21.735483+00:00
-- url     : https://prove2.me/submissions/f047b207-a43c-4417-9906-ffec08499d9c

import Theorems.hex_3c.hex_42.Thm_SimpleDynMech_cut_compact
import Theorems.hex_82.hex_94.Thm_SimpleDynMech_objective_limit
import Theorems.hex_a0.hex_a9.Thm_SimpleDynMech_objective_affine
import Theorems.hex_72.hex_32.Thm_NonsmoothNewton_Shared_isCompact_convexHull_of_isCompact_finiteDimensional
open SimpleDynMech MeasureTheory Set Filter
open scoped Topology
private abbrev D := Icc (0:ℝ) 1
private abbrev Arr := ℕ → ℝ → ℝ
private abbrev valid (f : ℝ → ℝ) := MonotoneOn f D ∧ MapsTo f D D
private abbrev good (m : Market) (r : Arr) := ∀ t < m.T, valid (r t)
private theorem smono (a : ℝ) (b : Bool) : Monotone (singleStep a b) := by
  intro x y h
  cases b <;> simp only [singleStep,Bool.false_eq_true,if_false,if_true] <;> split_ifs <;> linarith

private theorem srange (a : ℝ) (b : Bool) (x : ℝ) :
    singleStep a b x ∈ ({0,1} : Set ℝ) := by
  cases b <;> simp [singleStep] <;> grind

private theorem validS (a : ℝ) (b : Bool) : MapsTo (singleStep a b) D D := by
  intro x _
  rcases srange a b x with h|h <;> simp_all [D]

private theorem levelCut {f : ℝ → ℝ} (hm : MonotoneOn f D) (z : ℝ) :
    ∃ a ∈ D, ∃ b : Bool, ∀ x ∈ D, singleStep a b x = if z ≤ f x then 1 else 0 := by
  classical
  let s := {x : ℝ | x ∈ D ∧ z ≤ f x}
  by_cases hn : s.Nonempty
  · have hbd : BddBelow s := ⟨0,fun x hx => hx.1.1⟩
    let a := sInf s
    have ha : a ∈ D := ⟨le_csInf hn (fun x hx => hx.1.1),by
      obtain ⟨v,hv⟩ := hn
      exact (csInf_le hbd hv).trans hv.1.2⟩
    refine ⟨a,ha,decide (¬ z ≤ f a),?_⟩
    intro x hx
    rcases lt_trichotomy x a with hl|he|hg
    · have hh : ¬ z ≤ f x := fun hh => hl.not_ge (csInf_le hbd (show x ∈ s from ⟨hx,hh⟩))
      by_cases h : z ≤ f a <;> simp [singleStep,h,hl.not_ge,hl.not_gt,hh]
    · subst x
      by_cases h : z ≤ f a <;> simp [singleStep,h]
    · obtain ⟨y,hy,hyx⟩ := exists_lt_of_csInf_lt hn hg
      have hh := hy.2.trans (hm hy.1 hx hyx.le)
      by_cases h : z ≤ f a <;> simp [singleStep,h,hg,hg.le,hh]
  · refine ⟨1,by simp [D],true,?_⟩
    intro x hx
    have h : ¬ z ≤ f x := fun hh => hn ⟨x,hx,hh⟩
    simp [singleStep,h,hx.2.not_gt]

private theorem sparse {k : ℕ} {B : Set ((Fin k → ℝ) × ℝ)} {z : (Fin k → ℝ) × ℝ}
    (hz : z ∈ convexHull ℝ B)
    (hopt : ∀ y ∈ convexHull ℝ B, y.1 = z.1 → y.2 ≤ z.2) :
    ∃ n ≤ k+1, ∃ (p : Fin n → (Fin k → ℝ) × ℝ) (w : Fin n → ℝ),
      (∀ i, p i ∈ B) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • p i = z := by
  classical
  obtain ⟨ι,inst,p,w,hp,hi,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hz
  have hd : Module.finrank ℝ ((Fin k → ℝ) × ℝ) = k+1 := by simp [Module.finrank_prod,Module.finrank_pi]
  have hc := hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (range p))) 1)
  rw [hd] at hc
  have hn : Fintype.card ι ≤ k+1 := by
    by_contra! hh
    have hcard : Fintype.card ι = (k+1)+1 := by omega
    let A : AffineBasis ι ℝ ((Fin k → ℝ) × ℝ) :=
      ⟨p, hi, hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (hd ▸ hcard)⟩
    have hzint : z ∈ interior (convexHull ℝ (range A)) := by
      rw [A.interior_convexHull]
      intro i
      have H := A.coord_apply_combination_of_mem (Finset.mem_univ i) hs
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at H
      change A.coord i (∑ j, w j • p j) = _ at H
      rw [he] at H
      exact H.symm ▸ hw i
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzint)
    let y : (Fin k → ℝ) × ℝ := (z.1,z.2+ε/2)
    have hy : y ∈ Metric.ball z ε := by
      simp [y,Metric.mem_ball,Prod.dist_eq,Real.dist_eq,abs_of_pos hε,hε,half_lt_self]
    have bad := hopt y (convexHull_mono (show range A ⊆ B from hp) (hball hy)) rfl
    dsimp [y] at bad
    linarith
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,hn,p ∘ e,w ∘ e,fun i => hp ⟨_,rfl⟩,fun i => (hw _).le,?_,?_⟩
  · exact (e.sum_comp w).trans hs
  · exact (e.sum_comp (fun i => w i • p i)).trans he

private theorem singleMix (a : ℝ) (ha : a ∈ D) (b : Bool) : CutMixture 1 (singleStep a b) := by
  refine ⟨fun _ => a,fun _ => b,fun _ => 1,fun _ => ha,by simp,by simp,by simp⟩

private theorem mixValid {s : ℕ} {f : ℝ → ℝ} (hm : CutMixture s f) : valid f := by
  obtain ⟨a,b,w,ha,hw,hs,he⟩ := hm
  constructor
  · intro x hx y hy hxy
    rw [he x hx,he y hy]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (smono _ _ hxy) (hw i))
  · intro x hx
    rw [he x hx]
    exact ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) ((validS _ _ hx).1)),
      (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (hw i) ((validS _ _ hx).2))).trans hs.le⟩

private theorem monoMix {n N : ℕ} {f : ℝ → ℝ} (hm : CutMixture n f) (hle : n ≤ N) : CutMixture N f := by
  induction N,hle using Nat.le_induction with
  | base => exact hm
  | succ j _ ih =>
    obtain ⟨a,b,w,ha,hw,hs,he⟩ := ih
    exact ⟨Fin.cons 0 a,Fin.cons false b,Fin.cons 0 w,Fin.cases (by simp) (by simpa using ha),
      Fin.cases (by simp) (by simpa using hw),by simpa [Fin.sum_univ_succ] using hs,
      fun x hx => by simpa [Fin.sum_univ_succ] using he x hx⟩

private theorem grid {f : ℝ → ℝ} (hm : MonotoneOn f D) (hb : MapsTo f D D) :
    ∃ (F : (n : ℕ) → Fin (n+1) → ℝ → ℝ) (w : ℕ → ℝ),
      (∀ n i, CutMixture 1 (F n i)) ∧ (∀ n, 0 ≤ w n) ∧ (∀ n, ∑ _i : Fin (n+1), w n = 1) ∧
      ∀ x ∈ D, Tendsto (fun n => ∑ i, w n * F n i x) atTop (𝓝 (f x)) := by
  classical
  choose a ha b he using fun (z : ℝ) => levelCut hm z
  let c (n : ℕ) (i : Fin (n+1)) := ((i.val+1 : ℕ):ℝ)/(n+1:ℝ)
  let F (n : ℕ) (i : Fin (n+1)) := singleStep (a (c n i)) (b (c n i))
  let w (n : ℕ) := ((n+1 : ℝ))⁻¹
  let g (n : ℕ) (x : ℝ) := ∑ i, w n * F n i x
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have hsum (n : ℕ) : ∑ _i : Fin (n+1), w n = 1 := by simp [w,ne_of_gt (show (0:ℝ) < n+1 by positivity)]
  refine ⟨F,w,fun n i => singleMix _ (ha _) _,hw,hsum,?_⟩
  intro x hx
  have ge (n : ℕ) : g n x = w n * ⌊(n+1:ℝ) * f x⌋₊ := by
    let k := ⌊(n+1:ℝ) * f x⌋₊
    have hk : k ≤ n+1 := by
      apply Nat.floor_le_of_le
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left (hb hx).2 (show (0:ℝ) ≤ n+1 by positivity)]
    have hh (i : Fin (n+1)) : F n i x = if i.val < k then 1 else 0 := by
      unfold F
      rw [he _ x hx]
      congr 1
      apply propext
      change ((i.val+1 : ℕ):ℝ)/(n+1:ℝ) ≤ f x ↔ i.val + 1 ≤ k
      rw [div_le_iff₀ (by positivity),Nat.le_floor_iff (mul_nonneg (by positivity) (hb hx).1),mul_comm]
    simp only [g,hh,← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then (1:ℝ) else 0)]
    have hfilter : (Finset.range (n+1)).filter (fun j => j < k) = Finset.range k := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    simp [← Finset.sum_filter,hfilter,k]
  change Tendsto (fun n => g n x) _ _
  simp_rw [ge]
  have hlow (n : ℕ) : f x - w n ≤ w n * (⌊(n+1:ℝ)*f x⌋₊:ℝ) := by
    unfold w
    rw [inv_mul_eq_div,le_div_iff₀ (by positivity),sub_mul,inv_mul_cancel₀ (by positivity)]
    linarith [Nat.lt_floor_add_one ((n+1:ℝ)*f x)]
  have hhi (n : ℕ) : w n * (⌊(n+1:ℝ)*f x⌋₊:ℝ) ≤ f x := by
    unfold w
    rw [inv_mul_eq_div,div_le_iff₀ (by positivity),mul_comm (f x)]
    exact Nat.floor_le (mul_nonneg (by positivity) (hb hx).1)
  have hw0 : Tendsto w atTop (𝓝 0) := by
    apply Filter.Tendsto.inv_tendsto_atTop
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using (tendsto_const_nhds (x := f x)).sub hw0) tendsto_const_nhds hlow hhi


private def patch (r : Arr) (s : ℕ) (f : ℝ → ℝ) : Arr := fun t => if t = s then f else r t
private theorem patchGood {m : Market} {r : Arr} (hr : good m r) (s : ℕ) {f : ℝ → ℝ} (hf : valid f) :
    good m (patch r s f) := by
  intro t ht
  by_cases h : t = s
  · simpa only [patch,if_pos h] using hf
  · simpa only [patch,if_neg h] using hr t ht

private noncomputable def moment (k : ℕ) (m : Market) (s : ℕ) (r : Arr) (f : ℝ → ℝ) : (Fin k → ℝ) × ℝ :=
  (fun _ => allocationSold m (patch r s f),allocationRevenue m (patch r s f))

private theorem momCont {m : Market} {r : Arr} (k s : ℕ) (hr : good m r) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hf : ∀ n, valid (f n)) (hl : ∀ x ∈ D, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => moment k m s r (f n)) atTop (𝓝 (moment k m s r g)) := by
  have h := objective_limit m (fun n => patch r s (f n)) (patch r s g) (fun n => patchGood hr s (hf n)) (by
    intro t ht v hv
    by_cases h : t = s <;> simp [patch,h,hl v hv])
  exact (tendsto_pi_nhds.mpr (fun _ => h.1)).prodMk_nhds h.2

private theorem momAffine {m : Market} {r : Arr} (k s n : ℕ) (hr : good m r)
    (F : Fin n → ℝ → ℝ) (w : Fin n → ℝ) (hs : ∑ i, w i = 1) (hF : ∀ i, valid (F i)) :
    moment k m s r (fun x => ∑ i, w i * F i x) = ∑ i, w i • moment k m s r (F i) := by
  have h := objective_affine m s n (patch r s (fun x => ∑ i, w i * F i x)) (fun i => patch r s (F i)) w hs (fun i => patchGood hr _ (hF i)) (by intro i j hj h v hv; simp [patch,h]) (by simp [patch])
  apply Prod.ext
  · ext i
    simpa [moment,Prod.fst_sum,Finset.sum_apply] using h.1
  · simpa [moment,Prod.snd_sum] using h.2

theorem solution (m : Market) (k s : ℕ) (hs : s < m.T) (r : ℕ → ℝ → ℝ)
    (hr : ∀ t < m.T, MonotoneOn (r t) (Icc (0:ℝ) 1) ∧ MapsTo (r t) (Icc (0:ℝ) 1) (Icc (0:ℝ) 1)) :
    ∃ R : ℕ → ℝ → ℝ, (∀ t, t ≠ s → R t = r t) ∧ CutMixture (k+1) (R s) ∧
      (∀ _ : Fin k, allocationSold m R ≤ allocationSold m r) ∧ allocationRevenue m r ≤ allocationRevenue m R := by
  classical
  let P := moment k m s r
  let B := {z | ∃ f, CutMixture 1 f ∧ P f = z}
  have hB : IsCompact B := by
    apply isCompact_iff_isSeqCompact.mpr
    intro z hz
    choose f hf he using hz
    obtain ⟨g,φ,hφ,hg,hl⟩ := cut_compact 1 1 (fun n _ => f n) (fun n _ => hf n)
    refine ⟨P (g 0),⟨g 0,hg 0,rfl⟩,φ,hφ,?_⟩
    change Tendsto (fun n => z (φ n)) _ _
    simp only [← he]
    exact momCont k s hr (fun n => f (φ n)) (g 0) (fun n => mixValid (hf _)) (hl 0)
  let C := convexHull ℝ B
  have hC : IsCompact C := NonsmoothNewton.Shared.isCompact_convexHull_of_isCompact_finiteDimensional hB
  have hmem : P (r s) ∈ C := by
    obtain ⟨F,w,hF,hw,hsum,hl⟩ := grid (hr s hs).1 (hr s hs).2
    let g n x := ∑ i, w n * F n i x
    have hgm (n) : valid (g n) := by
      constructor
      · intro x hx y hy hxy
        exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ((mixValid (hF n i)).1 hx hy hxy) (hw n))
      · intro x hx
        exact ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hw n) ((mixValid (hF n i)).2 hx).1),
          (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (hw n) ((mixValid (hF n i)).2 hx).2)).trans (hsum n).le⟩
    apply hC.isClosed.mem_of_tendsto (momCont k s hr g _ hgm hl)
    apply Eventually.of_forall
    intro n
    rw [momAffine k s (n+1) hr (F n) (fun _ => w n) (hsum n) (fun i => mixValid (hF n i))]
    exact (convex_convexHull ℝ B).sum_mem (fun i _ => hw n) (hsum n) (fun i _ => subset_convexHull ℝ B ⟨_,hF n i,rfl⟩)
  let A := C ∩ {z | ∀ i, z.1 i ≤ (P (r s)).1 i}
  have hA : IsCompact A := hC.inter_right (by
    simp only [ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_le ((continuous_apply i).comp continuous_fst) continuous_const))
  have hbase : P (r s) ∈ A := ⟨hmem,fun _ => le_rfl⟩
  obtain ⟨z,hz,hm⟩ := hA.exists_isMaxOn ⟨_,hbase⟩ continuous_snd.continuousOn
  obtain ⟨n,hn,p,w,hp,hw,hsum,he⟩ := sparse hz.1 (fun y hy eq => hm ⟨hy,fun i => eq ▸ hz.2 i⟩)
  choose f hf hpf using fun i => hp i
  let g x := ∑ i, w i * f i x
  have hpg : P g = z := by
    dsimp only [P,g]
    rw [momAffine k s n hr f w hsum (fun i => mixValid (hf i))]
    exact (Finset.sum_congr rfl (fun i _ => congrArg (fun y => w i • y) (hpf i))).trans he
  have hmix : CutMixture (k+1) g := by
    apply monoMix _ hn
    choose a b u ha hu hsum' hfun using hf
    refine ⟨fun i => a i 0,fun i => b i 0,w,fun i => ha i 0,hw,hsum,?_⟩
    intro x hx
    apply Finset.sum_congr rfl
    intro i _
    have hh : u i 0 = 1 := by simpa using hsum' i
    simp [hfun i x hx,hh]
  have hid : patch r s (r s) = r := by funext t; by_cases h : t=s <;> simp [patch,h]
  refine ⟨patch r s g,fun t ht => by simp [patch,ht],by simpa [patch] using hmix,?_,?_⟩

  · intro i
    have h := hz.2 i
    rw [← hpg] at h
    simpa [P,moment,hid] using h
  · have h := hm hbase
    rw [← hpg] at h
    simpa [P,moment,hid] using h
