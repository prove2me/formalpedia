-- Prove2me | solution 1 for CatalanHashing.Dynamic.fsch_ps_stretch
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T17:30:09.950548+00:00
-- url     : https://prove2.me/submissions/10de7cb5-95e0-4575-933f-48112f53c4da

import Theorems.hex_c1.hex_ba.Thm_CatalanHashing_Dynamic_ps_service_deletion

open MeasureTheory CatalanHashing.Dynamic CatalanHashing.Dynamic.FairSojourn
open scoped ENNReal Classical
universe u

private theorem room_of_load {ι : Type*} [Fintype ι] {ε : ℝ} (hε : 0 < ε) (m : ℕ)
    [NeZero m] (len : ι → ℕ) (hl : (∑ z, (len z : ℝ)) ≤ (1 - ε) * m) : (∑ z, len z) < m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h : (∑ z, (len z : ℝ)) < m := by nlinarith [mul_pos hε hm]
  exact_mod_cast h

private theorem deleted_load {ι : Type*} [Fintype ι] (len : ι → ℕ) (y : ι) :
    (∑ z : {z : ι // z ≠ y}, (len z.val : ℝ)) ≤ ∑ z : ι, (len z : ℝ) := by
  rw [← Finset.subtype_univ (fun z : ι => z ≠ y), Finset.sum_subtype_eq_sum_filter (fun z => (len z : ℝ))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun z _ _ => Nat.cast_nonneg _)

private theorem measurable_canonical (m : ℕ) [NeZero m] : Measurable (canonical m) := by
  apply measurable_to_countable'
  intro j
  have hf : Measurable fun u : unitInterval => min ⌊(m : ℝ) * (u : ℝ)⌋₊ (m-1) := by fun_prop
  convert hf (measurableSet_singleton j.val) using 1
  ext u
  exact Fin.ext_iff

section Schedule
open FairSojourn
variable {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
private abbrev MR (Ω : Type*) [MeasurableSpace Ω] := {f : Ω → ℝ // Measurable f}
private def evalTags (xs : List (ι × MR Ω)) (w : Ω) : List (ι × ℝ) :=
  xs.map fun p => (p.1, p.2.val w)

private theorem mif {p : Ω → Prop} [DecidablePred p] {f g : Ω → β}
    (hf : Measurable f) (hs : MeasurableSet {w | p w}) (hg : Measurable g) :
    Measurable fun w => if p w then f w else g w := hf.ite hs hg

private theorem advance_m (fs : List (MR Ω)) (v d : MR Ω) :
    Measurable fun w => advance (v.val w) (d.val w) (fs.map fun f => f.val w) := by
  classical
  induction fs generalizing v d with
  | nil => exact v.property
  | cons f fs ih =>
    let k : ℝ := fs.length + 1
    let t : MR Ω := ⟨fun w => k * (f.val w - v.val w), measurable_const.mul (f.2.sub v.2)⟩
    have h := (mif (v.2.add (d.2.div_const k)) (measurableSet_le d.2 t.2)
      (ih f ⟨fun w => d.val w - t.val w, d.2.sub t.2⟩))
    simpa [advance, k, t] using mif (ih v d) (measurableSet_le f.2 v.2) h

private theorem insert_m (x : ι) (f : MR Ω) (xs : List (ι × MR Ω))
    (G : Ω → List (ι × ℝ) → β)
    (hg : ∀ ys : List (ι × MR Ω), Measurable fun w => G w (evalTags ys w)) :
    Measurable fun w => G w ((evalTags xs w).orderedInsert
      (fun a b : ι × ℝ => a.2 ≤ b.2) (x, f.val w)) := by
  classical
  induction xs generalizing G with
  | nil => exact hg [(x,f)]
  | cons p ps ih =>
    have htail := ih (fun w l => G w ((p.1,p.2.val w)::l))
      (fun ys => hg (p::ys))
    have both := mif (hg ((x,f)::p::ps)) (measurableSet_le f.2 p.2.property) htail
    convert both using 1
    funext w
    simp only [evalTags, List.map_cons, List.orderedInsert]
    split_ifs <;> rfl

private theorem fold_tags_m (len : ι → ℕ) (arr : ι → MR Ω) (order : List ι)
    (time v : MR Ω) (tags : List (ι × MR Ω)) (G : Ω → List (ι × ℝ) → β)
    (hg : ∀ l : List (ι × MR Ω), Measurable fun w => G w (evalTags l w)) :
    Measurable fun w => G w ((order.foldl (admitJob len (fun x => (arr x).val w))
      (⟨time.val w, v.val w, evalTags tags w⟩ : Clock ι)).finishes) := by
  induction order generalizing time v tags with
  | nil => exact hg tags
  | cons x xs ih =>
    let d : MR Ω := ⟨fun w => (arr x).val w - time.val w, (arr x).2.sub time.2⟩
    let fs := tags.map Prod.snd
    let nv : MR Ω := ⟨_, advance_m fs v d⟩
    let f : MR Ω := ⟨fun w => nv.val w + len x, nv.2.add measurable_const⟩
    have step := insert_m x f tags (fun w l => G w ((xs.foldl
      (admitJob len (fun y => (arr y).val w))
      (⟨(arr x).val w,nv.val w,l⟩ : Clock ι)).finishes))
      (fun ys => ih (arr x) nv ys)
    simpa [admitJob, evalTags, fs, f, nv, d, List.map_map, Function.comp_def] using step

end Schedule
set_option maxHeartbeats 1600000 in
private theorem tags_observe {ι : Type*} [Fintype ι] (m : ℕ) [NeZero m] (len : ι → ℕ)
    {β : Type*} [MeasurableSpace β] (f : List (ι × ℝ) → β) (hf : ∀ l : List (ι × MR (ι → unitInterval)), Measurable fun h => f (evalTags l h)) :
    Measurable fun h : ι → unitInterval => f (finishTags m len h) := by
  let C := ι → Fin m
  let B := ι → ι → Bool
  let homes (h : ι → unitInterval) : C := fun z => canonical m (h z)
  have hc : Measurable homes := measurable_pi_lambda _ (fun z =>
    (measurable_canonical m).comp (measurable_pi_apply z))
  let arr (x : ι) (h : ι → unitInterval) :=
    FairSojourn.arrival (FairSojourn.lapStart m len (homes h)) (h x)
  have ha (x : ι) : Measurable (arr x) :=
    ((measurable_of_finite (fun c : C => (cdist (FairSojourn.lapStart m len c) (c x) : ℝ))).comp hc).add
      ((measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply x))).fract)
  let cmp (h : ι → unitInterval) : B := fun x y => decide (arr x h ≤ arr y h)
  have hb : Measurable cmp := by
    apply measurable_pi_lambda
    intro x
    apply measurable_pi_lambda
    intro y
    have e (p : Prop) [Decidable p] : (if p then true else false) = decide p := by by_cases hp : p <;> simp [hp]
    simpa only [cmp, e] using (measurable_const (a := true)).ite
      (measurableSet_le (ha x) (ha y)) (measurable_const (a := false))
  let run (p : (ι → unitInterval) × B) :=
    let order := (Finset.univ : Finset ι).toList.mergeSort p.2
    let tags := (order.foldl (FairSojourn.admitJob len (fun y => arr y p.1))
      (⟨0,0,[]⟩ : FairSojourn.Clock ι)).finishes
    f tags
  have branch (cmp' : B) : Measurable (fun h : ι → unitInterval => run (h,cmp')) := by
    dsimp only [run]
    exact fold_tags_m len (fun x => ⟨arr x, ha x⟩) ((Finset.univ : Finset ι).toList.mergeSort cmp') ⟨fun _ => 0,measurable_const⟩ ⟨fun _ => 0,measurable_const⟩ []
      (fun _ l => f l) hf
  have hr : Measurable run := measurable_from_prod_countable_left branch
  change Measurable fun h : ι → unitInterval => run (h,cmp h)
  exact hr.comp (measurable_id.prodMk hb)

private theorem fold_perm {ι : Type*} (len : ι → ℕ) (arr : ι → ℝ) (order : List ι)
    (s : FairSojourn.Clock ι) :
    ((order.foldl (FairSojourn.admitJob len arr) s).finishes.map Prod.fst).Perm
      (order.reverse ++ s.finishes.map Prod.fst) := by
  induction order generalizing s with
  | nil => simp
  | cons x xs ih =>
    have h := List.perm_orderedInsert (fun a b : ι × ℝ => a.2 ≤ b.2)
      (x, (FairSojourn.admitJob len arr s x).virtualTime + len x) s.finishes
    have hp := h.map Prod.fst
    simpa [List.reverse_cons, List.append_assoc] using
      (ih (FairSojourn.admitJob len arr s x)).trans (hp.append_left xs.reverse)
private theorem unit_window (a b : ℝ) :
    volume {u : unitInterval | a ≤ u.val ∧ u.val < b} =
      ENNReal.ofReal (min 1 b - max 0 a) := by
  rw [unitInterval.volume_apply]
  have im : Subtype.val '' {u : unitInterval | a ≤ u.val ∧ u.val < b} =
      Set.Icc 0 1 ∩ Set.Ico a b := by
    ext u; constructor
    · rintro ⟨w,hw,rfl⟩; exact ⟨w.property,hw⟩
    · rintro ⟨hu,hw⟩; exact ⟨⟨u,hu⟩,hw,rfl⟩
  rw [im,← Real.volume_Ico,← Set.Ico_inter_Ico]
  apply measure_congr
  filter_upwards [(volume : Measure ℝ).ae_ne 1] with u hu
  apply propext
  change (u ∈ Set.Icc (0:ℝ) 1 ∩ Set.Ico a b) ↔ u ∈ Set.Ico 0 1 ∩ Set.Ico a b
  simp [Set.mem_Icc,Set.mem_Ico,lt_iff_le_and_ne,hu]

private theorem one_overlap (s l a b : ℝ) (hl : 0 < l) :
    (∫⁻ u : unitInterval, if a ≤ s + u.val*l ∧ s + u.val*l < b then (1:ℝ≥0∞) else 0) =
      ENNReal.ofReal (max 0 (min (s+l) b - max s a)) / ENNReal.ofReal l := by
  let E := {u : unitInterval | (a-s)/l ≤ u.val ∧ u.val < (b-s)/l}
  have hm : MeasurableSet E := (measurableSet_le measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  have hi : (fun u : unitInterval => if a ≤ s + u.val*l ∧ s + u.val*l < b then (1:ℝ≥0∞) else 0) =
      E.indicator 1 := by
    funext u
    have eq : u ∈ E ↔ a ≤ s+u.val*l ∧ s+u.val*l < b := by
      simp only [E,Set.mem_setOf_eq,div_le_iff₀ hl,lt_div_iff₀ hl]; constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    simp [Set.indicator,eq]
  rw [hi, lintegral_indicator_one hm,unit_window,← ENNReal.ofReal_div_of_pos hl]
  have calc_eq : min 1 ((b-s)/l) - max 0 ((a-s)/l) = (min (s+l) b - max s a)/l := by
    have hmin : min 1 ((b-s)/l) = (min (s+l) b - s)/l := by
      by_cases h : s+l ≤ b
      · rw [min_eq_left h,min_eq_left ((le_div_iff₀ hl).mpr (by linarith))]
        field_simp
        <;> ring
      · rw [min_eq_right (le_of_not_ge h),min_eq_right ((div_le_iff₀ hl).mpr (by linarith))]
    have hmax : max 0 ((a-s)/l) = (max s a - s)/l := by
      by_cases h : s ≤ a
      · rw [max_eq_right h,max_eq_right (div_nonneg (sub_nonneg.mpr h) hl.le)]
      · rw [max_eq_left (le_of_not_ge h),max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le)]
        simp
    rw [hmin,hmax,← sub_div]
    ring
  rw [calc_eq]
  by_cases h : 0 ≤ min (s+l) b - max s a
  · rw [max_eq_right h]
  · simp [max_eq_left (le_of_not_ge h),ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hl.le)]

private theorem tail_one {ι : Type*} (len : ι → ℕ) (tags : List (ι × ℝ)) (x : ι) (k : ℕ) :
    serviceTail len tags x k ≤ 1 := by
  exact (lintegral_mono (g := fun _ : unitInterval => (1 : ℝ≥0∞)) (fun _ => by split_ifs <;> simp)).trans_eq (by simp)

private theorem active_meas {Ω ι : Type*} [MeasurableSpace Ω] (len : ι → ℕ) (tags : List (ι × MR Ω))
    (level : MR Ω) : Measurable fun w => activeCount len (evalTags tags w) (level.val w) := by
  induction tags with
  | nil => exact measurable_const
  | cons p ps ih =>
    have hs := (measurableSet_le (p.2.2.sub_const (len p.1 : ℝ)) level.2).inter (measurableSet_lt level.2 p.2.2)
    have hh := mif (p := fun w => p.2.val w - len p.1 ≤ level.val w ∧ level.val w < p.2.val w) (ih.add_const 1) hs ih
    simpa [evalTags,activeCount,List.filter_cons,apply_ite List.length] using hh

private theorem service_meas {Ω ι : Type*} [MeasurableSpace Ω] (len : ι → ℕ) (tags : List (ι × MR Ω))
    (x : ι) (k : ℕ) : Measurable fun w => serviceTail len (evalTags tags w) x k := by
  have key (xs : List (ι × MR Ω)) : Measurable fun w => ((evalTags xs w).lookup x).getD 0 := by
    induction xs with
    | nil => exact measurable_const
    | cons p ps ih =>
      by_cases he : x = p.1
      · simpa [evalTags,List.lookup_cons,he] using p.2.2
      · have hb := beq_eq_false_iff_ne.mpr he
        simpa [evalTags,List.lookup_cons,hb] using ih
  let lift (p : ι × MR Ω) : ι × MR (Ω × unitInterval) := (p.1,⟨_,p.2.2.comp measurable_fst⟩)
  let t : MR (Ω × unitInterval) := ⟨fun p => ((evalTags tags p.1).lookup x).getD 0 - len x + p.2.val * len x,
    (((key tags).comp measurable_fst).sub_const _).add ((measurable_subtype_coe.comp measurable_snd).mul_const _)⟩
  have hm := active_meas len (tags.map lift) t
  have hs := measurableSet_lt (measurable_const (a := k)) hm
  have ind := mif (measurable_const (a := (1:ℝ≥0∞))) hs (measurable_const (a := 0))
  convert ind.lintegral_prod_right' (ν := (volume : Measure unitInterval)) using 1
  funext w
  apply lintegral_congr
  intro u
  dsimp only [serviceTail,t,lift,evalTags,List.map_map,Function.comp_def]
  simp only [List.map_map,Function.comp_def, Function.comp_apply]
  split <;> rename_i h1 <;> first | exact if_pos h1 | exact if_neg h1 | simp only [h1,if_true,if_false]
private theorem scan_avg {ι : Type*} (len : ι → ℕ) (tags : List (ι × ℝ)) (s l : ℝ) (hl : 0 < l) :
    (∫⁻ u : unitInterval, (activeCount len tags (s + u.val*l) : ℝ≥0∞)) =
    ENNReal.ofReal ((tags.map fun p => max 0 (min (s+l) p.2 - max s (p.2 - len p.1))).sum) /
      ENNReal.ofReal l := by
  induction tags with
  | nil => simp [activeCount]
  | cons p ps ih =>
    let F (u : unitInterval) := s + u.val*l
    let g (u : unitInterval) : ℝ≥0∞ := if p.2-len p.1 ≤ F u ∧ F u < p.2 then 1 else 0
    have hm : Measurable F := measurable_const.add (measurable_subtype_coe.mul_const _)
    have hg : Measurable g := measurable_const.ite
      ((measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)) measurable_const
    have eq (u : unitInterval) : (activeCount len (p::ps) (F u) : ℝ≥0∞) =
        g u + (activeCount len ps (F u) : ℝ≥0∞) := by
      simp [activeCount,g,List.filter_cons,apply_ite List.length]
      split_ifs <;> simp [add_comm]
    change (∫⁻ u : unitInterval, (activeCount len (p::ps) (F u) : ℝ≥0∞)) = _
    simp_rw [eq]
    rw [lintegral_add_left hg,one_overlap s l _ _ hl,ih]
    have hn : 0 ≤ (ps.map fun q => max 0 (min (s+l) q.2 - max s (q.2 - len q.1))).sum :=
      List.sum_nonneg fun t ht => by obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht; exact le_max_left .. 
    rw [List.map_cons, List.sum_cons, ENNReal.ofReal_add (le_max_left ..) hn, ENNReal.add_div]

private theorem tagged_expansion {ι : Type*} [Fintype ι] (m : ℕ) [NeZero m] (len : ι → ℕ)
    (hlen : ∀ x, 1 ≤ len x) (h : ι → unitInterval) (x : ι) :
    sojourn m len h x / (len x : ℝ≥0∞) =
      ∑ k ∈ Finset.range (Fintype.card ι), serviceTail len (finishTags m len h) x k := by
  let tags := finishTags m len h
  let f := (tags.lookup x).getD 0
  let F (u : unitInterval) := f - len x + u.val * len x
  have hl : (0 : ℝ) < len x := by exact_mod_cast hlen x
  have hc : tags.length = Fintype.card ι := by
    let cut := lapStart m len (fun y => canonical m (h y))
    let arr := fun y => arrival cut (h y)
    let l := (Finset.univ : Finset ι).toList.mergeSort (fun x y => decide (arr x ≤ arr y))
    have eq := (fold_perm len arr l (⟨0,0,[]⟩ : Clock ι)).length_eq
    simpa [tags, finishTags, l, arr, cut] using eq
  have hv : Measurable F := measurable_const.add (measurable_subtype_coe.mul_const _)
  have ham : Measurable fun u => activeCount len tags (F u) := by
    let lift (p : ι × ℝ) : ι × MR unitInterval := (p.1,⟨fun _ => p.2,measurable_const⟩)
    simpa [lift,evalTags,List.map_map,Function.comp_def] using active_meas len (tags.map lift) ⟨F,hv⟩
  let I (k : ℕ) (u : unitInterval) : ℝ≥0∞ := if k < activeCount len tags (F u) then 1 else 0
  have hind (k : ℕ) : Measurable (I k) := measurable_const.ite
    (measurableSet_lt measurable_const ham) measurable_const
  have eq (u : unitInterval) : (activeCount len tags (F u) : ℝ≥0∞) =
      ∑ k ∈ Finset.range (Fintype.card ι), I k u := by
    have hsize : activeCount len tags (F u) ≤ Fintype.card ι := hc ▸ List.length_filter_le ..
    have sub := Finset.range_mono hsize
    have hfil : (Finset.range (Fintype.card ι)).filter (fun k => k < activeCount len tags (F u)) =
        Finset.range (activeCount len tags (F u)) := by ext k; simp; omega
    simp [I,← Finset.sum_filter,hfil]
  have integral := scan_avg len tags (f-len x) (len x) hl
  change _ = ∑ k ∈ Finset.range (Fintype.card ι), ∫⁻ u : unitInterval, I k u
  rw [← lintegral_finsetSum _ (fun k _ => hind k)]
  simp_rw [← eq]
  simpa [sojourn, tags, F, f] using integral.symm
private theorem geometric_cap (a n : ℝ) (ha : 0 < a) (ha1 : a < 1) (hn : 1 ≤ n) (K : ℕ) :
    (1-a) * (∑ k ∈ Finset.range K, min 1 (n*a^k)) ≤ Real.log n + 1 := by
  let G (t : ℝ) := if t ≤ 1 then t else 1 + Real.log t
  have step (t : ℝ) (ht : 0 < t) : (1-a) * min 1 t ≤ G t - G (a*t) := by
    dsimp only [G]
    by_cases small : t ≤ 1
    · have h := mul_le_of_le_one_left ht.le ha1.le
      rw [if_pos small,if_pos (h.trans small),min_eq_right small]
      linarith
    · rw [if_neg small,min_eq_left (le_of_not_ge small)]
      by_cases cross : a*t ≤ 1
      · rw [if_pos cross]
        have hai : a ≤ t⁻¹ := by rwa [← one_div,le_div_iff₀ ht]
        have hlog := Real.one_sub_inv_le_log_of_pos ht
        have hmul := mul_le_mul_of_nonneg_right hai (sub_nonneg.mpr (le_of_not_ge small))
        have hcancel : t⁻¹*t = 1 := inv_mul_cancel₀ ht.ne'
        nlinarith
      · rw [if_neg cross, Real.log_mul ha.ne' ht.ne']
        linarith [Real.log_le_sub_one_of_pos ha]
  have bound : (1-a) * (∑ k ∈ Finset.range K, min 1 (n*a^k)) ≤ G n - G (n*a^K) := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,mul_add,pow_succ]
      have h := step (n*a^k) (by positivity)
      rw [show a*(n*a^k) = n*(a^k*a) by ring] at h
      linarith
  have gnon : 0 ≤ G (n*a^K) := by
    dsimp [G]
    split_ifs with h
    · positivity
    · linarith [Real.log_nonneg (le_of_not_ge h)]
  have gn : G n = Real.log n + 1 := by
    dsimp [G]; split_ifs with h
    · simp [le_antisymm h hn]
    · ring
  linarith

private theorem tail_geom (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (m : ℕ) [NeZero m] (k : ℕ) :
    ∀ {ι : Type u} [Fintype ι] (len : ι → ℕ), (∀ x, 1 ≤ len x) →
    (∑ x, (len x : ℝ)) ≤ (1 - ε)*m → ∀ x,
    meanServiceTail m len x k ≤ ENNReal.ofReal ((1-ε)^k) := by
  induction k with
  | zero =>
    intro ι _ len _ _ x
    simpa [meanServiceTail] using (lintegral_mono (μ := Measure.pi fun _ => volume)
      (fun h : ι → unitInterval => tail_one len (finishTags m len h) x 0))
  | succ k ih =>
    intro ι _ len hlen load x
    let X := {y : ι // y ≠ x}
    let w (y : X) : ℝ := len y.val / m
    have hw (y : X) : 0 ≤ w y := by dsimp [w]; positivity
    have ha : 0 ≤ 1-ε := by linarith
    have hpow : 0 ≤ (1-ε)^k := pow_nonneg ha _
    have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    have budget : (∑ y : X, w y) ≤ 1-ε := by
      dsimp [w]; rw [← Finset.sum_div,div_le_iff₀ hm]; exact (deleted_load len x).trans load
    rw [ps_service_deletion m len hlen (room_of_load hε0 m len load) x k]
    calc
      _ ≤ ∑ y : X, ENNReal.ofReal (w y) * ENNReal.ofReal ((1-ε)^k) := by
        refine Finset.sum_le_sum fun y _ => mul_le_mul_right ?_ _
        exact ih (fun z : X => len z.val) (fun z => hlen z.val) ((deleted_load len x).trans load) y
      _ = ENNReal.ofReal ((∑ y : X, w y) * (1-ε)^k) := by
        rw [← Finset.sum_mul, ENNReal.ofReal_mul (Finset.sum_nonneg fun y _ => hw y),
          ENNReal.ofReal_sum_of_nonneg (fun y _ => hw y)]
      _ ≤ _ := by apply ENNReal.ofReal_le_ofReal; rw [pow_succ']; gcongr
theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (m : ℕ) [NeZero m]
    {ι : Type*} [Fintype ι] [Nonempty ι] (len : ι → ℕ) (hlen : ∀ x, 1 ≤ len x)
    (hload : (∑ x, (len x : ℝ)) ≤ (1 - ε) * m) :
    (∀ x : ι, (∫⁻ h : ι → unitInterval, sojourn m len h x
        ∂(Measure.pi fun _ => volume)) ≤ ENNReal.ofReal ((len x : ℝ) / ε)) ∧
    (∫⁻ h : ι → unitInterval, (Finset.univ : Finset ι).sup (fun x =>
        sojourn m len h x / (len x : ℝ≥0∞))
        ∂(Measure.pi fun _ => volume)) ≤
      ENNReal.ofReal ((Real.log (Fintype.card ι : ℝ) + 1) / ε) := by
  let P : Measure (ι → unitInterval) := Measure.pi fun _ => volume
  let a := 1-ε
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  let n := Fintype.card ι
  let T (x : ι) (k : ℕ) (h : ι → unitInterval) := serviceTail len (finishTags m len h) x k
  have hm (x : ι) (k : ℕ) : Measurable (T x k) := tags_observe m len (fun tags => serviceTail len tags x k) (fun l => service_meas len l x k)
  have hbound (x : ι) (k : ℕ) : ∫⁻ h, T x k h ∂P ≤ ENNReal.ofReal (a^k) :=
    tail_geom ε hε0 hε1 m k len hlen hload x
  have hcap (N : ℝ) (hN : 1 ≤ N) :
      (∑ k ∈ Finset.range n, ENNReal.ofReal (min 1 (N*a^k))) ≤ ENNReal.ofReal ((Real.log N+1)/ε) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => le_min zero_le_one (by positivity))]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ hε0).mpr
    have hc := geometric_cap a N ha ha1 hN n
    rwa [show 1-a = ε by dsimp [a]; ring,mul_comm] at hc
  constructor
  · intro x
    have hx : (len x : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hlen x))
    have hmean : (∫⁻ h : ι → unitInterval, sojourn m len h x / (len x : ℝ≥0∞) ∂P)
        ≤ ENNReal.ofReal (1/ε) := by
      simp_rw [tagged_expansion m len hlen]
      rw [lintegral_finsetSum _ (fun k _ => hm x k)]
      apply (Finset.sum_le_sum fun k _ => hbound x k).trans
      have eh (k : ℕ) : min 1 ((1:ℝ)*a^k) = a^k := by rw [one_mul,min_eq_right (pow_le_one₀ ha.le ha1.le)]
      simpa only [eh,Real.log_one,zero_add,n] using hcap 1 le_rfl
    calc
      _ = (len x : ℝ≥0∞) * (∫⁻ h, sojourn m len h x / (len x : ℝ≥0∞) ∂P) := by
        rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
        exact lintegral_congr fun h => (ENNReal.mul_div_cancel hx (ENNReal.natCast_ne_top _)).symm
      _ ≤ (len x : ℝ≥0∞) * ENNReal.ofReal (1/ε) := by gcongr
      _ = _ := by rw [div_eq_mul_one_div (len x : ℝ) ε,ENNReal.ofReal_mul (Nat.cast_nonneg _)]; simp
  · let U (k : ℕ) (h : ι → unitInterval) := min 1 (∑ y, T y k h)
    have hu (k : ℕ) : Measurable (U k) := measurable_const.min (Finset.measurable_fun_sum _ (fun x _ => hm x k))
    have ek (k : ℕ) : (∫⁻ h, U k h ∂P) ≤ ENNReal.ofReal (min 1 ((n:ℝ)*a^k)) := by
      rw [ENNReal.ofReal_min,ENNReal.ofReal_one]
      refine le_min ?_ ?_
      · exact (lintegral_mono (fun h => min_le_left (1:ℝ≥0∞) (∑ y, T y k h))).trans_eq (by simp)
      · calc
          _ ≤ ∫⁻ h, ∑ y, T y k h ∂P := lintegral_mono fun _ => min_le_right .. 
          _ = ∑ y, ∫⁻ h, T y k h ∂P := lintegral_finsetSum _ (fun x _ => hm x k)
          _ ≤ ∑ _ : ι, ENNReal.ofReal (a^k) := Finset.sum_le_sum fun y _ => hbound y k
          _ = _ := by simp [n, ENNReal.ofReal_mul (Nat.cast_nonneg _),nsmul_eq_mul]
    calc
      _ ≤ ∫⁻ h, ∑ k ∈ Finset.range n, U k h ∂P := by
        refine lintegral_mono fun h => Finset.sup_le fun x _ => ?_
        rw [tagged_expansion m len hlen]
        exact Finset.sum_le_sum fun k _ => le_min (tail_one len _ x k)
          (Finset.single_le_sum (f := fun y => T y k h) (fun _ _ => zero_le) (Finset.mem_univ x))
      _ = ∑ k ∈ Finset.range n, ∫⁻ h, U k h ∂P := lintegral_finsetSum _ fun k _ => hu k
      _ ≤ _ := (Finset.sum_le_sum fun k _ => ek k).trans (hcap n (by exact_mod_cast Fintype.card_pos))
