-- Prove2me | solution 1 for SingleSampleCombPI.XOS.Supplement.lemma_4_12
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:40:31.517074+00:00
-- url     : https://prove2.me/submissions/d6722f69-5f7e-4b6b-986c-8abc8a069d1f

import Mathlib
import Definitions.hex_49.hex_ba.Def_SingleSampleCombPI_XOS_Supplement_GreedyDR

open SingleSampleCombPI.XOS SingleSampleCombPI.XOS.Supplement

namespace CubeProof

private abbrev Bit := ZMod 2
private abbrev Node (m : ℕ) := Fin m → ℕ
private abbrev Form (m : ℕ) := Finset (Fin m) → Node m → Bit

private lemma twiceZero (x : Bit) : x+x = 0 := by
  rw [← two_mul, show (2:Bit) = 0 by decide, zero_mul]

private def advance {m : ℕ} (v : Node m) (i : Fin m) : Node m :=
  fun j => v j + if j = i then 1 else 0

private lemma commute {m : ℕ} (v : Node m) (i j : Fin m) :
    advance (advance v i) j = advance (advance v j) i := by
  funext k; unfold advance; omega

private def cob {m : ℕ} (F : Form m) : Form m := fun I v =>
  ∑ i ∈ I, (F (I.erase i) (advance v i) - F (I.erase i) v)

private lemma closed {m : ℕ} (F : Form m) (I : Finset (Fin m)) (v : Node m) :
    cob (cob F) I v = 0 := by
  let D := fun (i j : Fin m) =>
    let J := (I.erase i).erase j
    (F J (advance (advance v i) j) - F J (advance v i)) - (F J (advance v j) - F J v)
  let term := fun p : Fin m × Fin m => if p.2 = p.1 then 0 else D p.1 p.2
  have he : cob (cob F) I v = ∑ p ∈ I ×ˢ I, term p := by
    rw [Finset.sum_product]
    unfold cob
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_erase_add I (fun j => term (i,j)) hi]
    simp only [term, if_true, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg (Finset.mem_erase.mp hj).1]
  rw [he]
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    have eq : term (i,j) = term (j,i) := by
      by_cases h : j = i
      · subst j; rfl
      · simp only [term, D, h, Ne.symm h, if_false]
        rw [Finset.erase_right_comm, commute]
        abel
    rw [Prod.swap_prod_mk, eq, twiceZero]
  · rintro ⟨i,j⟩ _ hn heq
    have h : j = i := congrArg Prod.fst heq
    exact hn (if_pos h)
  · intro p hp
    exact Finset.mem_product.mpr (Finset.mem_product.mp hp).symm
  · intro p _; rfl

private def degree {m : ℕ} (f : Fin m → Node m → Bit) : List (Fin m) → Form m
  | [] => fun _ _ => 1
  | i::L => cob (fun I v => f i v * degree f L I v)

private lemma degreeClosed {m : ℕ} (f : Fin m → Node m → Bit) (L : List (Fin m))
    (I : Finset (Fin m)) (v : Node m) : cob (degree f L) I v = 0 := by
  cases L with
  | nil => simp [cob, degree]
  | cons i L => exact closed _ _ _

private def cell {m : ℕ} (I : Finset (Fin m)) (v u : Node m) : Prop :=
  ∀ j, v j ≤ u j ∧ u j ≤ v j + if j ∈ I then 1 else 0

private lemma cellSelf {m : ℕ} (I : Finset (Fin m)) (v : Node m) : cell I v v :=
  fun _ => ⟨le_rfl, Nat.le_add_right _ _⟩

private lemma cellStep {m : ℕ} {I : Finset (Fin m)} {i : Fin m} (hi : i ∈ I) (v : Node m) :
    cell I v (advance v i) := by
  intro j
  unfold advance
  by_cases h : j=i <;> simp [h, hi]

private lemma constantZero {m : ℕ} (f : Fin m → Node m → Bit) (L : List (Fin m))
    (I : Finset (Fin m)) (v : Node m) (i : Fin m) (hi : i ∈ L) (a : Bit)
    (hc : ∀ u, cell I v u → f i u = a) : degree f L I v = 0 := by
  induction L generalizing I v with
  | nil => contradiction
  | cons k L ih =>
    rcases List.mem_cons.mp hi with h|h
    · subst k
      calc
        _ = a * cob (degree f L) I v := by
          rw [degree]
          unfold cob
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          dsimp only
          rw [hc _ (cellStep hj v), hc _ (cellSelf _ _), mul_sub]
        _ = 0 := by rw [degreeClosed, mul_zero]
    · rw [degree]
      apply Finset.sum_eq_zero
      intro j hj
      have sub (u) (hu : cell (I.erase j) v u) : cell I v u := by
        intro k
        have hk := hu k
        simp only [Finset.mem_erase] at hk
        split_ifs at * <;> grind
      have sub' (u) (hu : cell (I.erase j) (advance v j) u) : cell I v u := by
        intro k
        have hk := hu k
        simp only [Finset.mem_erase, advance] at hk
        by_cases e : k=j
        · subst k; simpa [hj] using (show v j ≤ u j ∧ u j ≤ v j + 1 by simp at hk; omega)
        · simp [e] at hk; exact hk
      dsimp only
      rw [ih _ _ h (fun u hu => hc u (sub' u hu)), ih _ _ h (fun u hu => hc u (sub u hu))]
      simp

private abbrev Grid (m N : ℕ) := Fin m → Fin N

private def exchange {m N : ℕ} (i : Fin m) : Equiv.Perm (Grid m N × Fin N) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

private def baseNode {m N : ℕ} (I : Finset (Fin m)) (z : Grid m N) : Node m :=
  fun j => if j ∈ I then (z j).val else N

private lemma sumFace {m N : ℕ} (hN : (N:Bit) = 1) (I : Finset (Fin m)) (i : Fin m) (hi : i ∈ I)
    (F : Node m → Bit) :
    (∑ z : Grid m N, (F (advance (baseNode I z) i) - F (baseNode I z))) =
    ∑ z : Grid m N, (F (baseNode (I.erase i) z) - F (Function.update (baseNode (I.erase i) z) i 0)) := by
  let g := fun z : Grid m N => F (advance (baseNode I z) i) - F (baseNode I z)
  have eq : (∑ z, g z) = ∑ z, ∑ t : Fin N, g (Function.update z i t) := by
    have h := Equiv.sum_comp (exchange (N := N) i) (fun p => g p.1)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
    simpa only [exchange, Equiv.coe_fn_mk, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hN, one_mul] using h.symm
  refine eq.trans (Finset.sum_congr rfl fun z _ => ?_)
  let y := baseNode (I.erase i) z
  let f := fun k : ℕ => F (Function.update y i k)
  have h1 (t : Fin N) : baseNode I (Function.update z i t) = Function.update y i t.val := by
    funext j
    by_cases h : j=i <;> simp [h, baseNode, hi, y]
  have h2 (t : Fin N) : advance (baseNode I (Function.update z i t)) i =
      Function.update y i (t.val + 1) := by
    rw [h1]; funext j; by_cases h : j=i <;> simp [advance, h]
  have he : Function.update y i N = y := by
    funext j; by_cases h : j=i <;> simp [h, y, baseNode]
  calc
    _ = ∑ t : Fin N, (f (t.val+1) - f t.val) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold g f
      rw [h2, h1]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun k => f (k+1) - f k), Finset.sum_range_sub]
      unfold f; rw [he]

private lemma degreeSum {m N : ℕ} (hN : (N:Bit) = 1) (f : Fin m → Node m → Bit)
    (hl : ∀ i v, v i = 0 → f i v = 0) (hh : ∀ i v, v i = N → f i v = 1)
    (L : List (Fin m)) (hd : L.Nodup) :
    (∑ z : Grid m N, degree f L L.toFinset (baseNode L.toFinset z)) = 1 := by
  induction L with
  | nil => simp [degree, Fintype.card_fun, hN]
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := List.nodup_cons.mp hd
    let I := (i::L).toFinset
    let F := fun k v => f i v * degree f L (I.erase k) v
    have him : i ∈ I := by simp [I]
    have hi' : I.erase i = L.toFinset := by simp [I, hi]
    change (∑ z : Grid m N, ∑ k ∈ I, (F k (advance (baseNode I z) k) - F k (baseNode I z))) = 1
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i him]
    · rw [sumFace hN I i him (F i)]
      refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) (ih hL)
      unfold F
      rw [hh i _ (by simp [baseNode]), hl i _ (by simp), hi', one_mul, zero_mul, sub_zero]
    · intro k hk hki
      have hkL : k ∈ L := (List.mem_cons.mp (List.mem_toFinset.mp hk)).resolve_left hki
      rw [sumFace hN I k hk (F k)]
      apply Finset.sum_eq_zero
      intro z _
      have face (v : Node m) (a : Bit) (h : ∀ u : Node m, u k = v k → f k u = a) : F k v = 0 := by
        unfold F
        rw [constantZero f L _ _ k hkL a, mul_zero]
        intro u hu
        apply h
        have e := hu k
        simp at e
        omega
      rw [face _ 1 (fun u hu => hh k u (by simpa [baseNode] using hu)),
        face _ 0 (fun u hu => hl k u (by simpa using hu)), sub_self]

private def box (m : ℕ) : Set (Vec m) := {x | InDom .divisible x}

private lemma boxCompact (m : ℕ) : IsCompact (box m) := by
  have eq : box m = Set.Icc 0 1 := by
    ext x
    exact ⟨fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩, fun h j => ⟨h.1 j, h.2 j⟩⟩
  rw [eq]; exact isCompact_Icc

private noncomputable def atNode {m : ℕ} (N : ℕ) (v : Node m) : Vec m := fun i => v i / (N:ℝ)

private lemma approx {m : ℕ} (T : Vec m → Vec m) (hT : Set.MapsTo T (box m) (box m))
    (hc : ContinuousOn T (box m)) (ε : ℝ) (he : 0 < ε) :
    ∃ x ∈ box m, ‖T x - x‖ < ε := by
  let g := fun x => T x - x
  have hg : ContinuousOn g (box m) := hc.sub continuousOn_id
  obtain ⟨δ, hd, hdg⟩ := Metric.uniformContinuousOn_iff.mp
    ((boxCompact m).uniformContinuousOn_of_continuous hg) ε he
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hd
  let N := 2*k+1
  have hn : 0 < N := Nat.succ_pos _
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have hn2 : (N:Bit) = 1 := by unfold N; push_cast; rw [show (2:Bit) = 0 by decide, zero_mul, zero_add]
  have mesh : 1 / (N:ℝ) < δ := lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by unfold N; push_cast; linarith)) hk
  let f := fun (i : Fin m) (v : Node m) =>
    if v i = 0 then (0:Bit) else if v i = N ∨ g (atNode N v) i ≤ 0 then 1 else 0
  have low (i v) (h : v i = 0) : f i v = 0 := if_pos h
  have high (i v) (h : v i = N) : f i v = 1 := by simp [f, h, hn.ne']
  have nonzero : (∑ z : Grid m N, degree f Finset.univ.toList Finset.univ (baseNode Finset.univ z)) ≠ 0 := by
    have h := degreeSum hn2 f low high Finset.univ.toList (Finset.nodup_toList _)
    rw [Finset.toList_toFinset] at h
    exact h.trans_ne one_ne_zero
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
  let v := baseNode Finset.univ z
  have hcell (u : Node m) (hu : cell Finset.univ v u) (i : Fin m) :
      v i ≤ u i ∧ u i ≤ v i + 1 ∧ u i ≤ N := by
    have hu' := hu i
    have hv : v i < N := by simpa [v, baseNode] using (z i).isLt
    simp only [Finset.mem_univ, if_true] at hu'
    omega
  have hbox (u : Node m) (hu : cell Finset.univ v u) : atNode N u ∈ box m := by
    intro i
    exact ⟨div_nonneg (Nat.cast_nonneg _) hn'.le,
      (div_le_one hn').mpr (by exact_mod_cast (hcell u hu i).2.2)⟩
  have hv := hbox v (cellSelf _ _)
  have near (u : Node m) (hu : cell Finset.univ v u) : dist (atNode N v) (atNode N u) < δ := by
    apply (dist_pi_lt_iff hd).mpr
    intro i
    have h1 : (v i : ℝ) ≤ u i := by exact_mod_cast (hcell u hu i).1
    have h2 : (u i : ℝ) ≤ v i + 1 := by exact_mod_cast (hcell u hu i).2.1
    rw [Real.dist_eq, atNode, atNode, ← sub_div, abs_div, abs_of_pos hn', abs_of_nonpos (sub_nonpos.mpr h1)]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hn'.le) mesh
  refine ⟨atNode N v, hv, ?_⟩
  rw [← dist_eq_norm]
  apply (dist_pi_lt_iff he).mpr
  intro i
  rw [Real.dist_eq]
  change |g (atNode N v) i| < ε
  have c (u) (hu : cell Finset.univ v u) : |g (atNode N v) i - g (atNode N u) i| < ε := by
    rw [← Real.dist_eq]
    exact (dist_pi_lt_iff he).mp (hdg _ hv _ (hbox u hu) (near u hu)) i
  have diff (a : Bit) (h : ∀ u, cell Finset.univ v u → f i u = a) : False :=
    hz (constantZero f _ _ v i (by simp) a h)
  rw [abs_lt]
  constructor
  · by_contra! h
    apply diff 1
    intro u hu
    have h1 : g (atNode N u) i < 0 := by linarith [(abs_lt.mp (c u hu)).1]
    have h2 : u i ≠ 0 := by
      intro hu0
      have hh := (hT (hbox u hu) i).1
      unfold g at h1
      rw [Pi.sub_apply, show atNode N u i = 0 by simp [atNode, hu0]] at h1
      linarith
    simp [f, h2, h1.le]
  · by_contra! h
    apply diff 0
    intro u hu
    have h1 : 0 < g (atNode N u) i := by linarith [(abs_lt.mp (c u hu)).2]
    have h2 : u i ≠ N := by
      intro huN
      have hh := (hT (hbox u hu) i).2
      unfold g at h1
      rw [Pi.sub_apply, show atNode N u i = 1 by simp [atNode, huN, hn.ne']] at h1
      linarith
    simp [f, h2, h1.not_ge]

private lemma cubeFixed {m : ℕ} (T : Vec m → Vec m) (hT : Set.MapsTo T (box m) (box m))
    (hc : ContinuousOn T (box m)) : ∃ x ∈ box m, T x = x := by
  obtain ⟨x, hx, hm⟩ := (boxCompact m).exists_isMinOn
    ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩ (hc.sub continuousOn_id).norm
  refine ⟨x, hx, ?_⟩
  by_contra h
  obtain ⟨y, hy, he⟩ := approx T hT hc _ (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  exact (not_lt.mpr (hm hy)) he

open MeasureTheory

private lemma mass_nonneg {m : ℕ} (H : FrozenHistory m) (j : Fin m) (w : ℝ) :
    0 ≤ layerMass H j w := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (e.amount.2 j).1 (by split <;> norm_num)

private lemma mass_append {m : ℕ} (H K : FrozenHistory m) (j : Fin m) (w : ℝ) :
    layerMass (H ++ K) j w = layerMass H j w + layerMass K j w := by
  simp [layerMass]

private lemma mass_integrable {m : ℕ} (H : FrozenHistory m) (j : Fin m) (F : ℝ → ℝ)
    (h0 : F 0 = 0) : IntegrableOn (fun w => F (layerMass H j w)) (Set.Ioi 0) := by
  induction H generalizing F with
  | nil => simp [layerMass, h0]
  | cons a H ih =>
    let I := Set.Iic (a.price j)
    have hi : MeasurableSet I := measurableSet_Iic
    let μ := volume.restrict (Set.Ioi (0:ℝ))
    have hμ : μ I ≠ ⊤ := by
      unfold μ I
      rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
      simp [Real.volume_Ioc]
    have hf : IntegrableOn (fun w => F (a.amount.1 j + layerMass H j w)) I μ := by
      have h := (ih (fun t => F (a.amount.1 j + t) - F (a.amount.1 j)) (by simp))
      have h' : IntegrableOn (fun w => F (a.amount.1 j + layerMass H j w) - F (a.amount.1 j)) I μ :=
        Integrable.integrableOn h
      simpa [Pi.add_def] using h'.add (integrableOn_const (C := F (a.amount.1 j)) hμ)
    have hg : IntegrableOn (fun w => F (layerMass H j w)) Iᶜ μ :=
      Integrable.integrableOn (ih F h0)
    have hfun : (fun w => F (layerMass (a::H) j w)) = I.piecewise
        (fun w => F (a.amount.1 j + layerMass H j w)) (fun w => F (layerMass H j w)) := by
      funext w
      by_cases h : w ≤ a.price j <;> simp [layerMass, I, Set.piecewise, h]
    rw [hfun]
    exact Integrable.piecewise hi hf hg

private lemma gamma_pos : 0 < gamma := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

private lemma split_int {m : ℕ} (H : FrozenHistory m) (j : Fin m) :
    IntegrableOn (fun w => splitFunction (a6Layer H j w)) (Set.Ioi 0) :=
  mass_integrable H j (fun t => splitFunction (min 1 t)) (by simp [splitFunction])



private lemma positiveGrad {m : ℕ} {v : Vec m → ℝ} (hv : DRConcave v) {x : Vec m}
    (hx : x ∈ orthant m) (j : Fin m) : 0 ≤ gradient v x j := by
  let e : Vec m := Pi.single j 1
  have he : 0 ≤ e := Pi.single_nonneg.mpr zero_le_one
  let f := fun t : ℝ => x + t • e
  have hmap : Set.MapsTo f (Set.Ici 0) (orthant m) :=
    fun t ht => add_nonneg hx (smul_nonneg ht he)
  have h0 : f 0 = x := by simp [f]
  have hd : HasDerivAt f e 0 := by
    simpa [f] using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add x
  have h := ((hv.2.2.2.1 _ (hmap (show (0:ℝ) ∈ Set.Ici 0 by simp))).hasFDerivWithinAt.comp_hasDerivWithinAt
    0 hd.hasDerivWithinAt hmap).nonneg_of_monotoneOn (uniqueDiffWithinAt_Ici 0).accPt
      (fun a ha b hb hab => hv.2.2.1 (hmap ha) (hmap hb)
        (add_le_add_right (smul_le_smul_of_nonneg_right hab he) _))
  rw [h0] at h
  exact h



private lemma boxOrth {m : ℕ} {x : Vec m} (hx : x ∈ box m) : x ∈ orthant m := fun j => (hx j).1

private lemma gradCont {m : ℕ} {v : Vec m → ℝ} (hv : DRConcave v) (j : Fin m) :
    ContinuousOn (fun x => gradient v x j) (orthant m) :=
  hv.2.2.2.2.1.continuousOn.clm_apply continuousOn_const

private lemma gradRay {m : ℕ} {v : Vec m → ℝ} (hv : DRConcave v) (j : Fin m)
    {x : Vec m} (hx : x ∈ box m) :
    ContinuousOn (fun t : ℝ => gradient v (t • x) j) (Set.Icc 0 1) :=
  (gradCont hv j).comp (continuous_id.smul continuous_const).continuousOn
    (fun _ ht => smul_nonneg ht.1 (show 0 ≤ x from boxOrth hx))

private lemma gradBound {m : ℕ} {v : Vec m → ℝ} (hv : DRConcave v) (j : Fin m)
    {x : Vec m} (hx : x ∈ box m) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    gradient v (t • x) j ≤ gradient v 0 j := by
  have h : t • x ∈ orthant m := smul_nonneg ht.1 (show 0 ≤ x from boxOrth hx)
  exact hv.2.2.2.2.2.1 0 (show 0 ≤ (0 : Vec m) from le_rfl) _ h h j

private lemma priceBound {m : ℕ} {v : Vec m → ℝ} (hv : DRConcave v) (j : Fin m)
    {x : Vec m} (hx : x ∈ box m) : aumann v x j ≤ gradient v 0 j := by
  have h := setIntegral_mono_on (μ := volume) (gradRay hv j hx).integrableOn_Icc
    (integrable_const (gradient v 0 j)) measurableSet_Icc (fun t ht => gradBound hv j hx ht)
  simpa [aumann] using h

private lemma priceCont {m : ℕ} {v : Vec m → ℝ} (hv : DRConcave v) (j : Fin m) :
    ContinuousOn (fun x => aumann v x j) (box m) := by
  unfold aumann
  apply continuousOn_of_dominated (bound := fun _ => gradient v 0 j)
  · exact fun _ hx => (gradRay hv j hx).integrableOn_Icc.aestronglyMeasurable
  · intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (positiveGrad hv (smul_nonneg ht.1 (show 0 ≤ x from boxOrth hx)) j)]
    exact gradBound hv j hx ht
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (gradCont hv j).comp (show Continuous (fun y : Vec m => t • y) by fun_prop).continuousOn
      (fun y hy => smul_nonneg ht.1 (show 0 ≤ y from boxOrth hy))

private lemma splitBounds {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ splitFunction (min 1 a) ∧ splitFunction (min 1 a) ≤ 1 := by
  have h0 := le_min zero_le_one ha
  have h1 := min_le_left (1:ℝ) a
  unfold splitFunction
  refine ⟨div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) gamma_pos.le, ?_⟩
  rw [div_le_one gamma_pos]
  unfold gamma
  exact sub_le_sub (Real.exp_le_one_iff.mpr (by linarith)) le_rfl

private noncomputable def postLayer {m : ℕ} (H : FrozenHistory m) (v : Vec m → ℝ)
    (j : Fin m) (x : Vec m) (w : ℝ) : ℝ :=
  splitFunction (min 1 (layerMass H j w + x j * (if w ≤ aumann v x j then 1 else 0)))

private noncomputable def post {m : ℕ} (H : FrozenHistory m) (v : Vec m → ℝ) (x : Vec m) : Vec m :=
  fun j => ∫ w in Set.Ioi (0:ℝ), postLayer H v j x w

private lemma postEq {m : ℕ} (H : FrozenHistory m) (v : Vec m → ℝ) (j : Fin m) (x : Cube m) :
    postLayer H v j x.1 = fun w => splitFunction (a6Layer (H ++ [freeze (drBuyer v) x]) j w) := by
  funext w
  simp [postLayer, a6Layer, mass_append, show layerMass [freeze (drBuyer v) x] j w =
    x.1 j * (if w ≤ aumann v x.1 j then 1 else 0) by simp [layerMass, freeze, drBuyer]]

private lemma postCont {m : ℕ} (H : FrozenHistory m) {v : Vec m → ℝ} (hv : DRConcave v)
    (j : Fin m) : ContinuousOn (fun x => post H v x j) (box m) := by
  let M := gradient v 0 j
  let g := fun w => splitFunction (a6Layer H j w)
  let b := (Set.Iic M).indicator (fun _ => (1:ℝ))
  have ib : IntegrableOn b (Set.Ioi (0:ℝ)) := by
    apply (integrable_indicator_iff measurableSet_Iic).mpr
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
    simp [Real.volume_Ioc]
  intro x hx
  unfold post
  apply continuousWithinAt_of_dominated (bound := g + b)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [postEq H v j (⟨y,hy⟩ : Cube m)]
    exact (split_int _ j).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with y hy
    refine Filter.Eventually.of_forall fun w => ?_
    have h := splitBounds (add_nonneg (mass_nonneg H j w)
      (mul_nonneg (hy j).1 (show 0 ≤ (if w ≤ aumann v y j then (1:ℝ) else 0) by split <;> norm_num)))
    have hn : 0 ≤ g w := (splitBounds (mass_nonneg H j w)).1
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ postLayer H v j y w from h.1), Pi.add_apply]
    by_cases hw : w ≤ M
    · have hb : b w = 1 := by simp [b, hw]
      exact h.2.trans (by rw [hb]; exact le_add_of_nonneg_left hn)
    · have hp : ¬ w ≤ aumann v y j := fun h => hw (h.trans (priceBound hv j hy))
      simp [postLayer, hp, b, hw, g, a6Layer]
  · exact (split_int H j).add ib
  · have he : ∀ᵐ w : ℝ, w ≠ aumann v x j := by simp [ae_iff]
    filter_upwards [ae_restrict_of_ae he] with w hw
    have hi : ContinuousWithinAt (fun y => if w ≤ aumann v y j then (1:ℝ) else 0) (box m) x := by
      have hp := (priceCont hv j) x hx
      rcases lt_or_gt_of_ne hw with h|h
      · refine (continuousWithinAt_const (b := (1:ℝ))).congr_of_eventuallyEq ?_ (if_pos h.le)
        filter_upwards [Filter.Tendsto.eventually_const_lt h hp] with y hy
        exact if_pos (le_of_lt hy)
      · refine (continuousWithinAt_const (b := (0:ℝ))).congr_of_eventuallyEq ?_ (if_neg h.not_ge)
        filter_upwards [Filter.Tendsto.eventually_lt_const h hp] with y hy
        exact if_neg (not_le.mpr hy)
    unfold postLayer splitFunction
    exact (((continuousWithinAt_const.inf (continuousWithinAt_const.add
      ((continuous_apply j).continuousWithinAt.mul hi))).sub continuousWithinAt_const).rexp.sub
      continuousWithinAt_const).div_const _

private lemma tangent {m : ℕ} {v : Vec m → ℝ} (hv : DRConcave v) (x y : Cube m) :
    v y.1 - v x.1 ≤ dot (gradient v x.1) (y.1 - x.1) := by
  let u := y.1 - x.1
  let f := fun t : ℝ => x.1 + t • u
  have eq (t) : f t = (1-t) • x.1 + t • y.1 := by
    unfold f u
    rw [smul_sub, sub_smul, one_smul]; abel
  have hconc := hv.2.2.2.2.2.2
  have hx := boxOrth (x := x.1) x.2
  have hy := boxOrth (x := y.1) y.2
  have hmap : Set.MapsTo f (Set.Icc 0 1) (orthant m) := by
    intro t ht
    rw [eq]
    exact hconc.1 hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hd : HasDerivAt f u 0 := by simpa [f] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x.1
  have h0 : f 0 = x.1 := by simp [f]
  have d := (hv.2.2.2.1 _ (hmap (Set.left_mem_Icc.mpr zero_le_one))).hasFDerivWithinAt.comp_hasDerivWithinAt
    0 hd.hasDerivWithinAt hmap
  rw [h0] at d
  have form : (fderivWithin ℝ v (orthant m) x.1) u = dot (gradient v x.1) u := by
    let D := fderivWithin ℝ v (orthant m) x.1
    calc
      _ = D (∑ j, Pi.single j (u j)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have e : (Pi.single j (u j) : Vec m) = u j • (Pi.single j 1 : Vec m) := by
          rw [← Pi.single_smul', smul_eq_mul, mul_one]
        rw [e, map_smul, smul_eq_mul, mul_comm]; rfl
  rw [← form]
  have hl := hasDerivWithinAt_iff_tendsto_slope.mp d
  have hh : Filter.Tendsto (slope (v ∘ f) 0) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((fderivWithin ℝ v (orthant m) x.1) u)) := by
    apply hl.mono_left
    exact le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr
      (Filter.mem_of_superset (Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))
        (fun _ ht => ⟨⟨ht.1.le, ht.2⟩, ht.1.ne'⟩)))
  apply ge_of_tendsto hh
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  have h := hconc.2 hx hy (sub_nonneg.mpr ht.2) ht.1.le (by ring)
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, h0, sub_zero, le_div_iff₀ ht.1, eq]
  simp only [smul_eq_mul] at h
  linarith only [h]

private lemma fixedDemand {m : ℕ} (H : FrozenHistory m) {v : Vec m → ℝ} (hv : DRConcave v) :
    ∃ x : Cube m, condition1 H v x := by
  let T := fun (x : Vec m) (j : Fin m) => max 0 (min 1 (x j + gradient v x j - post H v x j))
  have hT : Set.MapsTo T (box m) (box m) := fun x _ j =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hc : ContinuousOn T (box m) := by
    apply continuousOn_pi.mpr
    intro j
    exact continuousOn_const.sup (continuousOn_const.inf (((continuous_apply j).continuousOn.add
      ((gradCont hv j).mono (fun _ hx => boxOrth hx))).sub (postCont H hv j)))
  obtain ⟨x, hx, he⟩ := cubeFixed T hT hc
  let z : Cube m := ⟨x,hx⟩
  refine ⟨z, ?_⟩
  intro y
  have ep : a6Alpha (H ++ [freeze (drBuyer v) z]) = post H v x := by
    funext j
    change _ = ∫ w in Set.Ioi (0:ℝ), postLayer H v j z.1 w
    rw [postEq]; rfl
  rw [ep]
  have hle : dot (gradient v z.1) (y.1-z.1) ≤ dot (post H v x) y.1 - dot (post H v x) z.1 := by
    unfold dot
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := congrFun he j
    unfold T at h
    have hy := y.2 j
    change y.1 j ∈ Set.Icc (0:ℝ) 1 at hy
    change gradient v x j * (y.1 j - x j) ≤ post H v x j * y.1 j - post H v x j * x j
    by_cases l : x j + gradient v x j - post H v x j ≤ 0
    · rw [max_eq_left ((min_le_right _ _).trans l)] at h
      have hl : gradient v x j ≤ post H v x j := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ y.1 j - x j by linarith [hy.1])]
    by_cases u : 1 ≤ x j + gradient v x j - post H v x j
    · rw [min_eq_left u, max_eq_right zero_le_one] at h
      have hl : post H v x j ≤ gradient v x j := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ x j - y.1 j by linarith [hy.2])]
    rw [min_eq_right (le_of_not_ge u), max_eq_right (le_of_not_ge l)] at h
    rw [show gradient v x j = post H v x j by linarith, mul_sub]
  linarith only [tangent hv z y, hle]

end CubeProof

theorem solution {m : ℕ} (H : FrozenHistory m) (hH : A6Reachable H)
    (v : Vec m → ℝ) (hv : DRConcave v) :
    ∃ x : Cube m, condition1 H v x := by
  exact CubeProof.fixedDemand H hv
