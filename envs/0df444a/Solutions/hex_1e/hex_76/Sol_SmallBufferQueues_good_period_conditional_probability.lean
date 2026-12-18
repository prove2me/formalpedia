-- Prove2me | solution 1 for SmallBufferQueues.good_period_conditional_probability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:50:48.747031+00:00
-- url     : https://prove2.me/submissions/f9cc08fc-1d62-4f4b-9a40-4a654f413715

import Definitions.hex_4e.hex_dc.Def_SmallBufferQueues_goodPeriod
import Definitions.hex_d5.hex_2e.Def_SmallBufferQueues_HasLowRegretWHP
import Theorems.hex_1c.hex_f3.Thm_SmallBufferQueues_traj_history_measurable

section CT

open MeasureTheory ProbabilityTheory Filter Real

theorem GPCPAux.conditional_tail {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (Z : ℕ → Ω → ℝ) (hm : ∀ t, StronglyMeasurable[ℱ (t+1)] (Z t))
    (hb : ∀ t ω, |Z t ω| ≤ 1) (hz : ∀ t, μ[Z t | ℱ t] =ᵐ[μ] 0)
    (δ : ℝ) (hδ : 0 < δ) (s v l T : ℕ) (hsv : s ≤ v) (hl : l ≤ T) :
    let c := min 1 (δ/2)
    let E := {ω | δ*T < ∑ u ∈ Finset.range l, Z (v+u) ω}
    μ[E.indicator (fun _ => (1:ℝ)) | ℱ s] ≤ᵐ[μ] fun _ => exp (-(c*δ/2)*T) := by
  let c := min 1 (δ/2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := min_le_left ..
  have hcd : c ≤ δ/2 := min_le_right ..
  let S := fun (k : ℕ) ω => ∑ u ∈ Finset.range k, Z (v+u) ω
  let F := fun k ω => exp (c*S k ω)
  have hsm k : StronglyMeasurable[ℱ (v+k)] (S k) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro u hu
    exact (hm _).mono (ℱ.mono (by have := Finset.mem_range.mp hu; omega))
  have hfm k : StronglyMeasurable[ℱ (v+k)] (F k) := (measurable_const.mul (hsm k).measurable).exp.stronglyMeasurable
  have hfbd k ω : F k ω ≤ exp (c*k) := by
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hc.le
    simpa using Finset.sum_le_sum (s := Finset.range k) fun u _ => (le_abs_self _).trans (hb (v+u) ω)
  have fi k : Integrable (F k) μ := by
    apply Integrable.of_bound ((hfm k).mono (ℱ.le _)).aestronglyMeasurable (exp (c*k))
    exact .of_forall fun ω => by simpa [Real.norm_eq_abs,F,abs_of_pos (exp_pos _)] using hfbd k ω
  have zi t : Integrable (Z t) μ := Integrable.of_bound ((hm t).mono (ℱ.le _)).aestronglyMeasurable 1 (.of_forall (hb t))
  have mg k : μ[F k | ℱ s] ≤ᵐ[μ] fun _ => exp (k*c^2) := by
    induction k with
    | zero =>
      have h : F 0 = fun _ => 1 := by funext ω; simp [F,S]
      simp [h,condExp_const (ℱ.le s)]
      exact Filter.EventuallyLE.refl _ _
    | succ k ih =>
      let W := F k * Z (v+k)
      have wi : Integrable W μ := by
        apply Integrable.of_bound (((hfm k).mono (ℱ.le _)).mul ((hm _).mono (ℱ.le _))).aestronglyMeasurable (exp (c*k)*1)
        filter_upwards with ω
        simpa only [W,Pi.mul_apply,Real.norm_eq_abs,abs_mul,F,abs_of_pos (exp_pos _)] using
          mul_le_mul (hfbd k ω) (hb _ ω) (abs_nonneg _) (exp_pos _).le
      have hw : μ[W | ℱ (v+k)] =ᵐ[μ] 0 := by
        filter_upwards [condExp_mul_of_stronglyMeasurable_left (hfm k) wi (zi _),hz (v+k)] with ω h h'
        change (μ[W | ℱ (v+k)]) ω = _ at h
        simpa [Pi.mul_apply,h'] using h
      have hws : μ[W | ℱ s] =ᵐ[μ] 0 := by
        have ht := condExp_condExp_of_le (μ := μ) (ℱ.mono (show s ≤ v+k by omega)) (ℱ.le _) (f := W)
        exact ht.symm.trans ((condExp_congr_ae hw).trans (by simp))
      let L := 1+c^2
      have bound ω : F (k+1) ω ≤ (L • F k + c • W) ω := by
        have hab : |c*Z (v+k) ω| ≤ c := by rw [abs_mul,abs_of_pos hc]; simpa using mul_le_mul_of_nonneg_left (hb (v+k) ω) hc.le
        have ht := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hab.trans hc1))).2
        have hs : (c*Z (v+k) ω)^2 ≤ c^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
        have he : F (k+1) ω = F k ω * exp (c*Z (v+k) ω) := by simp [F,S,Finset.sum_range_succ,mul_add,exp_add]
        rw [he]
        change _ ≤ L * F k ω + c * (F k ω * Z (v+k) ω)
        dsimp [L]
        nlinarith [mul_le_mul_of_nonneg_left (show exp (c*Z (v+k) ω) ≤ 1+c*Z (v+k) ω+c^2 by linarith) (show 0 ≤ F k ω from (exp_pos _).le)]
      have hmono := condExp_mono (m := ℱ s) (fi _) (((fi k).smul L).add (wi.smul c)) (.of_forall bound)
      filter_upwards [hmono,condExp_add ((fi k).smul L) (wi.smul c) (ℱ s),
        condExp_smul (μ := μ) L (F k) (ℱ s), condExp_smul (μ := μ) c W (ℱ s), hws,ih] with ω h₁ h₂ h₃ h₄ h₅ h₆
      change (μ[F (k+1) | ℱ s]) ω ≤ _ at h₁
      rw [h₂,Pi.add_apply,h₃,h₄,Pi.smul_apply,Pi.smul_apply,h₅] at h₁
      simp only [Pi.zero_apply,smul_eq_mul,mul_zero,add_zero] at h₁
      have hL : L ≤ exp (c^2) := by simpa [L,add_comm] using add_one_le_exp (c^2)
      calc
        _ ≤ _ := h₁
        _ ≤ L * exp (k*c^2) := mul_le_mul_of_nonneg_left h₆ (by dsimp [L]; positivity)
        _ ≤ exp (c^2) * exp (k*c^2) := mul_le_mul_of_nonneg_right hL (exp_pos _).le
        _ = _ := by rw [← exp_add]; congr 1; push_cast; ring
  let E := {ω | δ*T < S l ω}
  let b := exp (-(c*δ*T))
  have he : MeasurableSet E := measurableSet_lt measurable_const ((hsm l).mono (ℱ.le _)).measurable
  have hp ω : E.indicator (fun _ => (1:ℝ)) ω ≤ (b • F l) ω := by
    by_cases h : ω ∈ E
    · rw [Set.indicator_of_mem h]
      change 1 ≤ exp _ * exp _
      rw [← exp_add, ← Real.exp_zero]
      apply exp_le_exp.mpr
      change δ*T < S l ω at h
      nlinarith [mul_le_mul_of_nonneg_left h.le hc.le]
    · rw [Set.indicator_of_notMem h]; exact mul_nonneg (exp_pos _).le (exp_pos _).le
  have hmono := condExp_mono (m := ℱ s) ((integrable_const (1:ℝ)).indicator he) ((fi l).smul b) (.of_forall hp)
  filter_upwards [hmono,condExp_smul (μ := μ) b (F l) (ℱ s),mg l] with ω h₁ h₂ h₃
  change (μ[E.indicator (fun _ => (1:ℝ)) | ℱ s]) ω ≤ _
  rw [h₂] at h₁
  calc
    _ ≤ b*(μ[F l | ℱ s]) ω := h₁
    _ ≤ b*exp (l*c^2) := mul_le_mul_of_nonneg_left h₃ (exp_pos _).le
    _ ≤ _ := by
      dsimp only [b]
      rw [← exp_add]; apply exp_le_exp.mpr
      change _ ≤ -(c*δ/2)*T
      have hl' : (l:ℝ) ≤ T := by exact_mod_cast hl
      have hh : c^2 ≤ c*δ/2 := by nlinarith [mul_le_mul_of_nonneg_left hcd hc.le]
      nlinarith [mul_le_mul_of_nonneg_right hl' (sq_nonneg c),mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) T)]

end CT

section SGP1

open SmallBufferQueues Classical MeasureTheory Filter ProbabilityTheory
open scoped unitInterval

namespace GPCPAux

abbrev Cd (n m : ℕ) := Fin n ⊕ Fin m ⊕ (Fin m × Fin n) ⊕ Fin n


def Y {n m : ℕ} (p : ℕ × Cd n m) (ω : ℕ → Noise n m) : I := ω p.1 p.2

theorem Y_meas {n m : ℕ} (p : ℕ × Cd n m) : Measurable (Y (n := n) (m := m) p) :=
  (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

theorem indepY (n m : ℕ) : iIndepFun (fun p => Y (n := n) (m := m) p) (pathLaw n m) := by
  have h := iIndepFun_uncurry_infinitePi' (ι := ℕ) (κ := Cd n m) (Ω := fun _ _ => I)
    (X := fun _ _ x => x) (fun _ _ => (volume : Measure I)) (fun _ _ => measurable_id)
  have e : pathLaw n m = Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : Cd n m => (volume : Measure I))) := by
    unfold pathLaw
    congr 1; funext t
    rw [Measure.infinitePi_eq_pi]
  rw [e]; exact h


@[instance_reducible] def sig {n m : ℕ} (A : Set (ℕ × Cd n m)) : MeasurableSpace (ℕ → Noise n m) :=
  ⨆ p ∈ A, MeasurableSpace.comap (Y p) inferInstance

theorem sig_le {n m : ℕ} (A : Set (ℕ × Cd n m)) : sig A ≤ (inferInstance : MeasurableSpace (ℕ → Noise n m)) :=
  iSup₂_le fun p _ => (Y_meas p).comap_le

theorem meas_sig {n m : ℕ} {A : Set (ℕ × Cd n m)} {p : ℕ × Cd n m} (hp : p ∈ A) :
    Measurable[sig A] (Y p) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun p (_ : p ∈ A) => MeasurableSpace.comap (Y p) inferInstance) p hp)

theorem indep_sig {n m : ℕ} {A B : Set (ℕ × Cd n m)} (h : Disjoint A B) :
    Indep (sig A) (sig B) (pathLaw n m) := by
  have hi := (iIndepFun_iff_iIndep _ _ _).1 (indepY n m)
  exact indep_iSup_of_disjoint (fun p => (Y_meas p).comap_le) hi h

theorem history_le_sig {n m : ℕ} {A : Set (ℕ × Cd n m)} (t : ℕ) (h : ∀ k c, k < t → (k, c) ∈ A) :
    history n m t ≤ sig A := by
  refine iSup₂_le fun k hk => ?_
  let Ω := ℕ → Noise n m
  let _ : MeasurableSpace Ω := sig A
  have : Measurable (fun ω : Ω => ω k) :=
    measurable_pi_lambda _ fun c => meas_sig (h k c (Finset.mem_range.mp hk))
  exact this.comap_le

theorem coord_hist {n m t u : ℕ} (h : u < t) :
    Measurable[history n m t] (fun ω : ℕ → Noise n m => ω u) := by
  apply Measurable.of_comap_le
  exact le_iSup_of_le u (le_iSup_of_le (Finset.mem_range.mpr h) le_rfl)

theorem historyMono {n m s t : ℕ} (h : s ≤ t) : history n m s ≤ history n m t := by
  refine iSup_le fun k => iSup_le fun hk => ?_
  exact (coord_hist (lt_of_lt_of_le (Finset.mem_range.mp hk) h)).comap_le

theorem history_le (n m t : ℕ) : history n m t ≤ (inferInstance : MeasurableSpace (ℕ → Noise n m)) :=
  iSup₂_le fun k _ => (measurable_pi_apply k).comap_le

noncomputable def histF (n m : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Noise n m)) where
  seq := history n m
  mono' := fun _ _ h => historyMono h
  le' := history_le n m

def NonSrv {n m : ℕ} (c : Cd n m) : Prop := ∀ j, c ≠ Sum.inr (Sum.inl j)


theorem stepMeas {n m : ℕ} (S : System n m) (π : Policy n m) (hπ : π.IsMeasurable) (x : State n m)
    (t : ℕ) (mm : MeasurableSpace (ℕ → Noise n m)) (hH : history n m t ≤ mm)
    (hc : ∀ c, NonSrv c → Measurable[mm] (fun ω : ℕ → Noise n m => ω t c)) :
    (∀ i, MeasurableSet[mm] {ω | sends S (traj S π x ω t) (ω t) i}) ∧
    (∀ i j, MeasurableSet[mm] {ω | wouldAccept S (traj S π x ω t) (ω t) (choices S π ω t) i j}) ∧
    (∀ i, MeasurableSet[mm] {ω | accepted S (traj S π x ω t) (ω t) (choices S π ω t) i}) ∧
    (∀ j, MeasurableSet[mm] {ω | busy S (traj S π x ω t) (ω t) (choices S π ω t) j}) := by
  let Ω := ℕ → Noise n m
  let _ : MeasurableSpace Ω := mm
  have U (c) (hc' : NonSrv c) : Measurable (fun ω : Ω => ((ω t c : I) : ℝ)) :=
    measurable_subtype_coe.comp (hc c hc')
  have arr i : Measurable (fun ω : Ω => arrivalVec S (ω t) i) := by
    apply measurable_to_bool
    have : MeasurableSet {ω : Ω | arrives S (ω t) i} :=
      measurableSet_lt (U (Sum.inl i) (by intro j h; cases h)) measurable_const
    simpa [Set.preimage, arrivalVec] using this
  have ch : Measurable (fun ω : Ω => choices S π ω t) := by
    let inp := fun ω : Ω => ((fun k : Fin t => ω k), arrivalVec S (ω t), (ω t).privU)
    change Measurable ((fun z => π.choose t z.1 z.2.1 z.2.2) ∘ inp)
    apply (hπ t).comp
    apply Measurable.prodMk
    · exact measurable_pi_lambda _ fun k => (coord_hist k.2).mono hH le_rfl
    · exact (measurable_pi_lambda _ arr).prodMk (measurable_pi_lambda _ fun i =>
          hc (Sum.inr (Sum.inr (Sum.inr i))) (by intro j h; cases h))
  have hT := traj_history_measurable S π hπ x t
  have q (i) : Measurable (fun ω : Ω => (traj S π x ω t).queue i) := (hT.1 i).mono hH le_rfl
  have b (j) : Measurable (fun ω : Ω => (traj S π x ω t).buf j) := (hT.2 j).mono hH le_rfl
  have aa (i) : Measurable (fun ω : Ω => afterArrival S (traj S π x ω t) (ω t) i) :=
    (q i).add (Measurable.ite (measurableSet_lt (U (Sum.inl i) (by intro j h; cases h)) measurable_const)
      measurable_const measurable_const)
  have send (i) : MeasurableSet {ω : Ω | sends S (traj S π x ω t) (ω t) i} :=
    measurableSet_lt measurable_const (aa i)
  have beat (j i l) : MeasurableSet {ω : Ω | beats (ω t) j i l} := by
    have h1 := U (Sum.inr (Sum.inr (Sum.inl (j, i)))) (by intro j h; cases h)
    have h2 := U (Sum.inr (Sum.inr (Sum.inl (j, l)))) (by intro j h; cases h)
    unfold beats
    by_cases hi : i < l
    · simpa [hi, Noise.prioU, Set.ofPred_or] using (measurableSet_lt h1 h2).union (measurableSet_eq_fun h1 h2)
    · simpa [hi, Noise.prioU] using measurableSet_lt h1 h2
  have acceptAt (i j) : MeasurableSet {ω : Ω | wouldAccept S (traj S π x ω t) (ω t) (choices S π ω t) i j} := by
    refine (send i).inter ((measurableSet_eq_fun (b j) measurable_const).inter ?_)
    apply Measurable.setOf
    apply Measurable.forall
    intro l
    apply measurable_const.imp
    apply (measurableSet_setOfPred.mp (send l)).imp
    apply (measurableSet_setOfPred.mp (measurableSet_eq_fun ((measurable_pi_apply l).comp ch) measurable_const)).imp
    exact measurableSet_setOfPred.mp (beat j i l)
  have ac (i) : MeasurableSet {ω : Ω | accepted S (traj S π x ω t) (ω t) (choices S π ω t) i} := by
    have he : {ω : Ω | accepted S (traj S π x ω t) (ω t) (choices S π ω t) i} =
        ⋃ j, {ω : Ω | choices S π ω t i = j} ∩ {ω | wouldAccept S (traj S π x ω t) (ω t) (choices S π ω t) i j} := by
      ext ω; simp [accepted]
    rw [he]
    exact MeasurableSet.iUnion fun j => (measurableSet_eq_fun ((measurable_pi_apply i).comp ch) measurable_const).inter (acceptAt i j)
  refine ⟨send, acceptAt, ac, fun j => ?_⟩
  have he : {ω : Ω | busy S (traj S π x ω t) (ω t) (choices S π ω t) j} =
      {ω | (traj S π x ω t).buf j = true} ∪ ⋃ i, ({ω : Ω | accepted S (traj S π x ω t) (ω t) (choices S π ω t) i} ∩
        {ω | choices S π ω t i = j}) := by
    ext ω; simp only [busy, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff]
    exact Iff.rfl
  rw [he]
  exact (measurableSet_eq_fun (b j) measurable_const).union (MeasurableSet.iUnion fun i =>
    (ac i).inter (measurableSet_eq_fun ((measurable_pi_apply i).comp ch) measurable_const))

end GPCPAux

end SGP1

section SGP2

open SmallBufferQueues Classical MeasureTheory Filter ProbabilityTheory
open scoped unitInterval

namespace GPCPAux

theorem pathLaw_eq (n m : ℕ) : pathLaw n m =
    Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : Cd n m => (volume : Measure I))) := by
  unfold pathLaw
  congr 1; funext t
  rw [Measure.infinitePi_eq_pi]

instance (n m : ℕ) : IsProbabilityMeasure (pathLaw n m) := by
  rw [pathLaw_eq]; infer_instance

theorem map_Y {n m : ℕ} (p : ℕ × Cd n m) : (pathLaw n m).map (Y p) = (volume : Measure I) := by
  rw [pathLaw_eq]
  have : Y (n := n) (m := m) p = (fun f : Cd n m → I => f p.2) ∘ (fun ω : ℕ → (Cd n m → I) => ω p.1) := rfl
  rw [this, ← Measure.map_map (measurable_pi_apply _) (measurable_pi_apply _),
    Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

theorem vol_lt {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    (volume : Measure I) {x : I | (x : ℝ) < a} = ENNReal.ofReal a := by
  rw [unitInterval.volume_apply]
  have : Subtype.val '' {x : I | (x : ℝ) < a} = Set.Ico 0 a := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.2.1, hx⟩
    · rintro ⟨hy0, hya⟩; exact ⟨⟨y, hy0, by linarith⟩, hya, rfl⟩
  rw [this, Real.volume_Ico, sub_zero]

theorem integral_ind {n m : ℕ} (p : ℕ × Cd n m) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    ∫ ω, (if ((Y p ω : I) : ℝ) < a then (1:ℝ) else 0) ∂(pathLaw n m) = a := by
  have hs : MeasurableSet {x : I | (x : ℝ) < a} := measurableSet_lt measurable_subtype_coe measurable_const
  have : (fun ω => (if ((Y p ω : I) : ℝ) < a then (1:ℝ) else 0)) =
      (fun x : I => ({x : I | (x : ℝ) < a}.indicator (1 : I → ℝ) x)) ∘ Y p := by
    funext ω; simp [Set.indicator, Function.comp]
  rw [this]
  change ∫ ω, (fun x : I => ({x : I | (x : ℝ) < a}.indicator (1 : I → ℝ) x)) (Y p ω) ∂(pathLaw n m) = a
  rw [← integral_map (φ := Y p) (f := fun x : I => ({x : I | (x : ℝ) < a}.indicator (1 : I → ℝ) x))
    (Y_meas p).aemeasurable
    ((Measurable.indicator (measurable_const (a := (1:ℝ))) hs).aestronglyMeasurable), map_Y, integral_indicator_one hs,
    Measure.real, vol_lt h0 h1, ENNReal.toReal_ofReal h0]



noncomputable def Za {n m : ℕ} (S : System n m) (i : Fin n) (t : ℕ) (ω : ℕ → Noise n m) : ℝ :=
  (if arrives S (ω t) i then 1 else 0) - S.lam i

theorem Za_eq {n m : ℕ} (S : System n m) (i : Fin n) (t : ℕ) :
    Za S i t = fun ω => (if ((Y (t, Sum.inl i) ω : I) : ℝ) < S.lam i then (1:ℝ) else 0) - S.lam i := rfl

theorem Za_meas_sig {n m : ℕ} (S : System n m) (i : Fin n) (t : ℕ) {A : Set (ℕ × Cd n m)}
    (h : (t, Sum.inl i) ∈ A) : StronglyMeasurable[sig A] (Za S i t) := by
  rw [Za_eq]
  apply Measurable.stronglyMeasurable
  exact (Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp (meas_sig h)) measurable_const)
    measurable_const measurable_const).sub measurable_const

theorem Za_bound {n m : ℕ} (S : System n m) (i : Fin n) (t : ℕ) (ω : ℕ → Noise n m) :
    |Za S i t ω| ≤ 1 := by
  have h0 := S.lam_nonneg i; have h1 := S.lam_le_one i
  unfold Za; split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem Za_hm {n m : ℕ} (S : System n m) (i : Fin n) (t : ℕ) :
    StronglyMeasurable[histF n m (t+1)] (Za S i t) := by
  rw [Za_eq]
  apply Measurable.stronglyMeasurable
  have : Measurable[history n m (t+1)] (fun ω : ℕ → Noise n m => Y (t, Sum.inl i) ω) :=
    (measurable_pi_apply _).comp (coord_hist (Nat.lt_succ_self t))
  exact (Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp this) measurable_const)
    measurable_const measurable_const).sub measurable_const

theorem Za_hz {n m : ℕ} (S : System n m) (i : Fin n) (t : ℕ) :
    (pathLaw n m)[Za S i t | histF n m t] =ᵐ[pathLaw n m] 0 := by
  have hA : Disjoint ({(t, Sum.inl i)} : Set (ℕ × Cd n m)) {p | p.1 < t} := by
    rw [Set.disjoint_singleton_left]; simp
  have hind := indep_of_indep_of_le_right (indep_sig hA)
    (history_le_sig (A := {p | p.1 < t}) t (fun k c hk => hk))
  have := condExp_indep_eq (μ := pathLaw n m) (sig_le _) (history_le n m t)
    (Za_meas_sig S i t (Set.mem_singleton _)) hind
  refine this.trans (Eventually.of_forall fun ω => ?_)
  simp only [Pi.zero_apply]
  rw [Za_eq, integral_sub _ (integrable_const _), integral_ind _ (S.lam_nonneg i) (S.lam_le_one i)]
  · simp
  · exact Integrable.of_bound (Measurable.aestronglyMeasurable (Measurable.ite
      (measurableSet_lt (measurable_subtype_coe.comp (Y_meas _)) measurable_const) measurable_const
      measurable_const)) 1 (Eventually.of_forall fun ω => by split_ifs <;> simp)

end GPCPAux

end SGP2

section SGP3

open SmallBufferQueues Classical MeasureTheory Filter ProbabilityTheory
open scoped unitInterval

namespace GPCPAux

noncomputable def bInd {n m : ℕ} (S : System n m) (π : Policy n m) (x : State n m) (j : Fin m) (t : ℕ)
    (ω : ℕ → Noise n m) : ℝ :=
  if busy S (traj S π x ω t) (ω t) (choices S π ω t) j then 1 else 0

noncomputable def Dsrv {n m : ℕ} (S : System n m) (j : Fin m) (t : ℕ) (ω : ℕ → Noise n m) : ℝ :=
  S.mu j - if ((Y (t, Sum.inr (Sum.inl j)) ω : I) : ℝ) < S.mu j then 1 else 0

noncomputable def Zs {n m : ℕ} (S : System n m) (π : Policy n m) (x : State n m) (j : Fin m) (t : ℕ)
    (ω : ℕ → Noise n m) : ℝ :=
  (if busy S (traj S π x ω t) (ω t) (choices S π ω t) j then 1 else 0) *
    (S.mu j - if served S (ω t) j then 1 else 0)

theorem Zs_eq {n m : ℕ} (S : System n m) (π : Policy n m) (x : State n m) (j : Fin m) (t : ℕ) :
    Zs S π x j t = bInd S π x j t * Dsrv S j t := rfl

theorem Zs_bound {n m : ℕ} (S : System n m) (π : Policy n m) (x : State n m) (j : Fin m) (t : ℕ)
    (ω : ℕ → Noise n m) : |Zs S π x j t ω| ≤ 1 := by
  have h0 := S.mu_nonneg j; have h1 := S.mu_le_one j
  unfold Zs; split_ifs <;> simp <;> rw [abs_le] <;> constructor <;> linarith

theorem Dsrv_meas {n m : ℕ} (S : System n m) (j : Fin m) (t : ℕ) {A : Set (ℕ × Cd n m)}
    (h : (t, Sum.inr (Sum.inl j)) ∈ A) : Measurable[sig A] (Dsrv S j t) :=
  measurable_const.sub (Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp (meas_sig h))
    measurable_const) measurable_const measurable_const)

theorem Zs_hm {n m : ℕ} (S : System n m) (π : Policy n m) (hπ : π.IsMeasurable) (x : State n m)
    (j : Fin m) (t : ℕ) : StronglyMeasurable[histF n m (t+1)] (Zs S π x j t) := by
  have hc : ∀ c, Measurable[history n m (t+1)] (fun ω : ℕ → Noise n m => ω t c) := fun c =>
    (measurable_pi_apply c).comp (coord_hist (Nat.lt_succ_self t))
  have hb := (stepMeas S π hπ x t (history n m (t+1)) (historyMono (Nat.le_succ t))
    (fun c _ => hc c)).2.2.2 j
  apply Measurable.stronglyMeasurable
  exact (Measurable.ite hb measurable_const measurable_const).mul (measurable_const.sub
    (Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp (hc _)) measurable_const)
      measurable_const measurable_const))

theorem Zs_hz {n m : ℕ} (S : System n m) (π : Policy n m) (hπ : π.IsMeasurable) (x : State n m)
    (j : Fin m) (t : ℕ) :
    (pathLaw n m)[Zs S π x j t | histF n m t] =ᵐ[pathLaw n m] 0 := by
  let A : Set (ℕ × Cd n m) := {p | p.1 < t ∨ (p.1 = t ∧ p.2 ≠ Sum.inr (Sum.inl j))}
  let B : Set (ℕ × Cd n m) := {(t, Sum.inr (Sum.inl j))}
  have hBA : Disjoint B A := by
    rw [Set.disjoint_singleton_left]; simp [A]
  have hH : history n m t ≤ sig A := history_le_sig t (fun k c hk => Or.inl hk)
  have hbm : Measurable[sig A] (bInd S π x j t) := by
    have hb := (stepMeas S π hπ x t (sig A) hH (fun c hc =>
      meas_sig (A := A) (p := (t, c)) (Or.inr ⟨rfl, hc j⟩))).2.2.2 j
    exact Measurable.ite hb measurable_const measurable_const
  have hDm := Dsrv_meas S j t (A := B) (Set.mem_singleton _)
  have hDint : Integrable (Dsrv S j t) (pathLaw n m) :=
    Integrable.of_bound (hDm.mono (sig_le _) le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        have h0 := S.mu_nonneg j; have h1 := S.mu_le_one j
        unfold Dsrv; split_ifs <;> rw [Real.norm_eq_abs, abs_le] <;> constructor <;> linarith)
  have hbint : Integrable (bInd S π x j t * Dsrv S j t) (pathLaw n m) := by
    rw [← Zs_eq]
    exact Integrable.of_bound ((Zs_hm S π hπ x j t).mono ((histF n m).le _)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact Zs_bound S π x j t ω)
  have hD0 : (pathLaw n m)[Dsrv S j t | sig A] =ᵐ[pathLaw n m] 0 := by
    refine (condExp_indep_eq (μ := pathLaw n m) (sig_le B) (sig_le A) hDm.stronglyMeasurable
      (indep_sig hBA)).trans (Eventually.of_forall fun ω => ?_)
    simp only [Pi.zero_apply]
    unfold Dsrv
    rw [integral_sub (integrable_const _), integral_ind _ (S.mu_nonneg j) (S.mu_le_one j)]
    · simp
    · exact Integrable.of_bound (Measurable.aestronglyMeasurable (Measurable.ite
        (measurableSet_lt (measurable_subtype_coe.comp (Y_meas _)) measurable_const) measurable_const
        measurable_const)) 1 (Eventually.of_forall fun ω => by split_ifs <;> simp)
  have h1 : (pathLaw n m)[Zs S π x j t | sig A] =ᵐ[pathLaw n m] 0 := by
    rw [Zs_eq]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hbm.stronglyMeasurable hbint hDint, hD0]
      with ω h h'
    rw [h, Pi.mul_apply, h']; simp
  have h2 := condExp_condExp_of_le (μ := pathLaw n m) (f := Zs S π x j t) hH (sig_le A)
  change (pathLaw n m)[Zs S π x j t | history n m t] =ᵐ[pathLaw n m] 0
  exact h2.symm.trans ((condExp_congr_ae h1).trans (by simp))

end GPCPAux

end SGP3

section SGP4

open SmallBufferQueues Classical MeasureTheory Filter ProbabilityTheory
open scoped unitInterval

namespace GPCPAux

theorem ambStep {n m : ℕ} (S : System n m) (π : Policy n m) (hπ : π.IsMeasurable) (x : State n m)
    (t : ℕ) :
    (∀ i, MeasurableSet {ω | sends S (traj S π x ω t) (ω t) i}) ∧
    (∀ i j, MeasurableSet {ω | wouldAccept S (traj S π x ω t) (ω t) (choices S π ω t) i j}) ∧
    (∀ i, MeasurableSet {ω | accepted S (traj S π x ω t) (ω t) (choices S π ω t) i}) ∧
    (∀ j, MeasurableSet {ω | busy S (traj S π x ω t) (ω t) (choices S π ω t) j}) :=
  stepMeas S π hπ x t inferInstance (history_le n m t)
    (fun c _ => (measurable_pi_apply c).comp (measurable_pi_apply t))

theorem meas_cardN {n m : ℕ} (T : ℕ) (P : ℕ → (ℕ → Noise n m) → Prop)
    [∀ ω, DecidablePred fun u => P u ω] (h : ∀ u, MeasurableSet {ω | P u ω}) :
    Measurable (fun ω => (((Finset.range T).filter fun u => P u ω).card : ℕ)) := by
  have : (fun ω => (((Finset.range T).filter fun u => P u ω).card : ℕ)) =
      fun ω => ∑ u ∈ Finset.range T, if P u ω then (1:ℕ) else 0 := by
    funext ω; rw [Finset.card_filter]
  rw [this]
  exact Finset.measurable_fun_sum _ fun u _ => Measurable.ite (h u) measurable_const measurable_const

theorem meas_card {n m : ℕ} (T : ℕ) (P : ℕ → (ℕ → Noise n m) → Prop)
    [∀ ω, DecidablePred fun u => P u ω] (h : ∀ u, MeasurableSet {ω | P u ω}) :
    Measurable (fun ω => ((((Finset.range T).filter fun u => P u ω).card : ℕ) : ℝ)) :=
  (measurable_from_nat (f := (Nat.cast : ℕ → ℝ))).comp (meas_cardN T P h)

theorem regret_meas {n m : ℕ} (S : System n m) (π : Policy n m) (hπ : π.IsMeasurable) (x : State n m)
    (i : Fin n) (s T : ℕ) : Measurable (regret S π x i s T) := by
  unfold regret
  refine Measurable.sub ((measurable_from_nat (f := (Nat.cast : ℕ → ℝ))).comp ?_)
    (meas_card T _ fun u => (ambStep S π hπ x (s+u)).2.2.1 i)
  have hg : ∀ j, Measurable (fun ω => (((Finset.range T).filter fun u =>
      wouldAccept S (traj S π x ω (s + u)) (ω (s + u)) (choices S π ω (s + u)) i j).card : ℕ)) :=
    fun j => meas_cardN T _ fun u => (ambStep S π hπ x (s+u)).2.1 i j
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · have : (fun ω => Finset.univ.sup fun j : Fin m => (((Finset.range T).filter fun u =>
        wouldAccept S (traj S π x ω (s + u)) (ω (s + u)) (choices S π ω (s + u)) i j).card : ℕ)) =
        fun _ => 0 := by funext ω; simp
    rw [this]; exact measurable_const
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
    have := Finset.measurable_sup' hne (fun j _ => hg j)
    convert this using 1
    funext ω
    rw [Finset.sup'_apply, Finset.sup'_eq_sup]

theorem served_meas {n m : ℕ} (S : System n m) (t : ℕ) (j : Fin m) :
    MeasurableSet {ω : ℕ → Noise n m | served S (ω t) j} :=
  measurableSet_lt (measurable_subtype_coe.comp ((measurable_pi_apply (Sum.inr (Sum.inl j))).comp
    (measurable_pi_apply t))) measurable_const

theorem arrives_meas {n m : ℕ} (S : System n m) (t : ℕ) (i : Fin n) :
    MeasurableSet {ω : ℕ → Noise n m | arrives S (ω t) i} :=
  measurableSet_lt (measurable_subtype_coe.comp ((measurable_pi_apply (Sum.inl i)).comp
    (measurable_pi_apply t))) measurable_const

theorem good_meas {n m : ℕ} (S : System n m) (π : Policy n m) (hπ : π.IsMeasurable) (x : State n m)
    (s T : ℕ) (δ : ℝ) : MeasurableSet {ω | goodPeriod S π x s T δ ω} := by
  let work := fun (ω : ℕ → Noise n m) u j => busy S (traj S π x ω (s+u)) (ω (s+u)) (choices S π ω (s+u)) j
  let A := ⋂ i : Fin n, ⋂ v : ℕ, ⋂ l : ℕ, {ω : ℕ → Noise n m | v+l ≤ T →
    (((Finset.range l).filter fun u => arrives S (ω (s+v+u)) i).card : ℝ) ≤ S.lam i*l + δ*T}
  let B := ⋂ j : Fin m, {ω : ℕ → Noise n m | (T : ℝ)/2 ≤ ((Finset.range T).filter fun u => work ω u j).card →
    (S.mu j/2 - δ)*T ≤ ((Finset.range T).filter fun u => work ω u j ∧ served S (ω (s+u)) j).card}
  let C := ⋂ i : Fin n, {ω : ℕ → Noise n m | regret S π x i s T ω ≤ δ*T}
  have he : {ω | goodPeriod S π x s T δ ω} = A ∩ (B ∩ C) := by
    ext ω
    simp only [A, B, C, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact Iff.rfl
  rw [he]
  have hU (c : Cd n m) (t : ℕ) : Measurable (fun ω : ℕ → Noise n m => ((ω t c : I) : ℝ)) :=
    measurable_subtype_coe.comp ((measurable_pi_apply _).comp (measurable_pi_apply _))
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun v => MeasurableSet.iInter fun l => ?_
    by_cases h : v + l ≤ T
    · simp only [h, true_implies]
      exact measurableSet_le (meas_card l _ fun u => arrives_meas S (s+v+u) i)
        measurable_const
    · convert MeasurableSet.univ using 1
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro hh; exact absurd hh h
  · refine MeasurableSet.iInter fun j => ?_
    have h1 : MeasurableSet {ω : ℕ → Noise n m | (T : ℝ)/2 ≤ ((Finset.range T).filter fun u => work ω u j).card} :=
      measurableSet_le measurable_const (meas_card T _ fun u => (ambStep S π hπ x (s+u)).2.2.2 j)
    have h2 : MeasurableSet {ω : ℕ → Noise n m | (S.mu j/2 - δ)*T ≤
        ((Finset.range T).filter fun u => work ω u j ∧ served S (ω (s+u)) j).card} :=
      measurableSet_le measurable_const
        (meas_card T (fun u ω => work ω u j ∧ served S (ω (s+u)) j) fun u =>
          (show MeasurableSet {ω | work ω u j ∧ served S (ω (s+u)) j} from
            ((ambStep S π hπ x (s+u)).2.2.2 j).inter (served_meas S (s+u) j)))
    refine (h1.compl.union h2).congr ?_
    ext ω; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, imp_iff_not_or]
  · exact MeasurableSet.iInter fun i => measurableSet_le (regret_meas S π hπ x i s T) measurable_const

end GPCPAux

end SGP4

section SGP5

open SmallBufferQueues Classical MeasureTheory Filter ProbabilityTheory
open scoped unitInterval

namespace GPCPAux

variable {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def ind (A : Set Ω) : Ω → ℝ := A.indicator (fun _ => (1:ℝ))

theorem ind_int {A : Set Ω} (hA : MeasurableSet A) : Integrable (ind A) μ :=
  (integrable_const (1:ℝ)).indicator hA

theorem ce_mono_set {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : A ⊆ B) : μ[ind A | m] ≤ᵐ[μ] μ[ind B | m] :=
  condExp_mono (ind_int hA) (ind_int hB) (Eventually.of_forall fun ω =>
    Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) ω)

theorem ce_union2 {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ[ind (A ∪ B) | m] ≤ᵐ[μ] μ[ind A | m] + μ[ind B | m] := by
  have hle : ind (A ∪ B) ≤ᵐ[μ] ind A + ind B := Eventually.of_forall fun ω => by
    simp only [ind, Pi.add_apply, Set.indicator, Set.mem_union]
    split_ifs <;> simp_all
  filter_upwards [condExp_mono (m := m) (ind_int (hA.union hB)) ((ind_int hA).add (ind_int hB)) hle,
    condExp_add (ind_int (μ := μ) hA) (ind_int hB) m] with ω h1 h2
  rw [h2] at h1; exact h1

theorem ce_union_le {ι : Type} (s : Finset ι) (E : ι → Set Ω)
    (hE : ∀ i, MeasurableSet (E i)) (b : ι → ℝ) (hb : ∀ i ∈ s, μ[ind (E i) | m] ≤ᵐ[μ] fun _ => b i) :
    μ[ind (⋃ i ∈ s, E i) | m] ≤ᵐ[μ] fun _ => ∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
    have : ind (∅ : Set Ω) = 0 := by funext ω; simp [ind]
    rw [this, condExp_zero]
    filter_upwards with ω; simp
  | insert a s has ih =>
    have hU : MeasurableSet (⋃ i ∈ s, E i) := Finset.measurableSet_biUnion s fun i _ => hE i
    have heq : (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i := by
      ext ω; simp
    rw [heq, Finset.sum_insert has]
    filter_upwards [ce_union2 (m := m) (μ := μ) (hE a) hU, hb a (Finset.mem_insert_self a s),
      ih (fun i hi => hb i (Finset.mem_insert_of_mem hi))] with ω h1 h2 h3
    simp only [Pi.add_apply] at h1
    linarith

theorem ce_compl (hm : m ≤ mΩ) {A : Set Ω} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, (μ[ind A | m]) ω + (μ[ind Aᶜ | m]) ω = 1 := by
  have h1 : ind A + ind Aᶜ = fun _ => (1:ℝ) := by
    funext ω; simp only [ind, Pi.add_apply, Set.indicator, Set.mem_compl_iff]; split_ifs <;> simp
  have := condExp_add (ind_int (μ := μ) hA) (ind_int hA.compl) m
  rw [h1, condExp_const hm] at this
  exact this.symm.mono fun ω h => by simpa using h

theorem sum_Za {n m : ℕ} (S : System n m) (i : Fin n) (v l : ℕ) (ω : ℕ → Noise n m) :
    ∑ u ∈ Finset.range l, Za S i (v+u) ω =
      (((Finset.range l).filter fun u => arrives S (ω (v+u)) i).card : ℝ) - S.lam i * l := by
  unfold Za
  rw [Finset.sum_sub_distrib, Finset.natCast_card_filter]
  simp [mul_comm]

theorem sum_Zs {n m : ℕ} (S : System n m) (π : Policy n m) (x : State n m) (j : Fin m) (s T : ℕ)
    (ω : ℕ → Noise n m) :
    ∑ u ∈ Finset.range T, Zs S π x j (s+u) ω =
      S.mu j * (((Finset.range T).filter fun u =>
        busy S (traj S π x ω (s+u)) (ω (s+u)) (choices S π ω (s+u)) j).card : ℝ)
      - (((Finset.range T).filter fun u =>
        busy S (traj S π x ω (s+u)) (ω (s+u)) (choices S π ω (s+u)) j ∧ served S (ω (s+u)) j).card : ℝ) := by
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold Zs
  split_ifs <;> simp_all

end GPCPAux

end SGP5

section SGP6

open SmallBufferQueues Classical MeasureTheory Filter ProbabilityTheory Topology
open scoped unitInterval

namespace GPCPAux

theorem ev_exp (K a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, K * ((T:ℝ)^2 * Real.exp (-a*T)) < ε := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 a ha
  have h2 := (h.comp tendsto_natCast_atTop_atTop).const_mul K
  rw [mul_zero] at h2
  filter_upwards [(tendsto_order.1 h2).2 ε hε] with T hT
  simpa [Function.comp, Real.rpow_two] using hT

theorem main_gpcp {n m : ℕ} (S : System n m) (π : Policy n m) (x : State n m)
    (hπ : π.IsMeasurable) (hreg : ∀ i, HasLowRegretWHP S π x i) (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ T : ℕ in atTop, ∀ k : ℕ,
      let G := {ω | goodPeriod S π x (k*T) T δ ω}
      MeasurableSet G ∧ ∀ᵐ ω ∂(pathLaw n m),
        1-η ≤ ((pathLaw n m)[G.indicator (fun _ => (1:ℝ)) | history n m (k*T)]) ω := by
  set η' : ℝ := η / (2 * (n+1)) with hη'def
  have hη' : 0 < η' := by positivity
  have hnη : (n:ℝ) * η' ≤ η / 2 := by
    rw [hη'def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  choose ε hεo hεP using fun i => hreg i η' hη'
  have ev1 : ∀ᶠ T : ℕ in atTop, ∀ i, ε i T ≤ δ * T := by
    rw [eventually_all]; intro i
    filter_upwards [(hεo i).def hδ] with T hT
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast] at hT
    exact (le_abs_self _).trans hT
  set c : ℝ := min 1 (δ/2) with hcdef
  have hc : 0 < c := by positivity
  have ha : 0 < c*δ/2 := by positivity
  filter_upwards [ev1, ev_exp (4*n+m) (c*δ/2) (η/2) ha (by positivity), eventually_ge_atTop 1]
    with T h1 h2 hT1 k
  intro G
  set s := k*T with hs
  have hGm : MeasurableSet G := good_meas S π hπ x s T δ
  refine ⟨hGm, ?_⟩
  set μP := pathLaw n m
  let EA : Fin n × ℕ × ℕ → Set (ℕ → Noise n m) := fun p =>
    {ω | δ*T < ∑ u ∈ Finset.range p.2.2, Za S p.1 (s+p.2.1+u) ω}
  let ES : Fin m → Set (ℕ → Noise n m) := fun j => {ω | δ*T < ∑ u ∈ Finset.range T, Zs S π x j (s+u) ω}
  let ER : Fin n → Set (ℕ → Noise n m) := fun i => {ω | ε i T < regret S π x i s T ω}
  let sA : Finset (Fin n × ℕ × ℕ) := Finset.univ ×ˢ (Finset.range (T+1) ×ˢ Finset.range (T+1))
  let UA := ⋃ p ∈ sA, EA p
  let US := ⋃ j ∈ (Finset.univ : Finset (Fin m)), ES j
  let UR := ⋃ i ∈ (Finset.univ : Finset (Fin n)), ER i
  have hZam (i : Fin n) (t : ℕ) : Measurable (Za S i t) :=
    ((Za_hm S i t).mono ((histF n m).le _)).measurable
  have hZsm (j : Fin m) (t : ℕ) : Measurable (Zs S π x j t) :=
    ((Zs_hm S π hπ x j t).mono ((histF n m).le _)).measurable
  have hEA (p) : MeasurableSet (EA p) :=
    measurableSet_lt measurable_const (Finset.measurable_fun_sum _ fun u _ => hZam _ _)
  have hES (j) : MeasurableSet (ES j) :=
    measurableSet_lt measurable_const (Finset.measurable_fun_sum _ fun u _ => hZsm _ _)
  have hER (i) : MeasurableSet (ER i) :=
    measurableSet_lt measurable_const (regret_meas S π hπ x i s T)
  have hUA : MeasurableSet UA := Finset.measurableSet_biUnion _ fun p _ => hEA p
  have hUS : MeasurableSet US := Finset.measurableSet_biUnion _ fun p _ => hES p
  have hUR : MeasurableSet UR := Finset.measurableSet_biUnion _ fun p _ => hER p
  have cover : Gᶜ ⊆ UA ∪ (US ∪ UR) := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨hA, hS, hR⟩ := hcon
    apply hω
    show goodPeriod S π x s T δ ω
    refine ⟨?_, ?_, ?_⟩
    · intro i v l hvl
      by_contra hc'
      push Not at hc'
      apply hA
      refine Set.mem_biUnion (x := (i, v, l)) ?_ ?_
      · exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2
          ⟨Finset.mem_range.2 (show v < T + 1 by omega), Finset.mem_range.2 (show l < T + 1 by omega)⟩⟩)
      · show δ*T < ∑ u ∈ Finset.range l, Za S i (s+v+u) ω
        rw [sum_Za]; linarith
    · intro j hj
      by_contra hc'
      push Not at hc'
      apply hS
      refine Set.mem_biUnion (x := j) (Finset.mem_univ _) ?_
      show δ*T < ∑ u ∈ Finset.range T, Zs S π x j (s+u) ω
      rw [sum_Zs]
      have hmu := S.mu_nonneg j
      have := mul_le_mul_of_nonneg_left hj hmu
      nlinarith
    · intro i
      by_contra hc'
      push Not at hc'
      apply hR
      refine Set.mem_biUnion (x := i) (Finset.mem_univ _) ?_
      show ε i T < regret S π x i s T ω
      linarith [h1 i]
  have bA : μP[ind UA | history n m s] ≤ᵐ[μP] fun _ => ∑ p ∈ sA, Real.exp (-(c*δ/2)*T) := by
    refine ce_union_le sA EA hEA _ fun p hp => ?_
    simp only [sA, Finset.mem_product, Finset.mem_range] at hp
    have := GPCPAux.conditional_tail μP (histF n m) (Za S p.1) (Za_hm S p.1)
      (Za_bound S p.1) (Za_hz S p.1) δ hδ s (s+p.2.1) p.2.2 T (Nat.le_add_right _ _) (by omega)
    exact this
  have bS : μP[ind US | history n m s] ≤ᵐ[μP] fun _ => ∑ j ∈ (Finset.univ : Finset (Fin m)), Real.exp (-(c*δ/2)*T) := by
    refine ce_union_le _ ES hES _ fun j _ => ?_
    have := GPCPAux.conditional_tail μP (histF n m) (Zs S π x j) (Zs_hm S π hπ x j)
      (Zs_bound S π x j) (Zs_hz S π hπ x j) δ hδ s s T T le_rfl le_rfl
    exact this
  have bR : μP[ind UR | history n m s] ≤ᵐ[μP] fun _ => ∑ i ∈ (Finset.univ : Finset (Fin n)), η' := by
    refine ce_union_le _ ER hER _ fun i _ => ?_
    have hc' : ER i = {ω | regret S π x i s T ω ≤ ε i T}ᶜ := by
      ext ω
      show ε i T < regret S π x i s T ω ↔ ¬ (regret S π x i s T ω ≤ ε i T)
      exact not_le.symm
    have hm2 : MeasurableSet {ω | regret S π x i s T ω ≤ ε i T} :=
      measurableSet_le (regret_meas S π hπ x i s T) measurable_const
    filter_upwards [ce_compl (μ := μP) (history_le n m s) hm2, hεP i T k] with ω h h'
    rw [hc']
    change 1 - η' < (μP[ind {ω' | regret S π x i s T ω' ≤ ε i T} | history n m s]) ω at h'
    linarith
  have hGc := ce_compl (μ := μP) (history_le n m s) hGm
  filter_upwards [hGc, ce_mono_set (μ := μP) (m := history n m s) hGm.compl
    (hUA.union (hUS.union hUR)) cover,
    ce_union2 (μ := μP) (m := history n m s) hUA (hUS.union hUR),
    ce_union2 (μ := μP) (m := history n m s) hUS hUR, bA, bS, bR] with ω e1 e2 e3 e4 e5 e6 e7
  simp only [Pi.add_apply] at e3 e4
  change 1 - η ≤ (μP[ind G | history n m s]) ω
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sA,
    Finset.card_product, Finset.card_range] at e5 e6 e7
  have hT : (1:ℝ) ≤ T := by exact_mod_cast hT1
  have key : ((n:ℝ) * ((T+1) * (T+1)) + m) * Real.exp (-(c*δ/2)*T) ≤ η/2 := by
    have he := Real.exp_pos (-(c*δ/2)*T)
    have hb : ((n:ℝ) * ((T+1) * (T+1)) + m) ≤ (4*n+m) * (T:ℝ)^2 := by
      have hn : (0:ℝ) ≤ n := by positivity
      have hm : (0:ℝ) ≤ m := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (show ((T:ℝ)+1)*(T+1) ≤ 4*T^2 by nlinarith) hn,
        mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ T^2 by nlinarith) hm]
    calc _ ≤ (4*n+m) * (T:ℝ)^2 * Real.exp (-(c*δ/2)*T) := mul_le_mul_of_nonneg_right hb he.le
      _ = (4*n+m) * ((T:ℝ)^2 * Real.exp (-(c*δ/2)*T)) := by ring
      _ ≤ η/2 := h2.le
  push_cast at e5 e6 e7 key
  nlinarith

end GPCPAux

end SGP6

open SmallBufferQueues Classical MeasureTheory Filter

theorem solution {n m : ℕ} (S : System n m) (π : Policy n m) (x : State n m)
    (hπ : π.IsMeasurable) (hreg : ∀ i, HasLowRegretWHP S π x i) (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ T : ℕ in atTop, ∀ k : ℕ,
      let G := {ω | goodPeriod S π x (k*T) T δ ω}
      MeasurableSet G ∧ ∀ᵐ ω ∂(pathLaw n m),
        1-η ≤ ((pathLaw n m)[G.indicator (fun _ => (1:ℝ)) | history n m (k*T)]) ω :=
  GPCPAux.main_gpcp S π x hπ hreg δ η hδ hη
