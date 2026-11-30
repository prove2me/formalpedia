-- Prove2me | solution 1 for ContrastiveInverts.delta_contrastive_identifies_permutation
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:52:16.476014+00:00
-- url     : https://prove2.me/submissions/7723e418-56c7-4152-82bf-363265e093ec

import Mathlib
import Definitions.hex_21.hex_1f.Def_ContrastiveInverts_Basic

section
open MeasureTheory Filter Topology

namespace ContrastiveInverts

theorem aetherLpMetricFacts {N : ℕ} (δ : Vec N → Vec N → ℝ) (ν : Vec N → ℝ) (j : ℝ → ℝ)
    (hn : IsNormFn ν) (hj : IsReparam j) (hd : ∀ x y, δ x y = j (ν (x-y))) :
    (∀ x, ν (-x) = ν x) ∧ ν 0 = 0 ∧ (∀ x, 0 ≤ ν x) ∧ Continuous ν ∧
    Continuous (fun p : Vec N × Vec N => δ p.1 p.2) ∧ (∀ x y, δ x y = δ y x) := by
  have nneg (x : Vec N) : ν (-x) = ν x := by simpa using hn.smul (-1) x
  have nz := (hn.eq_zero_iff 0).2 rfl
  have nn (x : Vec N) : 0 ≤ ν x := by
    have hh := hn.add_le x (-x)
    rw [add_neg_cancel, nz, nneg] at hh
    linarith only [hh]
  have cv : ConvexOn ℝ Set.univ ν := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    simpa [hn.smul, abs_of_nonneg ha, abs_of_nonneg hb] using hn.add_le (a • x) (b • y)
  have cn : Continuous ν := continuousOn_univ.mp (cv.continuousOn isOpen_univ)
  have cd : Continuous (fun p : Vec N × Vec N => δ p.1 p.2) := by
    simp only [hd]
    apply ContinuousOn.comp_continuous hj.2.1 (cn.comp (continuous_fst.sub continuous_snd))
    exact fun x => nn _
  have sym (x y : Vec N) : δ x y = δ y x := by rw [hd, hd, ← neg_sub x y, nneg]
  exact ⟨nneg,nz,nn,cn,cd,sym⟩

private theorem meanDeviation {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (m c : ℝ) (hY : MemLp Y 2 μ) (avg : ∫ z, Y z ∂μ = m)
    (hc : 0 ≤ c) (v : ProbabilityTheory.variance Y μ ≤ c^2) :
    (∫ z, |Y z - m| ∂μ) ≤ c := by
  let R (z : Ω) := |Y z - m|
  have hr : MemLp R 2 μ := by
    simpa only [R, Real.norm_eq_abs, Pi.sub_apply] using (hY.sub (memLp_const m)).norm
  have h := ProbabilityTheory.variance_nonneg R μ
  rw [ProbabilityTheory.variance_eq_sub hr] at h
  rw [ProbabilityTheory.variance_eq_integral hY.aestronglyMeasurable.aemeasurable, avg] at v
  simp only [Pi.pow_apply,R,sq_abs] at h
  exact le_of_sq_le_sq (by linarith only [h,v]) hc

private theorem center_fixed {N : ℕ} {ν : Vec N → ℝ} (hn : IsNormFn ν) (nn : ∀ x, 0 ≤ ν x)
    (nneg : ∀ x, ν (-x) = ν x) (S : Set (Vec N)) (m : Vec N) (hm : m ∈ S)
    (reflects : ∀ x ∈ S, m + (m - x) ∈ S)
    (bounded : ∃ C : ℝ, ∀ x ∈ S, ν (x-m) ≤ C) :
    ∀ e : S ≃ S, (∀ x y : S, ν ((e x : Vec N) - e y) = ν ((x : Vec N) - y)) →
    (e ⟨m,hm⟩ : Vec N) = m := by
  classical
  let o : S := ⟨m, hm⟩
  let R : S → S := fun x => ⟨m + (m - x), reflects _ x.property⟩
  have inv : Function.Involutive R := by
    intro x
    apply Subtype.ext
    change m + (m - (m + (m - x))) = x
    abel
  let r := inv.toPerm R
  let G := {e : S ≃ S // ∀ x y : S, ν ((e x : Vec N) - e y) = ν ((x : Vec N) - y)}
  let disp := fun e : G => ν ((e.val o : Vec N) - m)
  have bd : BddAbove (Set.range disp) := by
    obtain ⟨C,hC⟩ := bounded
    exact ⟨C, Set.forall_mem_range.mpr fun e => hC _ (e.val o).property⟩
  let _ : Nonempty G := ⟨⟨Equiv.refl _, fun _ _ => rfl⟩⟩
  have double (e : G) : ∃ t : G, disp t = 2 * disp e := by
    let q := (e.val.trans r).trans e.val.symm
    have qi (x y : S) : ν ((q x : Vec N) - q y) = ν ((x : Vec N) - y) := by
      rw [← e.property (q x) (q y)]
      simp only [q, Equiv.trans_apply, Equiv.apply_symm_apply]
      change ν ((m + (m - e.val x)) - (m + (m - e.val y))) = _
      rw [show (m + (m - (e.val x : Vec N))) - (m + (m - e.val y)) = -((e.val x : Vec N) - e.val y) by abel, nneg, e.property]
    refine ⟨⟨q,qi⟩, ?_⟩
    change ν ((q o : Vec N) - o) = 2 * ν ((e.val o : Vec N) - m)
    rw [← e.property (q o) o]
    simp only [q, Equiv.trans_apply, Equiv.apply_symm_apply]
    change ν (m + (m - (e.val o : Vec N)) - e.val o) = _
    rw [show m + (m - (e.val o : Vec N)) - e.val o = -((2 : ℝ) • ((e.val o : Vec N) - m)) by rw [two_smul]; abel, nneg, hn.smul]
    norm_num
  have hsup : (⨆ e : G, disp e) ≤ (⨆ e : G, disp e) / 2 := by
    apply ciSup_le
    intro e
    obtain ⟨t, ht⟩ := double e
    have ht' := le_ciSup bd t
    linarith only [ht,ht']
  intro e he
  have hh := le_ciSup bd (⟨e,he⟩ : G)
  have hz : disp ⟨e,he⟩ = 0 := le_antisymm (by linarith only [hh,hsup]) (nn _)
  exact sub_eq_zero.mp ((hn.eq_zero_iff _).mp hz)

theorem aetherLpConditionalScale {N : ℕ} (Z : Set (Vec N)) (hZ : IsConvexBody Z) (lam τ : ℝ)
    (hτ : 0 < τ) (δ : Vec N → Vec N → ℝ) (cd : Continuous (fun p : Vec N × Vec N => δ p.1 p.2))
    (sym : ∀ x y, δ x y = δ y x) (diag : ∀ x, δ x x = 0)
    (h k : Vec N → Vec N) (hc : ContinuousOn h Z)
    (he : ∀ z ∈ Z, ∀ w ∈ Z, bodyModelCond τ δ Z k z w = expCond lam δ Z z w)
    (optimal : bodyCrossEntropy lam δ τ δ Z h ≤ bodyCrossEntropy lam δ τ δ Z k)
    (z) (hz : z ∈ Z) (w) (hw : w ∈ Z) : δ (h w) (h z) = (lam * τ) * δ w z := by
  classical
  have mass : 0 < volume Z := (IsOpen.measure_pos (μ := volume) isOpen_interior hZ.2.2).trans_le (measure_mono interior_subset)
  have hs := hZ.2.1.measurableSet
  have ci (k : Vec N → Vec N → ℝ)
      (ck : Continuous (fun p : Z × Z => k p.1 p.2)) :
      ContinuousOn (fun z => ∫ w in Z, k z w) Z := by
    let μ : Measure Z := Measure.comap Subtype.val volume
    let _ : CompactSpace Z := isCompact_iff_compactSpace.mp hZ.2.1
    let _ : IsFiniteMeasure μ := ⟨by
      change Measure.comap Subtype.val volume Set.univ < ⊤
      rw [(MeasurableEmbedding.subtype_coe hs).comap_apply]
      simpa using hZ.2.1.measure_lt_top (μ := volume)⟩
    rw [continuousOn_iff_continuous_restrict]
    change Continuous (fun z : Z => ∫ w in Z, k z w)
    simp_rw [← integral_subtype_comap hs]
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (μ := μ) (k := Set.univ) isCompact_univ
    · exact ck.continuousOn
    · simp
  have ch : Continuous (fun z : Z => h z) := continuousOn_iff_continuous_restrict.mp hc
  have cδ : Continuous (fun p : Z × Z => δ p.2 p.1) :=
    cd.comp ((continuous_subtype_val.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst))
  have cδh : Continuous (fun p : Z × Z => δ (h p.2) (h p.1)) :=
    cd.comp ((ch.comp continuous_snd).prodMk (ch.comp continuous_fst))
  let a := expConst lam δ Z
  let b := bodyModelConst τ δ Z h
  have ca : ContinuousOn a Z := ci _ ((continuous_const.mul (cδ.comp continuous_swap)).rexp)
  have cb : ContinuousOn b Z := ci _ ((cδh.neg.div_const τ).rexp)
  have posint (k : Vec N → ℝ) (ck : ContinuousOn k Z) (pk : ∀ w, 0 < k w) : 0 < ∫ w in Z, k w := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => (pk x).le) (ck.integrableOn_compact hZ.2.1)]
    simpa [Function.support, fun x => (pk x).ne'] using mass
  have ap (z : Vec N) : 0 < a z := posint _ ((continuous_const.mul (cd.comp (continuous_const.prodMk continuous_id))).rexp.continuousOn) (fun _ => Real.exp_pos _)
  have bp (z : Vec N) : 0 < b z := posint _ (((cd.continuousOn.comp (hc.prodMk continuousOn_const) (Set.mapsTo_univ _ _)).neg.div_const τ).rexp) (fun _ => Real.exp_pos _)
  let P := expCond lam δ Z
  let Q := bodyModelCond τ δ Z h
  have cp : Continuous (fun p : Z × Z => P p.1 p.2) := (continuous_const.mul cδ).rexp.div
    ((continuousOn_iff_continuous_restrict.mp ca).comp continuous_fst) (fun p => (ap p.1).ne')
  have cq : Continuous (fun p : Z × Z => Q p.1 p.2) := (cδh.neg.div_const τ).rexp.div
    ((continuousOn_iff_continuous_restrict.mp cb).comp continuous_fst) (fun p => (bp p.1).ne')
  have pp (z w) : 0 < P z w := div_pos (Real.exp_pos _) (ap z)
  have qp (z w) : 0 < Q z w := div_pos (Real.exp_pos _) (bp z)
  let L := fun z w => P z w * -Real.log (Q z w)
  let E := fun z w => P z w * -Real.log (P z w)
  have cL : Continuous (fun p : Z × Z => L p.1 p.2) := cp.mul ((cq.log fun p => (qp p.1 p.2).ne').neg)
  have cE : Continuous (fun p : Z × Z => E p.1 p.2) := cp.mul ((cp.log fun p => (pp p.1 p.2).ne').neg)
  have row (k : Vec N → Vec N → ℝ) (ck : Continuous (fun p : Z × Z => k p.1 p.2)) (z : Z) :
      IntegrableOn (k z) Z volume := by
    apply ContinuousOn.integrableOn_compact hZ.2.1
    apply continuousOn_iff_continuous_restrict.mpr
    exact ck.comp ((continuous_const (y := z)).prodMk continuous_id)
  let D := fun z w => L z w - E z w + (Q z w - P z w)
  have cD : Continuous (fun p : Z × Z => D p.1 p.2) := (cL.sub cE).add (cq.sub cp)
  have dpos (z w) (hne : Q z w ≠ P z w) : 0 < D z w := by
    have formula : D z w = P z w * ((Q z w / P z w - 1) - Real.log (Q z w / P z w)) := by
      dsimp only [D,L,E]
      rw [Real.log_div (qp z w).ne' (pp z w).ne']
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ (pp z w).ne']
      ring
    rw [formula]
    exact mul_pos (pp z w) (sub_pos.mpr (Real.log_lt_sub_one_of_pos (div_pos (qp z w) (pp z w)) (fun he => hne ((div_eq_one_iff_eq (pp z w).ne').1 he))))
  have dn (z w) : 0 ≤ D z w := by
    by_cases e : Q z w = P z w
    · simp [D,L,E,e]
    · exact (dpos z w e).le
  have ri (z : Z) : (∫ w in Z, D z w) = (∫ w in Z, L z w) - ∫ w in Z, E z w := by
    have ip : (∫ w in Z, P z w) = 1 := by
      change (∫ w in Z, Real.exp (-lam * δ w z) / a z) = 1
      rw [integral_div, show (∫ w in Z, Real.exp (-lam * δ w z)) = a z from
        setIntegral_congr_fun hs (fun w _ => by rw [sym w z]), div_self (ap z).ne']
    have iq : (∫ w in Z, Q z w) = 1 := by
      change (∫ w in Z, Real.exp (-δ (h w) (h z) / τ) / b z) = 1
      rw [integral_div]
      exact div_self (bp z).ne'
    change (∫ w in Z, (L z - E z) w + (Q z - P z) w) = _
    rw [integral_add ((row _ cL z).sub (row _ cE z)) ((row _ cq z).sub (row _ cp z))]
    simp only [Pi.sub_apply]
    rw [integral_sub (row _ cL z) (row _ cE z), integral_sub (row _ cq z) (row _ cp z), ip, iq]
    simp
  have opt : (∫ z in Z, ∫ w in Z, L z w) ≤ ∫ z in Z, ∫ w in Z, E z w := by
    unfold bodyCrossEntropy bodyUnif at optimal
    simp only [integral_smul_measure, smul_eq_mul] at optimal
    have pos : 0 < ((volume Z)⁻¹).toReal := ENNReal.toReal_pos (by simpa using hZ.2.1.measure_ne_top) (by simpa using mass.ne')
    apply (le_of_mul_le_mul_left optimal pos).trans_eq
    apply setIntegral_congr_fun hs
    intro z hz
    apply setIntegral_congr_fun hs
    intro w hw
    simp [E,P,he z hz w hw]
  have whole : (∫ z in Z, ∫ w in Z, D z w) = 0 := by
    apply le_antisymm _ (integral_nonneg fun z => integral_nonneg (dn z))
    rw [setIntegral_congr_fun (g := fun z => (∫ w in Z, L z w) - ∫ w in Z, E z w) hs (fun z hz => ri ⟨z,hz⟩),
      integral_sub ((ci _ cL).integrableOn_compact hZ.2.1) ((ci _ cE).integrableOn_compact hZ.2.1)]
    exact sub_nonpos.mpr opt
  have supp : Z ⊆ closure (interior Z) := by
    rw [hZ.1.closure_interior_eq_closure_of_nonempty_interior hZ.2.2]
    exact subset_closure
  have vanish (z) (hz : z ∈ Z) : (∫ w in Z, D z w) = 0 :=
    Measure.eqOn_of_ae_eq ((integral_eq_zero_iff_of_nonneg (fun z => integral_nonneg (dn z))
      ((ci _ cD).integrableOn_compact hZ.2.1)).mp whole) (ci _ cD) continuousOn_const supp hz
  have eq (z) (hz : z ∈ Z) (w) (hw : w ∈ Z) : Q z w = P z w := by
    have cz : ContinuousOn (D z) Z := continuousOn_iff_continuous_restrict.mpr
      (cD.comp ((continuous_const (y := (⟨z,hz⟩ : Z))).prodMk continuous_id))
    have e := (integral_eq_zero_iff_of_nonneg (dn z) (row _ cD ⟨z,hz⟩)).mp (vanish z hz)
    by_contra hn
    exact (dpos z w hn).ne' (Measure.eqOn_of_ae_eq e cz continuousOn_const supp hw)
  have hab := eq z hz z hz
  change Real.exp (-δ (h z) (h z) / τ) / b z = Real.exp (-lam * δ z z) / a z at hab
  simp [diag] at hab
  have ba : b z = a z := by simpa using hab
  have e := eq z hz w hw
  change Real.exp (-δ (h w) (h z) / τ) / b z = Real.exp (-lam * δ w z) / a z at e
  rw [ba] at e
  have ee := Real.exp_injective ((div_left_inj' (ap z).ne').mp e)
  have e' := (div_eq_iff hτ.ne').mp ee
  linarith only [e']

private theorem iidLimit {E : Type} [MeasurableSpace E] (P : Measure (E × E)) (q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure q] (X : E → E → ℝ)
    (joint : Measurable (fun p : E × E => X p.1 p.2)) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (bd : ∀ y x, X y x ∈ Set.Icc a b) :
    (∀ z, 0 < ∫ x, X z x ∂q) ∧
    Integrable (fun p : E × E => -Real.log (X p.1 p.2) + Real.log (∫ x, X p.1 x ∂q)) P ∧
    Tendsto (fun M : ℕ => (∫ w : (E × E) × (Fin M → E),
      -Real.log (X w.1.1 w.1.2 / (X w.1.1 w.1.2 + ∑ i, X w.1.1 (w.2 i)))
      ∂P.prod (Measure.pi fun _ : Fin M => q)) - Real.log M) atTop
      (𝓝 (∫ p : E × E, -Real.log (X p.1 p.2) + Real.log (∫ x, X p.1 x ∂q) ∂P)) := by
  classical
  have log_identity (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (M : ℕ) (hM : 0 < M) :
      -Real.log (a / (a+b)) - Real.log M =
        -Real.log a + Real.log ((a+b)/M) := by
    clear * - ha hb hM
    rw [Real.log_div ha.ne' (by positivity), Real.log_div (by positivity) (by positivity)]
    ring
  have meas (y : E) : Measurable (X y) := joint.comp (measurable_const.prodMk measurable_id)
  let Q (M : ℕ) := Measure.pi (fun _ : Fin M => (q))
  let S (M : ℕ) (y : E) : (Fin M → E) → ℝ := ∑ i, fun z => X y (z i)
  let loss (M : ℕ) := ∫ w : (E × E) × (Fin M → E), -Real.log (X w.1.1 w.1.2 /
    (X w.1.1 w.1.2 + ∑ i, X w.1.1 (w.2 i))) ∂P.prod (Q M)
  have vb (M : ℕ) (y : E) :
      ProbabilityTheory.variance (S M y) (Q M) ≤ (M:ℝ) * ((b-a)/2)^2 := by
    have hi := memLp_of_bounded (ae_of_all (q) (bd y)) (meas y).aestronglyMeasurable 2
    have hv := ProbabilityTheory.variance_sum_pi (fun _ : Fin M => hi)
    change ProbabilityTheory.variance (S M y) (Q M) = _ at hv
    rw [hv]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ProbabilityTheory.variance_le_sq_of_bounded
      (ae_of_all (q) (bd y)) (meas y).aemeasurable) (Nat.cast_nonneg M)
  have lipschitz {x y : ℝ} (hx : a ≤ x) (hy : a ≤ y) :
      |Real.log x - Real.log y| ≤ |x-y|/a := by
    have side (x y : ℝ) (h : a ≤ y) (hle : y ≤ x) :
        Real.log x - Real.log y ≤ (x-y)/a := by
      have yp := ha.trans_le h
      have xp := yp.trans_le hle
      clear * - ha h hle yp xp
      rw [← Real.log_div xp.ne' yp.ne']
      calc
        _ ≤ x/y - 1 := Real.log_le_sub_one_of_pos (div_pos xp yp)
        _ = (x-y)/y := by rw [sub_div, div_self yp.ne']
        _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr hle) ha h
    rcases le_total y x with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (ha.trans_le hy) h)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact side x y hy h
    · rw [abs_sub_comm, abs_sub_comm x y]
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (ha.trans_le hx) h)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact side y x hx h
  let U (y : E) := ∫ x, X y x ∂(q)
  have intX (y : E) := (memLp_of_bounded (ae_of_all (q) (bd y)) (meas y).aestronglyMeasurable 1).integrable (by simp)
  have ub (y : E) : U y ∈ Set.Icc a b := by
    constructor
    · simpa [U] using integral_mono (integrable_const (μ := (q)) a) (intX y) (fun x => (bd y x).1)
    · simpa [U] using integral_mono (intX y) (integrable_const (μ := (q)) b) (fun x => (bd y x).2)
  have sbd (M : ℕ) (y : E) (z : Fin M → E) :
      S M y z ∈ Set.Icc ((M:ℝ)*a) ((M:ℝ)*b) := by
    dsimp [S]
    simp only [Finset.sum_apply]
    constructor
    · simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) (fun i _ => (bd y (z i)).1)
    · simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) (fun i _ => (bd y (z i)).2)
  have sm (M : ℕ) (y : E) : Measurable (S M y) := by
    change Measurable (fun z => S M y z)
    simp only [S, Finset.sum_apply]
    exact Finset.measurable_sum _ (fun i _ => (meas y).comp (measurable_pi_apply i))
  have avg (M : ℕ) (y : E) : (∫ z, S M y z ∂(Q M)) = M * U y := by
    unfold S
    simp only [Finset.sum_apply]
    rw [integral_finsetSum]
    · have coord (i : Fin M) : (∫ z, X y (z i) ∂(Q M)) = U y := by
        have hm := measurePreserving_eval (fun _ : Fin M => (q)) i
        rw [← integral_map hm.measurable.aemeasurable (meas y).aestronglyMeasurable, hm.map_eq]
      simp [coord]
    · intro i _
      exact (measurePreserving_eval (fun _ : Fin M => (q)) i).integrable_comp_of_integrable (intX y)
  have fluct (M : ℕ) (y : E) :
      (∫ z, |S M y z - M * U y| ∂(Q M)) ≤ Real.sqrt M * b := by
    have hS := memLp_of_bounded (ae_of_all (Q M) (sbd M y)) (sm M y).aestronglyMeasurable 2
    apply meanDeviation _ _ _ _ hS (avg M y) (mul_nonneg (Real.sqrt_nonneg _) hb.le)
    have hm : 0 ≤ (M:ℝ) := Nat.cast_nonneg _
    have hab := (ub y).1.trans (ub y).2
    have hb2 : ((b-a)/2)^2 ≤ b^2 := by
      apply pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hab) (by norm_num))
      linarith only [ha,hb]
    have sq := Real.sq_sqrt hm
    have hh := mul_le_mul_of_nonneg_left hb2 hm
    have hh' : (Real.sqrt (M:ℝ)*b)^2 = (M:ℝ)*b^2 := by rw [mul_pow,sq]
    exact (vb M y).trans (hh.trans_eq hh'.symm)
  have mU : Measurable U := joint.stronglyMeasurable.integral_prod_right'.measurable
  let L (p : E × E) := -Real.log (X p.1 p.2) + Real.log (U p.1)
  let C := max |Real.log a| |Real.log b|
  have normlog {u : ℝ} (hu : u ∈ Set.Icc a b) : |Real.log u| ≤ C :=
    abs_le_max_abs_abs (Real.log_le_log ha hu.1) (Real.log_le_log (ha.trans_le hu.1) hu.2)
  have base : Integrable L P := by
    refine Integrable.of_bound (joint.log.neg.add (mU.comp measurable_fst).log).aestronglyMeasurable (C+C) ?_
    filter_upwards with p
    change |(-Real.log (X p.1 p.2)) + Real.log (U p.1)| ≤ C+C
    exact (abs_add_le _ _).trans (add_le_add ((abs_neg _).trans_le (normlog (bd _ _))) (normlog (ub _)))
  have rate (M : ℕ) (hM : 1 ≤ M) :
      |loss M - Real.log M -
        (∫ p, L p ∂(P))| ≤ (2*b/a)/Real.sqrt M := by
    have m1 : 1 ≤ (M:ℝ) := Nat.one_le_cast.mpr hM
    have m0 : 0 < (M:ℝ) := zero_lt_one.trans_le m1
    let T (w : (E × E) × (Fin M → E)) := (X w.1.1 w.1.2 + S M w.1.1 w.2)/M
    let D (w : (E × E) × (Fin M → E)) := Real.log (T w) - Real.log (U w.1.1)
    have zbd (p : E × E) (z : Fin M → E) : T (p,z) ∈ Set.Icc a (2*b) := by
      have hx := bd p.1 p.2
      have hs := sbd M p.1 z
      exact ⟨(le_div_iff₀ m0).mpr (by linarith only [ha,hx.1,hs.1]), (div_le_iff₀ m0).mpr (by linarith only [hx.2,hs.2,mul_nonneg (sub_nonneg.mpr m1) hb.le])⟩
    have mz : Measurable T := by
      unfold T S
      simp only [Finset.sum_apply]
      apply Measurable.div_const
      apply Measurable.add (joint.comp measurable_fst)
      apply Finset.measurable_sum
      intro i _
      have coords : Measurable (fun w : (E × E) × (Fin M → E) => (w.1.1, w.2 i)) := by fun_prop
      exact joint.comp coords
    have di : Integrable D ((P).prod (Q M)) := by
      refine Integrable.of_bound ?_ (max |Real.log a| |Real.log (2*b)| + C) ?_
      · exact (mz.log.sub (mU.comp (measurable_fst.comp measurable_fst)).log).aestronglyMeasurable
      · filter_upwards with w
        have hz := zbd w.1 w.2
        have hl := Real.log_le_log ha hz.1
        have hh := Real.log_le_log (ha.trans_le hz.1) hz.2
        have h := abs_sub (Real.log (T w)) (Real.log (U w.1.1))
        change |Real.log (T w) - Real.log (U w.1.1)| ≤ _
        exact h.trans (add_le_add (abs_le_max_abs_abs hl hh) (normlog (ub _)))
    have ident : loss M =
        (∫ p, L p ∂(P)) + Real.log M + ∫ w, D w ∂((P).prod (Q M)) := by
      unfold loss
      calc
        _ = ∫ w, (L w.1 + Real.log M) + D w ∂((P).prod (Q M)) := by
          apply integral_congr_ae
          filter_upwards with w
          have h := log_identity (X w.1.1 w.1.2) (S M w.1.1 w.2) (ha.trans_le (bd _ _).1)
            ((mul_nonneg m0.le ha.le).trans (sbd M _ _).1) M (by omega)
          simp only [S,Finset.sum_apply] at h
          dsimp only [D,L,T,S]
          simp only [Finset.sum_apply]
          linarith only [h]
        _ = _ := by
          have bi : Integrable (fun w : (E × E) × (Fin M → E) => L w.1 + Real.log M) ((P).prod (Q M)) :=
            (base.comp_fst (Q M)).add (integrable_const _)
          rw [integral_add bi di,
              integral_add (base.comp_fst (ν := Q M)) (integrable_const _)]
          simp [integral_fun_fst]
    rw [ident]
    rw [show ∀ x y z : ℝ, x+y+z-y-x=z by intros; ring]
    rw [integral_prod _ di]
    have rr := Real.sq_sqrt m0.le
    have rp := Real.sqrt_pos.mpr m0
    have r1 : 1 ≤ Real.sqrt (M:ℝ) := Real.one_le_sqrt.mpr m1
    apply le_trans (le_of_eq (Real.norm_eq_abs _).symm)
    have hinner (p : E × E) :
        ‖∫ z, D (p,z) ∂(Q M)‖ ≤ (2*b/a)/Real.sqrt M := by
      let G (z : Fin M → E) := (b + |S M p.1 z - M * U p.1|)/M/a
      have hg : Integrable (fun z => |S M p.1 z - M * U p.1|) (Q M) :=
        (((memLp_of_bounded (ae_of_all _ (sbd M p.1)) (sm M p.1).aestronglyMeasurable 1).integrable (by simp)).sub (integrable_const _)).abs
      have hgi : Integrable G (Q M) := (((integrable_const _).add hg).div_const _).div_const _
      calc
        _ ≤ ∫ z, ‖D (p,z)‖ ∂(Q M) := norm_integral_le_integral_norm _
        _ ≤ ∫ z, G z ∂(Q M) := by
          apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hgi
          filter_upwards with z
          apply (lipschitz (zbd p z).1 (ub p.1).1).trans
          apply div_le_div_of_nonneg_right _ ha.le
          have eq : T (p,z) - U p.1 = (X p.1 p.2 + (S M p.1 z - M * U p.1))/M := by
            dsimp only [T]
            rw [← add_sub_assoc, sub_div, mul_div_cancel_left₀ _ m0.ne']
          rw [eq,abs_div,abs_of_pos m0]
          apply div_le_div_of_nonneg_right _ m0.le
          have hx : |X p.1 p.2| ≤ b := by rw [abs_of_pos (ha.trans_le (bd p.1 p.2).1)]; exact (bd _ _).2
          exact (abs_add_le _ _).trans (add_le_add hx le_rfl)
        _ = (b + ∫ z, |S M p.1 z - M * U p.1| ∂(Q M))/M/a := by
          unfold G
          rw [integral_div,integral_div,integral_add (integrable_const _) hg]
          simp
        _ ≤ _ := by
          rw [div_le_div_iff₀ ha rp]
          have h := fluct M p.1
          calc
            _ ≤ ((b + Real.sqrt M*b)/M)*Real.sqrt M :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (add_le_add le_rfl h) m0.le) rp.le
            _ ≤ _ := by
              rw [div_mul_eq_mul_div, div_le_iff₀ m0, div_mul_cancel₀ _ ha.ne']
              linarith only [mul_nonneg (mul_nonneg hb.le rp.le) (sub_nonneg.mpr r1), congrArg (fun r : ℝ => r*b) rr]
    simpa using norm_integral_le_of_norm_le_const (ae_of_all (P) hinner)
  have limB : Tendsto (fun M : ℕ => loss M - Real.log M) atTop
      (𝓝 (∫ p, L p ∂P)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 1).mono fun M hM => rate M hM)
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact ⟨fun z => ha.trans_le (ub z).1,base,limB⟩

theorem aetherLpAffineLaw {N : ℕ} (Z : Set (Vec N)) (hZ : IsConvexBody Z) (lam τ : ℝ)
    (hlam : 0 < lam) (hτ : 0 < τ) (δ : Vec N → Vec N → ℝ) (hδ : IsNormSemimetric δ)
    (h k : Vec N → Vec N) (dh : DifferentiableOn ℝ h Z)
    (he : ∀ z ∈ Z, ∀ w ∈ Z, bodyModelCond τ δ Z k z w = expCond lam δ Z z w)
    (optimal : bodyCrossEntropy lam δ τ δ Z h ≤ bodyCrossEntropy lam δ τ δ Z k) :
    ∃ A : Vec N ≃ᵃ[ℝ] Vec N, ∀ z ∈ Z, h z = A z := by
  classical
  obtain ⟨ν,j,hn,hj,hd⟩ := hδ
  obtain ⟨nneg,nz,nn,cn,cd,sym⟩ := aetherLpMetricFacts δ ν j hn hj hd
  have diag (x : Vec N) : δ x x = 0 := by simp [hd, nz, hj.2.2]
  have hc := dh.continuousOn
  have scale := aetherLpConditionalScale Z hZ lam τ hτ δ cd sym diag h k hc he optimal
  have radii (x y u v : Vec N) (hx : x ∈ Z) (hy : y ∈ Z) (hu : u ∈ Z) (hv : v ∈ Z)
      (e : ν (x-y) = ν (u-v)) : ν (h x - h y) = ν (h u - h v) := by
    apply hj.1.injOn (nn _) (nn _)
    rw [← hd, ← hd, scale y hy x hx, scale v hv u hu, hd, hd, e]
  have dhat {x : Vec N} (hx : x ∈ interior Z) : DifferentiableAt ℝ h x :=
    (dh x (interior_subset hx)).differentiableAt (mem_interior_iff_mem_nhds.mp hx)
  let J := fderiv ℝ h
  have tangent (x v : Vec N) (hx : x ∈ interior Z) :
      HasDerivAt (fun t : ℝ => h (x + t • v)) (J x v) 0 := by
    have line : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
    have hd' : HasFDerivAt h (J x) (x + (0 : ℝ) • v) := by simpa using (dhat hx).hasFDerivAt
    exact hd'.comp_hasDerivAt 0 line
  have slopes (x v : Vec N) (hx : x ∈ interior Z) :
      Tendsto (fun t : ℝ => ν (t⁻¹ • (h (x + t • v) - h x))) (𝓝[≠] 0) (𝓝 (ν (J x v))) := by
    simpa [Function.comp_def] using cn.continuousAt.tendsto.comp (tangent x v hx).tendsto_slope_zero
  have deqr (x y v w : Vec N) (hx : x ∈ interior Z) (hy : y ∈ interior Z)
      (vw : ν v = ν w) : ν (J x v) = ν (J y w) := by
    have nearline (p u : Vec N) (hp : p ∈ interior Z) : ∀ᶠ t : ℝ in 𝓝[≠] 0, p + t • u ∈ Z := by
      have cont : Continuous (fun t : ℝ => p + t • u) := continuous_const.add (continuous_id.smul continuous_const)
      have nh : Z ∈ 𝓝 (p + (0 : ℝ) • u) := by simpa using mem_interior_iff_mem_nhds.mp hp
      exact (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) nh
    apply tendsto_nhds_unique (slopes x v hx)
    apply (slopes y w hy).congr'
    filter_upwards [nearline x v hx, nearline y w hy] with t tx ty
    rw [hn.smul, hn.smul, radii _ _ _ _ ty (interior_subset hy) tx (interior_subset hx) (by simp [hn.smul,vw])]
  have inj : Set.InjOn h Z := by
    intro x hx y hy e
    have eq0 := scale y hy x hx
    rw [e,diag] at eq0
    have dz : δ x y = 0 := (mul_eq_zero.mp eq0.symm).resolve_left (mul_pos hlam hτ).ne'
    have nv : ν (x - y) = 0 := hj.1.injOn (nn _) (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (by rw [← hd, dz, hj.2.2])
    exact sub_eq_zero.mp ((hn.eq_zero_iff _).mp nv)
  have regular (x : Vec N) (hx : x ∈ interior Z) : Function.Injective (J x) := by
    apply (LinearMap.ker_eq_bot (f := (J x).toLinearMap)).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change J x v = 0 at hv
    by_contra hv0
    have vpos := lt_of_le_of_ne (nn v) (Ne.symm (mt (hn.eq_zero_iff v).mp hv0))
    have hall (y : Vec N) (hy : y ∈ interior Z) (w : Vec N) : J y w = 0 := by
      let u := (ν w / ν v) • v
      have hu : ν u = ν w := by
        dsimp [u]
        rw [hn.smul, abs_of_nonneg (div_nonneg (nn w) vpos.le), div_mul_cancel₀ _ vpos.ne']
      have key := deqr x y u w hx hy hu
      have eqv : ν (J y w) = 0 := by
        rw [← key]
        simp [u,hv,nz]
      exact (hn.eq_zero_iff _).mp eqv
    have const (y : Vec N) (hy : y ∈ interior Z) : h y = h x := by
      apply hZ.1.interior.is_const_of_fderivWithin_eq_zero (dh.mono interior_subset) _ hy hx
      intro z hz
      rw [fderivWithin_of_isOpen isOpen_interior hz]
      exact ContinuousLinearMap.ext (hall z hz)
    have cont : Continuous (fun t : ℝ => x + t • v) := continuous_const.add (continuous_id.smul continuous_const)
    have near : ∀ᶠ t : ℝ in 𝓝[≠] 0, x + t • v ∈ interior Z :=
      (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (by simpa using isOpen_interior.mem_nhds hx)
    obtain ⟨t,hb,ht⟩ := (near.and self_mem_nhdsWithin).exists
    have same := inj (interior_subset hb) (interior_subset hx) (const _ hb)
    have tv : t • v = 0 := by simpa using same
    exact (smul_eq_zero.mp tv).elim ht hv0
  have op (x : Vec N) (hx : x ∈ interior Z) : h '' Z ∈ 𝓝 (h x) := by
    let B := h '' (Z \ interior Z)
    have cbnd : IsClosed B := ((hZ.2.1.diff isOpen_interior).image_of_continuousOn (hc.mono Set.diff_subset)).isClosed
    have outside : h x ∉ B := by
      rintro ⟨z,⟨hz,hnz⟩,eqh⟩
      exact hnz ((inj hz (interior_subset hx) eqh) ▸ hx)
    obtain ⟨r,hr,hrB⟩ := Metric.isOpen_iff.mp cbnd.isOpen_compl _ outside
    apply Metric.mem_nhds_iff.mpr
    refine ⟨r/2, by positivity, ?_⟩
    intro y hy
    have cy : ContinuousOn (fun z => ‖h z - y‖ ^ 2) Z := ((hc.sub continuousOn_const).norm).pow 2
    obtain ⟨z,hz,hminz⟩ := hZ.2.1.exists_isMinOn ⟨x,interior_subset hx⟩ cy
    have dd : dist (h z) y ≤ dist (h x) y := by
      have le := hminz (interior_subset hx)
      change ‖h z - y‖ ^ 2 ≤ ‖h x - y‖ ^ 2 at le
      simpa only [dist_eq_norm] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp le
    have zz : z ∈ interior Z := by
      by_contra hbad
      have bd := hrB (show h z ∈ Metric.ball (h x) r by
        have tri := dist_triangle (h z) y (h x)
        rw [dist_comm (h x) y] at dd
        change dist y (h x) < r/2 at hy
        change dist (h z) (h x) < r
        linarith only [dd,hy,tri])
      exact bd ⟨z,⟨hz,hbad⟩,rfl⟩
    have dz := (dhat zz).hasFDerivAt.sub_const y
    have zero := (hminz.isLocalMin (mem_interior_iff_mem_nhds.mp zz)).hasFDerivAt_eq_zero dz.norm_sq
    obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective (f := (J z).toLinearMap) (regular z zz) (h z - y)
    change J z v = h z - y at hv
    have ev := DFunLike.congr_fun zero v
    change 2 • inner ℝ (h z - y) (J z v) = (0 : ℝ) at ev
    rw [hv, real_inner_self_eq_norm_sq] at ev
    have hnz : ‖h z - y‖ = 0 := by simpa using ev
    exact ⟨z,hz,sub_eq_zero.mp (norm_eq_zero.mp hnz)⟩
  have rev (x y u v : Vec N) (hx : x ∈ Z) (hy : y ∈ Z) (hu : u ∈ Z) (hv : v ∈ Z)
      (e : ν (h x - h y) = ν (h u - h v)) : ν (x-y) = ν (u-v) := by
    apply hj.1.injOn (nn _) (nn _)
    rw [← hd, ← hd]
    apply mul_left_cancel₀ (mul_pos hlam hτ).ne'
    rw [← scale y hy x hx, ← scale v hv u hu, hd, hd, e]
  have mid (x : Vec N) (hx : x ∈ interior Z) :
      ∀ᶠ y in 𝓝 x, h (x + (1/2 : ℝ) • (y-x)) = h x + (1/2 : ℝ) • (h y-h x) := by
    clear * - hx hZ op dhat cn hn nn nz nneg rev inj
    have zx := mem_interior_iff_mem_nhds.mp hx
    have cx : ContinuousAt h x := (dhat hx).continuousAt
    have reflSource : ContinuousAt (fun p : Vec N × Vec N => x + (p.1-p.2)) (x,x) := continuousAt_const.add (continuousAt_fst.sub continuousAt_snd)
    have reflTarget : ContinuousAt (fun p : Vec N × Vec N => h x + (h p.1-h p.2)) (x,x) := by
      apply ContinuousAt.add continuousAt_const
      apply ContinuousAt.sub
      · exact ContinuousAt.comp (g := h) (f := Prod.fst) (x := (x,x)) cx continuousAt_fst
      · exact ContinuousAt.comp (g := h) (f := Prod.snd) (x := (x,x)) cx continuousAt_snd
    have mask : {p : Vec N × Vec N | x + (p.1-p.2) ∈ Z ∧ h x + (h p.1-h p.2) ∈ h '' Z} ∈ 𝓝 (x,x) :=
      inter_mem (reflSource.tendsto (by simpa using zx)) (reflTarget.tendsto (by simpa using op x hx))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at mask
    obtain ⟨U,hU,V,hV,mask⟩ := mask
    obtain ⟨W,hWV,hWo,hxW⟩ := mem_nhds_iff.mp hV
    let bad := (fun z => ν (z-x)) '' (Z \ W)
    have closed : IsClosed bad := ((hZ.2.1.diff hWo).image (cn.comp (continuous_id.sub continuous_const))).isClosed
    have good : 0 ∉ bad := by
      rintro ⟨z,⟨_,hnz⟩,hz⟩
      exact hnz (sub_eq_zero.mp ((hn.eq_zero_iff _).mp hz) ▸ hxW)
    let m := fun y => x + (1/2 : ℝ) • (y-x)
    have cm : Continuous m := by dsimp [m]; fun_prop
    have small := (cn.comp (cm.sub (continuous_const (y := x)))).continuousAt (x := x) |>.tendsto
    have small' : ∀ᶠ y in 𝓝 x, ν (m y - x) ∉ bad := small (by simpa [m,nz] using closed.isOpen_compl.mem_nhds good)
    have mz : ∀ᶠ y in 𝓝 x, m y ∈ Z := cm.continuousAt.tendsto (by simpa [m] using zx)
    filter_upwards [small',hU,zx,mz] with y hybad hyU hy hym
    let S := {z : Vec N | z ∈ Z ∧ ν (z-x) = ν (m y-x) ∧ ν (z-y) = ν (m y-x)}
    have refl (z : Vec N) (hz : z ∈ S) : x + (y-z) ∈ Z ∧ h x + (h y-h z) ∈ h '' Z := by
      have zz : z ∈ W := by
        by_contra hnz
        exact hybad ⟨z,⟨hz.1,hnz⟩,hz.2.1⟩
      exact mask (show (y,z) ∈ U ×ˢ V from ⟨hyU,hWV zz⟩)
    have mm : m y + m y = x+y := by dsimp [m]; module
    have sm : m y ∈ S := ⟨hym,rfl,by rw [show m y - y = -(m y - x) by linear_combination (norm := abel) mm, nneg]⟩
    have distRef (a b c : Vec N) : ν (a + (b-c) - a) = ν (c-b) := by
      rw [show a + (b-c) - a = -(c-b) by abel, nneg]
    have distRef' (a b c : Vec N) : ν (a + (b-c) - b) = ν (c-a) := by
      rw [show a + (b-c) - b = -(c-a) by abel, nneg]
    have sr (z : Vec N) (hz : z ∈ S) : m y + (m y-z) ∈ S := by
      rw [show m y + (m y-z) = x + (y-z) by rw [← add_sub_assoc,mm]; abel]
      exact ⟨(refl z hz).1,(distRef x y z).trans hz.2.2,(distRef' x y z).trans hz.2.1⟩
    have lift (z : S) : ∃ u : S, h u = h x + (h y-h z) := by
      obtain ⟨u,hu,heu⟩ := (refl z z.property).2
      have u1 := rev u x z y hu (interior_subset hx) z.property.1 hy (by rw [heu,distRef])
      have u2 := rev u y z x hu hy z.property.1 (interior_subset hx) (by rw [heu,distRef'])
      exact ⟨⟨u,hu,u1.trans z.property.2.2,u2.trans z.property.2.1⟩,heu⟩
    choose R hR using lift
    have invol : Function.Involutive R := by
      intro z
      apply Subtype.ext
      apply inj (R (R z)).property.1 z.property.1
      rw [hR,hR]
      abel
    let e := invol.toPerm R
    have iso (z w : S) : ν ((e z : Vec N) - e w) = ν ((z : Vec N) - w) := by
      apply rev _ _ _ _ (e z).property.1 (e w).property.1 z.property.1 w.property.1
      change ν (h (R z) - h (R w)) = _
      rw [hR,hR,show h x + (h y - h z) - (h x + (h y - h w)) = -(h z-h w) by abel,nneg]
    have bounded : ∃ C, ∀ z ∈ S, ν (z-m y) ≤ C := by
      refine ⟨ν (m y-x) + ν (x-m y), fun z hz => ?_⟩
      calc
        ν (z-m y) = ν ((z-x)+(x-m y)) := by congr 1; abel
        _ ≤ _ := (hn.add_le _ _).trans_eq (by rw [hz.2.1])
    have fixed := center_fixed hn nn nneg S (m y) sm sr bounded e iso
    have eqh := hR (⟨m y,sm⟩ : S)
    change (R ⟨m y,sm⟩ : Vec N) = m y at fixed
    rw [fixed] at eqh
    change h (m y) = h x + (h y - h (m y)) at eqh
    change h (m y) = _
    have sum : h (m y) + h (m y) = h x + h y := by linear_combination (norm := abel) eqh
    calc
      h (m y) = (1/2 : ℝ) • (h (m y) + h (m y)) := by module
      _ = _ := by rw [sum]; module
  let aff (x y : Vec N) := J x y + (h x - J x x)
  have daff (x y : Vec N) : HasFDerivAt (aff x) (J x) y := (J x).hasFDerivAt.add_const _
  have locally (x : Vec N) (hx : x ∈ interior Z) : h =ᶠ[𝓝 x] aff x := by
    clear * - hx mid tangent
    obtain ⟨r,hr,hm⟩ := Metric.mem_nhds_iff.mp (mid x hx)
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    let v := y-x
    let c := (1/2 : ℝ)
    have cpos : 0 < c := by norm_num [c]
    have clt : c < 1 := by norm_num [c]
    have bound (n : ℕ) : x + c^n • v ∈ Metric.ball x r := by
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg cpos.le _)]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ cpos.le clt.le)) hy
    have iter (n : ℕ) : h (x + c^n • v) - h x = c^n • (h y - h x) := by
      induction n with
      | zero => simp [v]
      | succ n ih =>
        have step := hm (bound n)
        change h (x + c • ((x + c^n • v) - x)) = h x + c • (h (x + c^n • v) - h x) at step
        rw [add_sub_cancel_left, ih, smul_smul, smul_smul, ← pow_succ'] at step
        rw [step,add_sub_cancel_left]
    have seq := (tangent x v hx).tendsto_slope_zero_right.comp (tendsto_pow_atTop_nhdsWithin_zero_of_lt_one cpos clt)
    have lim : Tendsto (fun _ : ℕ => h y - h x) atTop (𝓝 (J x v)) := by
      apply seq.congr
      intro n
      simp [Function.comp_apply,iter,smul_smul,cpos.ne']
    have key := tendsto_nhds_unique lim tendsto_const_nhds
    change J x (y-x) = h y - h x at key
    rw [map_sub] at key
    dsimp [aff]
    linear_combination (norm := abel) -key
  let _ : PreconnectedSpace (interior Z) := isPreconnected_iff_preconnectedSpace.mp hZ.1.interior.isPreconnected
  clear * - hZ h hc dh J daff locally regular
  have lc : IsLocallyConstant (fun z : interior Z => J z) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    have eqd := (locally z z.property).fderiv (𝕜 := ℝ)
    have ev : ∀ᶠ y in 𝓝 (z : Vec N), J y = J z := eqd.mono fun y eq => eq.trans (daff z y).fderiv
    exact continuous_subtype_val.continuousAt.tendsto ev
  obtain ⟨x,hx⟩ := hZ.2.2
  have same : Set.EqOn h (aff x) (interior Z) := by
    apply isOpen_interior.eqOn_of_fderiv_eq hZ.1.interior.isPreconnected (dh.mono interior_subset)
      (fun y _ => (daff x y).differentiableAt.differentiableWithinAt) _ hx
    · dsimp [aff]; abel
    · intro y hy
      rw [(daff x y).fderiv]
      exact lc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ (⟨y,hy⟩ : interior Z)) (Set.mem_univ ⟨x,hx⟩)
  let A := (J x).toLinearMap.toAffineMap + AffineMap.const ℝ (Vec N) (h x - J x x)
  have hi : Function.Injective A.linear := by
    intro u v huv
    apply regular x hx
    simpa [A] using huv
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  refine ⟨AffineEquiv.ofBijective (φ := A)
    ⟨A.linear_injective_iff.mp hi, A.linear_surjective_iff.mp hs⟩, fun y hy => ?_⟩
  have supp : Z ⊆ closure (interior Z) := by
    rw [hZ.1.closure_interior_eq_closure_of_nonempty_interior hZ.2.2]
    exact subset_closure
  have closed := hZ.2.1.isClosed.isClosed_eq hc (show ContinuousOn (aff x) Z from
    fun y _ => (daff x y).continuousAt.continuousWithinAt)
  have sub : interior Z ⊆ {z ∈ Z | h z = aff x z} := fun z hz => ⟨interior_subset hz,same hz⟩
  exact (closure_minimal sub closed (supp hy)).2

theorem aetherLpLimitLaw {N : ℕ} (Z : Set (Vec N)) (hZ : IsConvexBody Z) (lam τ : ℝ) (hτ : 0 < τ)
    (δ : Vec N → Vec N → ℝ) (hδ : IsNormSemimetric δ) (k : Vec N → Vec N)
    (hf : Set.MapsTo k Z Z) (hmeas : AEMeasurable k (volume.restrict Z)) :
    deltaInfoNCELimit lam δ τ δ Z k + Real.log (bodyVolume Z) =
      bodyCrossEntropy lam δ τ δ Z k := by
  classical
  obtain ⟨ν,j,hn,hj,hd⟩ := hδ
  obtain ⟨nneg,nz,nn,cn,cd,sym⟩ := aetherLpMetricFacts δ ν j hn hj hd
  have bounded := (hZ.2.1.prod hZ.2.1).bddAbove_image cd.continuousOn
  obtain ⟨B,hB⟩ := bounded
  have lower (x y : Vec N) : 0 ≤ δ x y := by
    rw [hd]
    exact hj.1.1 (nn _)
  have mass : 0 < volume Z := (IsOpen.measure_pos (μ := volume) isOpen_interior hZ.2.2).trans_le (measure_mono interior_subset)
  let _ : IsFiniteMeasure (volume.restrict Z) := ⟨by simpa using hZ.2.1.measure_lt_top (μ := volume)⟩
  let _ : IsProbabilityMeasure (bodyUnif Z) := ⟨by simpa [bodyUnif] using ENNReal.inv_mul_cancel mass.ne' (hZ.2.1.measure_ne_top (μ := volume))⟩
  let V (p : Vec N × Vec N) := Real.exp (-lam * δ p.1 p.2)
  have mv : Continuous V := (continuous_const.mul cd).rexp
  have iv (z : Vec N) : Integrable (fun w => V (z,w)) (volume.restrict Z) :=
    (mv.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hZ.2.1
  have cvp (z : Vec N) : 0 < expConst lam δ Z z := by
    change 0 < ∫ w in Z, V (z,w)
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (iv z)]
    simpa [Function.support, V, (Real.exp_pos _).ne'] using mass
  have mc : Measurable (expConst lam δ Z) := mv.stronglyMeasurable.integral_prod_right'.measurable
  let d (p : Vec N × Vec N) := expCond lam δ Z p.1 p.2
  have de (z w : Vec N) : d (z,w) = V (z,w) / expConst lam δ Z z := by simp only [d,expCond,V,sym w z]
  have md : Measurable d := (mv.measurable.comp measurable_swap).div (mc.comp measurable_fst)
  have dn (z : Vec N) : ∫⁻ w, ENNReal.ofReal (d (z,w)) ∂volume.restrict Z = 1 := by
    simp only [de]
    rw [← ofReal_integral_eq_lintegral_ofReal ((iv z).div_const _) (ae_of_all _ fun w => (div_pos (Real.exp_pos _) (cvp z)).le)]
    change ENNReal.ofReal (∫ w in Z, V (z,w) / expConst lam δ Z z) = 1
    rw [integral_div, show (∫ w in Z, V (z,w)) = expConst lam δ Z z from rfl, div_self (cvp z).ne', ENNReal.ofReal_one]
  let P := bodyPosPairLaw lam δ Z
  let _ : IsProbabilityMeasure P := ⟨by
    change ((bodyUnif Z).prod (volume.restrict Z)).withDensity _ Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_prod _ md.ennreal_ofReal.aemeasurable]
    simpa only [dn, lintegral_const, measure_univ, mul_one]⟩
  obtain ⟨v,hv⟩ := hZ.2.2.mono interior_subset
  let F (z : Vec N) := if hmeas.mk k z ∈ Z then hmeas.mk k z else v
  have mf : Measurable F := Measurable.ite (hmeas.measurable_mk hZ.2.1.measurableSet) hmeas.measurable_mk measurable_const
  have fr (z) : F z ∈ Z := by dsimp [F]; split <;> assumption
  have eV : k =ᵐ[volume.restrict Z] F := by
    filter_upwards [hmeas.ae_eq_mk, ae_restrict_mem hZ.2.1.measurableSet] with z he hz
    have hm : hmeas.mk k z ∈ Z := he ▸ hf hz
    exact he.trans (if_pos hm).symm
  have eU : k =ᵐ[bodyUnif Z] F := Measure.ae_smul_measure eV _
  have eP : ∀ᵐ p ∂P, k p.1 = F p.1 ∧ k p.2 = F p.2 :=
    (withDensity_absolutelyContinuous _ _).ae_le ((Measure.quasiMeasurePreserving_fst.ae eU).and (Measure.quasiMeasurePreserving_snd.ae eV))
  have eqLoss (M : ℕ) : deltaInfoNCE lam δ τ δ Z k M = deltaInfoNCE lam δ τ δ Z F M := by
    unfold deltaInfoNCE
    apply integral_congr_ae
    have ec : ∀ᵐ z ∂Measure.pi (fun _ : Fin M => bodyUnif Z), ∀ i, k (z i) = F (z i) :=
      ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin M => bodyUnif Z) i).quasiMeasurePreserving.ae eU
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae eP, Measure.quasiMeasurePreserving_snd.ae ec] with w hp hn
    simp only [hp.1,hp.2,hn]
  have bound (y x : Vec N) : |-δ (F y) (F x)| ≤ B := by
    rw [abs_neg,abs_of_nonneg (lower _ _)]
    exact hB ⟨(F y,F x),⟨fr y,fr x⟩,rfl⟩
  let X (y x : Vec N) := Real.exp (-δ (F y) (F x)/τ)
  let a := Real.exp (-(B)/τ)
  let b := Real.exp (B/τ)
  have bd (y x : Vec N) : X y x ∈ Set.Icc a b := by
    exact ⟨Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (abs_le.mp (bound y x)).1 hτ.le),
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (abs_le.mp (bound y x)).2 hτ.le)⟩
  have joint : Measurable (fun p : Vec N × Vec N => X p.1 p.2) :=
    ((cd.measurable.comp ((mf.comp measurable_fst).prodMk (mf.comp measurable_snd))).neg.div_const τ).exp
  let U (y : Vec N) := ∫ x, X y x ∂(bodyUnif Z)
  let L (p : Vec N × Vec N) := -(-δ (F p.1) (F p.2) / τ) + Real.log (U p.1)
  have ha : 0 < a := Real.exp_pos _
  have aux := iidLimit P (bodyUnif Z) X joint a b ha (Real.exp_pos _) bd
  have base : Integrable L P := by simpa only [X, Real.log_exp] using aux.2.1
  have limB : Tendsto (fun M : ℕ => deltaInfoNCE lam δ τ δ Z F M - Real.log M) atTop
      (𝓝 (∫ p, L p ∂P)) := by simpa only [deltaInfoNCE, P, L, U, X, Real.log_exp] using aux.2.2
  have vol : 0 < bodyVolume Z := ENNReal.toReal_pos mass.ne' (hZ.2.1.measure_ne_top (μ := volume))
  have partition (z : Vec N) (hz : k z = F z) :
      bodyModelConst τ δ Z k z = bodyVolume Z * U z := by
    unfold U bodyUnif
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    change _ = bodyVolume Z * ((bodyVolume Z)⁻¹ * _)
    rw [← mul_assoc, mul_inv_cancel₀ vol.ne', one_mul]
    unfold bodyModelConst
    apply integral_congr_ae
    filter_upwards [eV] with w hw
    rw [hw,hz,sym]
  let H (p : Vec N × Vec N) := L p + Real.log (bodyVolume Z)
  have ih : Integrable H P := base.add (integrable_const _)
  have he (z w : Vec N) (hz : k z = F z) (hw : k w = F w) :
      H (z,w) = -Real.log (bodyModelCond τ δ Z k z w) := by
    have up := aux.1 z
    unfold bodyModelCond
    rw [partition z hz, Real.log_div (Real.exp_pos _).ne' (mul_pos vol up).ne',
      Real.log_exp, Real.log_mul vol.ne' up.ne', hw,hz,sym (F w) (F z)]
    dsimp only [H,L]
    ring
  let ρ := (bodyUnif Z).prod (volume.restrict Z)
  have ft : ∀ᵐ p ∂ρ, ENNReal.ofReal (d p) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have iw := (integrable_withDensity_iff_integrable_smul' md.ennreal_ofReal ft).mp ih
  have idCE : (∫ p, L p ∂P) + Real.log (bodyVolume Z) =
      bodyCrossEntropy lam δ τ δ Z k := by
    calc
      _ = ∫ p, H p ∂P := by simp [H, integral_add base (integrable_const _)]
      _ = ∫ p, (ENNReal.ofReal (d p)).toReal • H p ∂ρ :=
        integral_withDensity_eq_integral_toReal_smul md.ennreal_ofReal ft H
      _ = _ := by
        rw [integral_prod _ iw]
        unfold bodyCrossEntropy bodyCondCrossEntropy
        apply integral_congr_ae
        filter_upwards [eU] with z hz
        apply integral_congr_ae
        filter_upwards [eV] with w hw
        have dp : 0 ≤ d (z,w) := by rw [de]; exact (div_pos (Real.exp_pos _) (cvp z)).le
        rw [ENNReal.toReal_ofReal dp, he z w hz hw, smul_eq_mul]
  rw [← idCE]
  unfold deltaInfoNCELimit
  simp only [eqLoss, limB.limUnder_eq]

theorem aetherLpAffineIdentifiability {N K : ℕ} (hNK : N ≤ K) (Z : Set (Vec N))
    (hZ : IsConvexBody Z) (τ : ℝ) (hτ : 0 < τ)
    (δ : Vec N → Vec N → ℝ) (hδ : IsNormSemimetric δ)
    (X : Set (Vec K)) (g : Vec N → Vec K) (hgX : ∀ z ∈ Z, g z ∈ X) (hg_inj : Set.InjOn g Z)
    (hg_diff : DifferentiableOn ℝ g Z)
    (F : Set (Vec K → Vec N))
    (hF : ∀ f' ∈ F, (∀ x ∈ X, f' x ∈ Z) ∧ AEMeasurable (f' ∘ g) (volume.restrict Z))
    (hflex : ∃ f₀ ∈ F, ∀ z ∈ Z, ∀ z' ∈ Z,
      bodyModelCond τ δ Z (f₀ ∘ g) z z' = expCond 1 δ Z z z')
    (f : Vec K → Vec N) (hfF : f ∈ F) (hf_diff : DifferentiableOn ℝ f X)
    (hmin : ∀ f' ∈ F,
      deltaInfoNCELimit 1 δ τ δ Z (f ∘ g) ≤ deltaInfoNCELimit 1 δ τ δ Z (f' ∘ g)) :
    ∃ A : Vec N ≃ᵃ[ℝ] Vec N, ∀ z ∈ Z, f (g z) = A z := by
  classical
  have val (u) (hu : u ∈ F) := aetherLpLimitLaw Z hZ 1 τ hτ δ hδ (u ∘ g)
    (fun z hz => (hF u hu).1 _ (hgX z hz)) (hF u hu).2
  obtain ⟨u,hu,he⟩ := hflex
  apply aetherLpAffineLaw Z hZ 1 τ zero_lt_one hτ δ hδ (f ∘ g) (u ∘ g) (hf_diff.comp hg_diff hgX) he
  linarith only [hmin u hu, val f hfF, val u hu]

end ContrastiveInverts

open Set
namespace ContrastiveInverts

private theorem strict_defect {F : ℝ → ℝ} (hF : StrictConvexOn ℝ (Ici 0) F)
    (h0 : F 0 = 0) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    2*(F (a^2)+F (b^2)) < F ((a+b)^2)+F ((a-b)^2) := by
  have scale (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      F x < x/(x+y)*F (x+y) := by
    have hz := add_pos hx hy
    have hh := hF.2 (show x+y ∈ Ici (0:ℝ) from hz.le) (Set.mem_Ici.mpr (le_rfl : (0:ℝ) ≤ 0))
      hz.ne' (div_pos hx hz) (div_pos hy hz)
      (show x/(x+y)+y/(x+y)=1 by field_simp)
    simp only [smul_eq_mul,h0,mul_zero,add_zero] at hh
    rwa [div_mul_cancel₀ x hz.ne'] at hh
  have x := scale (a^2) (b^2) (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hb)
  have y := scale (b^2) (a^2) (sq_pos_of_ne_zero hb) (sq_pos_of_ne_zero ha)
  rw [add_comm (b^2) (a^2)] at y
  have hlt := add_lt_add x y
  rw [← add_mul,← add_div,div_self (by positivity),one_mul] at hlt
  have hm := hF.convexOn.2 (Set.mem_Ici.mpr (sq_nonneg (a+b)))
    (Set.mem_Ici.mpr (sq_nonneg (a-b)))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hm
  rw [show 1/2*(a+b)^2+1/2*(a-b)^2=a^2+b^2 by ring] at hm
  linarith only [hlt,hm]

theorem aetherLpDisjointDefect (p a b : ℝ) (hp : 0 < p) (hp2 : p ≠ 2) :
    let D := (p-2)*(|a+b|^p + |a-b|^p - 2*(|a|^p + |b|^p))
    0 ≤ D ∧ (D = 0 ↔ a = 0 ∨ b = 0) := by
  dsimp only
  by_cases ha : a = 0
  · subst a
    simp [abs_neg,Real.zero_rpow hp.ne',two_mul]
  by_cases hb : b = 0
  · subst b
    simp [Real.zero_rpow hp.ne',two_mul]
  let q := p/2
  have hq : 0 < q := by dsimp [q]; linarith
  have ev (x : ℝ) : (x^2)^q = |x|^p := by
    rw [← sq_abs x, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg x), show 2*q=p by dsimp [q]; ring]
  have hs : 0 < (p-2)*(|a+b|^p+|a-b|^p-2*(|a|^p+|b|^p)) := by
    rcases lt_or_gt_of_ne hp2 with h|h
    · have hq' : q < 1 := by dsimp [q]; linarith
      have hm := strict_defect (Real.strictConcaveOn_rpow hq hq').neg
        (by simp [Real.zero_rpow hq.ne']) a b ha hb
      change 2*(-((a^2)^q) + -((b^2)^q)) < -(((a+b)^2)^q) + -(((a-b)^2)^q) at hm
      simp only [ev] at hm
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith only [hm])
    · have hq' : 1 < q := by dsimp [q]; linarith
      have hm := strict_defect (strictConvexOn_rpow hq') (Real.zero_rpow hq.ne') a b ha hb
      simp only [ev] at hm
      exact mul_pos (by linarith) (by linarith only [hm])
  exact ⟨hs.le,by simp [hs.ne',ha,hb]⟩
end ContrastiveInverts
end

open MeasureTheory Filter Topology

namespace ContrastiveInverts

theorem _root_.solution {N K : ℕ} (hNK : N ≤ K) (Z : Set (Vec N))
    (hZ : IsConvexBody Z) (α : ℝ) (hα : 1 ≤ α) (hα2 : α ≠ 2)
    (δ : Vec N → Vec N → ℝ) (hδ : ∃ j : ℝ → ℝ, IsReparam j ∧ ∀ a b, δ a b = j (lpDist α a b))
    (s τ : ℝ) (hs : 0 < s) (hτ : 0 < τ)
    (X : Set (Vec K)) (g : Vec N → Vec K) (hgX : ∀ z ∈ Z, g z ∈ X) (hg_inj : Set.InjOn g Z)
    (hg_diff : DifferentiableOn ℝ g Z)
    (F : Set (Vec K → Vec N))
    (hF : ∀ f' ∈ F, (∀ x ∈ X, f' x ∈ Z) ∧ AEMeasurable (f' ∘ g) (volume.restrict Z))
    (hflex : ∃ f₀ ∈ F, ∀ z ∈ Z, ∀ z' ∈ Z,
      bodyModelCond τ (fun a b => s * δ a b) Z (f₀ ∘ g) z z' = expCond 1 δ Z z z')
    (f : Vec K → Vec N) (hfF : f ∈ F) (hf_diff : DifferentiableOn ℝ f X)
    (hmin : ∀ f' ∈ F,
      deltaInfoNCELimit 1 δ τ (fun a b => s * δ a b) Z (f ∘ g) ≤
        deltaInfoNCELimit 1 δ τ (fun a b => s * δ a b) Z (f' ∘ g)) :
    ∃ (σ : Equiv.Perm (Fin N)) (ε : Fin N → ℝ) (c : ℝ) (b : Vec N),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ 0 < c ∧
        ∀ z ∈ Z, ∀ i, f (g z) i = c * ε i * z (σ i) + b i := by
  classical
  obtain ⟨j,hj,hd⟩ := hδ
  have hp : 0 < α := zero_lt_one.trans_le hα
  let p := ENNReal.ofReal α
  have pr : p.toReal = α := ENNReal.toReal_ofReal hp.le
  letI : Fact (1 ≤ p) := ⟨by simpa [p, ← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hα⟩
  let T (x : Vec N) : PiLp p (fun _ : Fin N => ℝ) := WithLp.toLp p (WithLp.ofLp x)
  let ν (x : Vec N) := ‖T x‖
  let S (x : Vec N) := ∑ i, |x i| ^ α
  have form (x) : ν x = (S x) ^ (1 / α) := by
    simpa [ν,S,pr,Real.norm_eq_abs,T] using PiLp.norm_eq_sum (pr.symm ▸ hp) (T x)
  have hn : IsNormFn ν := by
    constructor
    · intro x
      change ‖T x‖ = 0 ↔ _
      rw [norm_eq_zero]
      exact ⟨fun h => congrArg (fun y : PiLp p (fun _ : Fin N => ℝ) => WithLp.toLp 2 (WithLp.ofLp y)) h, fun h => h ▸ rfl⟩
    · intro c x
      exact norm_smul c (T x)
    · intro x y
      exact norm_add_le (T x) (T y)
  have d (x y) : δ x y = j (ν (x-y)) := by rw [hd,form]; rfl
  have metric : IsNormSemimetric δ := ⟨ν,j,hn,hj,d⟩
  let t := τ / s
  have ht : 0 < t := div_pos hτ hs
  have temp (x : ℝ) : -(s*x)/τ = -x/t := by dsimp [t]; field_simp <;> ring
  obtain ⟨u,hu,he⟩ := hflex
  simp only [bodyModelCond,bodyModelConst,temp] at he
  have he' : ∀ z ∈ Z, ∀ w ∈ Z, bodyModelCond t δ Z (u ∘ g) z w = expCond 1 δ Z z w := he
  have val (v) (hv : v ∈ F) := ContrastiveInverts.aetherLpLimitLaw Z hZ 1 t ht δ metric (v ∘ g)
    (fun z hz => (hF v hv).1 _ (hgX z hz)) (hF v hv).2
  have hm := hmin u hu
  simp only [deltaInfoNCELimit,deltaInfoNCE,temp] at hm
  change deltaInfoNCELimit 1 δ t δ Z (f ∘ g) ≤ deltaInfoNCELimit 1 δ t δ Z (u ∘ g) at hm
  have opt : bodyCrossEntropy 1 δ t δ Z (f ∘ g) ≤ bodyCrossEntropy 1 δ t δ Z (u ∘ g) := by
    linarith only [hm,val f hfF,val u hu]
  have diff := hf_diff.comp hg_diff hgX
  obtain ⟨A,hA⟩ := ContrastiveInverts.aetherLpAffineLaw Z hZ 1 t zero_lt_one ht δ metric _ _ diff he' opt
  obtain ⟨_,nz,nn,_,cd,sym⟩ := ContrastiveInverts.aetherLpMetricFacts δ ν j hn hj d
  have diag (x) : δ x x = 0 := by simp [d,nz,hj.2.2]
  have scale := ContrastiveInverts.aetherLpConditionalScale Z hZ 1 t ht δ cd sym diag _ _ diff.continuousOn he' opt
  obtain ⟨x,hx⟩ := hZ.2.2
  have hxZ := interior_subset hx
  have nearline (v : Vec N) : ∀ᶠ r : ℝ in 𝓝[>] 0, r • v + x ∈ Z := by
    have cont : Continuous (fun r : ℝ => r • v + x) := (continuous_id.smul continuous_const).add continuous_const
    exact (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (by simpa using mem_interior_iff_mem_nhds.mp hx)
  have eqr (v w : Vec N) (eq : ν v = ν w) : ν (A.linear v) = ν (A.linear w) := by
    have ev : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r • v + x ∈ Z ∧ r • w + x ∈ Z := by
      filter_upwards [self_mem_nhdsWithin, nearline v, nearline w] with r hr hv hw using ⟨hr,hv,hw⟩
    obtain ⟨r,hr,hv,hw⟩ := ev.exists
    have eqδ (a : Vec N) (ha : r • a + x ∈ Z) :
        j (|r| * ν (A.linear a)) = (1*t) * j (|r| * ν a) := by
      have H := scale x hxZ _ ha
      have shift : A (r • a + x) = A.linear (r • a) + A x := A.map_vadd _ _
      simpa only [hA _ ha,hA _ hxZ,d,shift,add_sub_cancel_right,map_smul,hn.smul] using H
    have H : j (|r| * ν (A.linear v)) = j (|r| * ν (A.linear w)) := by rw [eqδ v hv,eqδ w hw,eq]
    exact mul_left_cancel₀ (abs_ne_zero.mpr (ne_of_gt hr)) (hj.1.injOn (Set.mem_Ici.mpr (mul_nonneg (abs_nonneg _) (nn _))) (Set.mem_Ici.mpr (mul_nonneg (abs_nonneg _) (nn _))) H)
  cases isEmpty_or_nonempty (Fin N) with
  | inl h =>
    exact ⟨Equiv.refl _,fun _ => 1,1,0,fun _ => Or.inl rfl,one_pos,fun _ _ i => isEmptyElim i⟩
  | inr h =>
    let e (i : Fin N) : Vec N := PiLp.single 2 i 1
    have Sp (v : Vec N) : ν v ^ α = S v := by
      rw [form, ← Real.rpow_mul (show 0 ≤ S v by dsimp [S]; positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
    have Se (i) : S (e i) = 1 := by
      simp [S,e,PiLp.single_apply,apply_ite (fun x : ℝ => |x| ^ α),Real.zero_rpow hp.ne']
    have en (i) : ν (e i) = 1 := by simp [form,Se]
    let V (i : Fin N) := A.linear (e i)
    let k : Fin N := Classical.choice h
    let c := ν (V k)
    have nzV (i) : V i ≠ 0 := by
      intro hz
      have H : e i = 0 := A.linear.injective (hz.trans (map_zero _).symm)
      simpa [H,nz] using en i
    have cp : 0 < c := lt_of_le_of_ne (nn _) (Ne.symm (mt (hn.eq_zero_iff _).mp (nzV k)))
    have dil (v : Vec N) : S (A.linear v) = c ^ α * S v := by
      have H := eqr v (ν v • e k) (by simp [hn.smul,abs_of_nonneg (nn _),en])
      rw [map_smul,hn.smul,abs_of_nonneg (nn _)] at H
      rw [← Sp, H, Real.mul_rpow (nn _) (nn _),Sp,mul_comm]
    let D (a b : ℝ) := (α-2)*(|a+b|^α + |a-b|^α - 2*(|a|^α + |b|^α))
    have defsum (a b : Vec N) : ∑ i, D (a i) (b i) =
        (α-2)*(S (a+b) + S (a-b) - 2*(S a + S b)) := by
      simp only [D,S,PiLp.add_apply,PiLp.sub_apply,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    have dis (i j : Fin N) (ij : i ≠ j) (r : Fin N) : V i r = 0 ∨ V j r = 0 := by
      have zero : ∑ r, D (e i r) (e j r) = 0 := by
        apply Finset.sum_eq_zero
        intro r _
        apply (ContrastiveInverts.aetherLpDisjointDefect _ _ _ hp hα2).2.mpr
        by_cases ri : r = i
        · subst r; exact Or.inr (by simp [e,ij])
        · exact Or.inl (by simp [e,ri])
      rw [defsum] at zero
      have total : ∑ r, D (V i r) (V j r) = 0 := by
        rw [defsum]
        dsimp only [V]
        rw [← map_add, ← map_sub,dil,dil,dil,dil]
        linear_combination c ^ α * zero
      exact (ContrastiveInverts.aetherLpDisjointDefect _ _ _ hp hα2).2.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun a _ => (ContrastiveInverts.aetherLpDisjointDefect α (V i a) (V j a) hp hα2).1)).mp total r (Finset.mem_univ _))
    have someRow (i) : ∃ r, V i r ≠ 0 := by
      by_contra! hn'
      exact nzV i (by ext r; exact hn' r)
    choose row hit using someRow
    have inj : Function.Injective row := by
      intro i j eq
      by_contra ne
      exact (dis i j ne (row i)).elim (hit i) (by rw [eq]; exact hit j)
    let ρ := Equiv.ofBijective row ⟨inj,Finite.surjective_of_injective inj⟩
    have off (i r : Fin N) (hr : r ≠ ρ i) : V i r = 0 := by
      obtain ⟨j,rfl⟩ := ρ.surjective r
      exact (dis i j (fun eq => hr (eq ▸ rfl)) (ρ j)).resolve_right (hit j)
    have mag (i) : |V i (ρ i)| = c := by
      apply (Real.rpow_left_inj (abs_nonneg _) cp.le hp.ne').mp
      have H := dil (e i)
      change S (V i) = _ at H
      rw [Se,mul_one] at H
      rw [← H]
      symm
      apply Fintype.sum_eq_single (ρ i)
      intro r hr
      simp [off i r hr, Real.zero_rpow hp.ne']
    let ε (i : Fin N) : ℝ := if 0 ≤ V (ρ.symm i) i then 1 else -1
    refine ⟨ρ.symm,ε,c,A 0,fun i => by dsimp [ε]; split <;> simp,cp,?_⟩
    intro z hz i
    have coeff : V (ρ.symm i) i = c * ε i := by
      have H := mag (ρ.symm i)
      rw [ρ.apply_symm_apply] at H
      dsimp [ε]
      split <;> rename_i hh
      · simpa [abs_of_nonneg hh] using H
      · rw [abs_of_neg (lt_of_not_ge hh)] at H; linarith
    have expand : ∑ k, z k • e k = z := by
      simpa [e] using (PiLp.basisFun 2 ℝ (Fin N)).sum_repr z
    have linear : A.linear z i = z (ρ.symm i) * V (ρ.symm i) i := by
      let L := (PiLp.projₗ (p := 2) (𝕜 := ℝ) (β := fun _ : Fin N => ℝ) i).comp A.linear.toLinearMap
      change L z = _
      conv_lhs => rw [← expand,map_sum]
      simp only [map_smul,smul_eq_mul]
      apply Fintype.sum_eq_single (ρ.symm i)
      intro k hk
      change z k * V k i = 0
      rw [off k i (fun he => hk (by rw [he,ρ.symm_apply_apply])),mul_zero]
    have shift : A (z + 0) = A.linear z + A 0 := A.map_vadd _ _
    rw [add_zero] at shift
    change (f ∘ g) z i = _
    rw [hA _ hz,shift,PiLp.add_apply,linear,coeff]
    ring

end ContrastiveInverts
