-- Prove2me | solution 1 for VolunteerNotify.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:12:11.083612+00:00
-- url     : https://prove2.me/submissions/9478054b-b58a-4a54-8bb0-5142559b979d

import Mathlib
import Definitions.hex_b4.hex_fe.Def_VolunteerNotify_IsExAnte
import Definitions.hex_b8.hex_bb.Def_VolunteerNotify_Process
import Definitions.hex_6e.hex_a4.Def_VolunteerNotify_Supplement_sdnProb

open MeasureTheory

open VolunteerNotify
open VolunteerNotify.Supplement

/-- Theorem 3, Manshadi–Rodilitz, arXiv:2002.08474v7, p.46: if the MDHR of the inter-activity time
distribution is `q`, then the scaled-down notification policy of Algorithm 2 is
`(1/(2 − q))(1 − 1/e)`-competitive, that is (Definition 3, p.12), for every instance `I`,
`POL_I ≥ (1/(2 − q))(1 − 1/e) LP_I`.

**Formalization Note.** The offline phase is `IsExAnte I xstar` (5) and `sdnBeta`; the online
phase is `P`, the process notifying independently with probabilities `sdnProb I xstar`. The
statement is for every instance, every value of (5), and every probability space carrying the
process, exactly as the published Theorem 1. -/
theorem solution {V S T : ℕ} (I : Instance V S T) (xstar : Decision V S T)
    (hx : IsExAnte I xstar) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : Process I (sdnProb I xstar) μ) :
    1 / (2 - mdhr I.g) * (1 - 1 / Real.exp 1) * lpValue I ≤ POL P := by
      classical
      let pr : ((Prim V S T → ℕ) → Prop) → ℝ := fun Pp => μ.real {ω | Pp (fun i => P.prim i ω)}
      have hmeasF : Measurable (fun ω (i : Prim V S T) => P.prim i ω) :=
        measurable_pi_lambda _ P.measurable_prim
      have M : ∀ Pp : (Prim V S T → ℕ) → Prop, MeasurableSet {ω | Pp (fun i => P.prim i ω)} := by
        intro Pp
        exact hmeasF ((Set.to_countable {a : Prim V S T → ℕ | Pp a}).measurableSet)
      have L : ∀ (K : Finset (Prim V S T)) (Pp Qq : (Prim V S T → ℕ) → Prop),
          (∀ a a', (∀ i ∉ K, a i = a' i) → (Pp a ↔ Pp a')) →
          (∀ a a', (∀ i ∈ K, a i = a' i) → (Qq a ↔ Qq a')) →
          pr (fun a => Pp a ∧ Qq a) = pr Pp * pr Qq := by
        intro K Pp Qq hP hQ
        have hind := P.indep.indepFun_finset (Finset.univ \ K) K disjoint_sdiff_self_left
          P.measurable_prim
        let eP : ((Finset.univ \ K : Finset _) → ℕ) → (Prim V S T → ℕ) :=
          fun r i => if h : i ∈ Finset.univ \ K then r ⟨i, h⟩ else 0
        let eQ : (K → ℕ) → (Prim V S T → ℕ) := fun r i => if h : i ∈ K then r ⟨i, h⟩ else 0
        have h1 : {ω | Pp (fun i => P.prim i ω)} =
            (fun ω (i : (Finset.univ \ K : Finset _)) => P.prim i ω) ⁻¹' {r | Pp (eP r)} := by
          ext ω
          simp only [Set.mem_setOf_eq, Set.mem_preimage]
          apply hP
          intro i hi
          simp [eP, hi]
        have h2 : {ω | Qq (fun i => P.prim i ω)} =
            (fun ω (i : K) => P.prim i ω) ⁻¹' {r | Qq (eQ r)} := by
          ext ω
          simp only [Set.mem_setOf_eq, Set.mem_preimage]
          apply hQ
          intro i hi
          simp [eQ, hi]
        have h3 : {ω | Pp (fun i => P.prim i ω) ∧ Qq (fun i => P.prim i ω)} =
            {ω | Pp (fun i => P.prim i ω)} ∩ {ω | Qq (fun i => P.prim i ω)} := rfl
        show μ.real _ = μ.real _ * μ.real _
        rw [h3, h1, h2]
        simp only [measureReal_def]
        rw [hind.measure_inter_preimage_eq_mul _ _ ((Set.to_countable _).measurableSet)
          ((Set.to_countable _).measurableSet), ENNReal.toReal_mul]
      have U : ∀ {ι : Type} (s : Finset ι) (B : ι → (Prim V S T → ℕ) → Prop),
          (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a, B i a → B j a → False) →
          pr (fun a => ∃ i ∈ s, B i a) = ∑ i ∈ s, pr (B i) := by
        intro ι s B hB
        have : {ω | ∃ i ∈ s, B i (fun k => P.prim k ω)} = ⋃ i ∈ s, {ω | B i (fun k => P.prim k ω)} := by
          ext ω; simp
        show μ.real _ = _
        rw [this, measureReal_biUnion_finset]
        · intro i hi j hj hij
          exact Set.disjoint_left.mpr fun ω h1 h2 => hB i hi j hj hij _ h1 h2
        · intro i _; exact M _
      have U2 : ∀ Pp Qq : (Prim V S T → ℕ) → Prop, (∀ a, Pp a → Qq a → False) →
          pr (fun a => Pp a ∨ Qq a) = pr Pp + pr Qq := by
        intro Pp Qq h
        show μ.real ({ω | Pp (fun i => P.prim i ω)} ∪ {ω | Qq (fun i => P.prim i ω)}) = _
        exact measureReal_union (Set.disjoint_left.mpr fun ω h1 h2 => h _ h1 h2) (M _)
      have Ucompl : ∀ Pp : (Prim V S T → ℕ) → Prop, pr (fun a => ¬ Pp a) = 1 - pr Pp := by
        intro Pp
        show μ.real ({ω | Pp (fun i => P.prim i ω)}ᶜ) = _
        rw [measureReal_compl (M _), probReal_univ]
      have Umono : ∀ Pp Qq : (Prim V S T → ℕ) → Prop, (∀ a, Pp a → Qq a) → pr Pp ≤ pr Qq := by
        intro Pp Qq h
        exact measureReal_mono (fun ω hω => h _ hω)
      have Usingle : ∀ i n, pr (fun a => a i = n) = primMass I (sdnProb I xstar) i n := by
        intro i n
        exact P.law i n
      have Ucongr : ∀ Pp Qq : (Prim V S T → ℕ) → Prop, (∀ a, Pp a ↔ Qq a) → pr Pp = pr Qq := by
        intro Pp Qq h
        show μ.real _ = μ.real _
        congr 1; ext ω; exact h _
      -- analytic facts
      have hG : ∀ n, 0 ≤ 1 - cdf I.g n := by
        intro n
        have := sum_le_hasSum (Finset.range (n+1)) (fun i _ => I.g_nonneg i) I.g_hasSum
        unfold cdf; linarith
      have hhaz0 : ∀ τ, 0 ≤ hazard I.g τ := by
        intro τ; unfold hazard; split_ifs
        · norm_num
        · exact div_nonneg (I.g_nonneg _) (hG _)
      have hbdd : BddBelow (Set.range fun τ : ℕ => hazard I.g (τ + 1)) := ⟨0, by
        rintro _ ⟨τ, rfl⟩; exact hhaz0 _⟩
      have hq0 : 0 ≤ mdhr I.g := le_ciInf fun τ => hhaz0 _
      have hq1 : mdhr I.g ≤ 1 := by
        have h : mdhr I.g ≤ hazard I.g (0 + 1) := ciInf_le hbdd 0
        have hc0 : cdf I.g 0 = 0 := by simp [cdf, I.g_zero]
        have hg1 : I.g 1 ≤ 1 := le_hasSum I.g_hasSum 1 (fun j _ => I.g_nonneg j)
        unfold hazard at h
        simp [hc0] at h
        linarith
      have hGstep : ∀ n, 1 - cdf I.g (n+1) ≤ (1 - mdhr I.g) * (1 - cdf I.g n) := by
        intro n
        have h : mdhr I.g ≤ hazard I.g (n + 1) := ciInf_le hbdd n
        have hcs : cdf I.g (n+1) = cdf I.g n + I.g (n+1) := by
          simp [cdf, Finset.sum_range_succ _ (n+1)]
        rw [hcs]
        unfold hazard at h
        simp only [Nat.add_sub_cancel] at h
        split_ifs at h with h0
        · rw [h0]; have := I.g_nonneg (n+1); nlinarith
        · have hpos : 0 < 1 - cdf I.g n := lt_of_le_of_ne (hG n) (Ne.symm h0)
          rw [le_div_iff₀ hpos] at h
          nlinarith
      -- feasibility of xstar
      have hfeas : xstar ∈ feasibleSet I := by
        obtain ⟨xLP, xAA, xSQ, m, hm, hLP, hAA, hSQ, hor, -, -, -⟩ := hx
        rcases hor with rfl | rfl | rfl
        · exact hLP.1
        · obtain ⟨xs, ys, h0, hstep, rfl⟩ := hAA
          have hmpos : (0:ℝ) < m := by exact_mod_cast hm
          have key : ∀ i ≤ m, ∀ v, (∀ s t, 0 ≤ xs i v s t ∧ xs i v s t ≤ i / m) ∧
              ∀ t : Fin T, ∑ τ ∈ Finset.Iic t, ∑ s, I.lam s τ * xs i v s τ *
                (1 - cdf I.g ((t : ℕ) - (τ : ℕ))) ≤ i / m := by
            intro i
            induction i with
            | zero =>
              intro _ v
              simp [h0]
            | succ i ih =>
              intro hi v
              obtain ⟨hy1, -, hy3⟩ := hstep i (by omega)
              obtain ⟨ih1, ih2⟩ := ih (by omega) v
              obtain ⟨hyb, hyc⟩ := hy1 v
              rw [hy3]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              refine ⟨fun s t => ?_, fun t => ?_⟩
              · obtain ⟨a1, a2⟩ := ih1 s t
                obtain ⟨b1, b2⟩ := hyb s t
                push_cast
                constructor
                · positivity
                · have : 1 / (m:ℝ) * ys (i + 1) v s t ≤ 1 / m := by
                    rw [div_mul_eq_mul_div, one_mul]; exact div_le_div_of_nonneg_right b2 hmpos.le
                  rw [add_div]; linarith
              · have e : ∀ τ : Fin T, ∑ s, I.lam s τ * (xs i v s τ + 1 / (m:ℝ) * ys (i + 1) v s τ) *
                    (1 - cdf I.g ((t : ℕ) - (τ : ℕ))) =
                    ∑ s, I.lam s τ * xs i v s τ * (1 - cdf I.g ((t : ℕ) - (τ : ℕ))) +
                    1 / (m:ℝ) * ∑ s, I.lam s τ * ys (i + 1) v s τ * (1 - cdf I.g ((t : ℕ) - (τ : ℕ))) := by
                  intro τ
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun s _ => by ring
                simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
                have := ih2 t
                have := hyc t
                push_cast
                rw [add_div]
                have : 1 / (m:ℝ) * ∑ τ ∈ Finset.Iic t, ∑ s, I.lam s τ * ys (i + 1) v s τ *
                    (1 - cdf I.g ((t : ℕ) - (τ : ℕ))) ≤ 1 / m := by
                  calc _ ≤ 1 / (m:ℝ) * 1 := by gcongr
                    _ = 1 / m := by ring
                linarith
          intro v
          obtain ⟨k1, k2⟩ := key m le_rfl v
          have hmm : (m:ℝ) / m = 1 := div_self hmpos.ne'
          rw [hmm] at k1 k2
          exact ⟨k1, k2⟩
        · exact fun v => (hSQ v).1
      have hc1 : 1 ≤ 2 - mdhr I.g := by linarith
      have hcpos : 0 < 2 - mdhr I.g := by linarith
      have hxnn : ∀ v s t, 0 ≤ xstar v s t := fun v s t => ((hfeas v).1 s t).1
      have hx1 : ∀ v s t, xstar v s t ≤ 1 := fun v s t => ((hfeas v).1 s t).2
      have hbeta : ∀ v t, 1 / (2 - mdhr I.g) ≤ sdnBeta I xstar v t := by
        intro v t
        have hS : ∑ t' ∈ Finset.Iio t, ∑ s, I.lam s t' * (xstar v s t' / (2 - mdhr I.g)) *
            (1 - cdf I.g ((t : ℕ) - (t' : ℕ))) ≤ (1 - mdhr I.g) / (2 - mdhr I.g) := by
          obtain ⟨tv, htv⟩ := t
          cases tv with
          | zero =>
            have : Finset.Iio (⟨0, htv⟩ : Fin T) = ∅ := by
              ext u; simp [Fin.lt_iff_val_lt_val]
            rw [this, Finset.sum_empty]
            exact div_nonneg (by linarith) hcpos.le
          | succ k =>
            have hk : k < T := by omega
            have hI : Finset.Iio (⟨k+1, htv⟩ : Fin T) = Finset.Iic ⟨k, hk⟩ := by
              ext u; simp [Fin.lt_iff_val_lt_val, Fin.le_iff_val_le_val]; try omega
            rw [hI]
            have hf2 := (hfeas v).2 ⟨k, hk⟩
            calc _ ≤ ∑ t' ∈ Finset.Iic (⟨k, hk⟩ : Fin T), ∑ s, (1 - mdhr I.g) / (2 - mdhr I.g) *
                  (I.lam s t' * xstar v s t' * (1 - cdf I.g (k - (t' : ℕ)))) := by
                  apply Finset.sum_le_sum; intro t' ht'
                  apply Finset.sum_le_sum; intro s _
                  have ht'k : (t' : ℕ) ≤ k := by simpa [Fin.le_iff_val_le_val] using ht'
                  have he : k + 1 - (t' : ℕ) = (k - (t' : ℕ)) + 1 := by omega
                  simp only [he]
                  have h1 := hGstep (k - (t' : ℕ))
                  have hl : 0 ≤ I.lam s t' * xstar v s t' / (2 - mdhr I.g) :=
                    div_nonneg (mul_nonneg (I.lam_nonneg s t') (hxnn v s t')) hcpos.le
                  calc I.lam s t' * (xstar v s t' / (2 - mdhr I.g)) * (1 - cdf I.g (k - ↑t' + 1))
                      = (I.lam s t' * xstar v s t' / (2 - mdhr I.g)) * (1 - cdf I.g (k - ↑t' + 1)) := by
                        ring
                    _ ≤ (I.lam s t' * xstar v s t' / (2 - mdhr I.g)) *
                        ((1 - mdhr I.g) * (1 - cdf I.g (k - ↑t'))) := mul_le_mul_of_nonneg_left h1 hl
                    _ = _ := by ring
              _ = (1 - mdhr I.g) / (2 - mdhr I.g) * ∑ t' ∈ Finset.Iic (⟨k, hk⟩ : Fin T), ∑ s,
                  (I.lam s t' * xstar v s t' * (1 - cdf I.g (k - (t' : ℕ)))) := by
                  simp only [Finset.mul_sum]
              _ ≤ (1 - mdhr I.g) / (2 - mdhr I.g) * 1 := by
                  apply mul_le_mul_of_nonneg_left hf2 (div_nonneg (by linarith) hcpos.le)
              _ = _ := by ring
        unfold sdnBeta
        have : 1 / (2 - mdhr I.g) = 1 - (1 - mdhr I.g) / (2 - mdhr I.g) := by
          field_simp; ring
        rw [this]; linarith
      have hbpos : ∀ v t, 0 < sdnBeta I xstar v t := fun v t =>
        lt_of_lt_of_le (by positivity) (hbeta v t)
      have hcb : ∀ v t, 1 ≤ (2 - mdhr I.g) * sdnBeta I xstar v t := by
        intro v t
        have := mul_le_mul_of_nonneg_left (hbeta v t) hcpos.le
        rwa [mul_one_div_cancel hcpos.ne'] at this
      have hwb : ∀ v s t, sdnBeta I xstar v t * sdnProb I xstar v s t = xstar v s t / (2 - mdhr I.g) := by
        intro v s t
        unfold sdnProb
        have := (hbpos v t).ne'
        field_simp
      have hwle : ∀ v s t, sdnProb I xstar v s t ≤ xstar v s t := fun v s t =>
        div_le_self (hxnn v s t) (hcb v t)
      have hwnn : ∀ v s t, 0 ≤ sdnProb I xstar v s t := fun v s t =>
        div_nonneg (hxnn v s t) (by linarith [hcb v t])
      -- f vs LP
      have hkey : ∀ y : Fin V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ 1) →
          (1 - 1 / Real.exp 1) * min (∑ v, y v) 1 ≤ 1 - ∏ v, (1 - y v) := by
        intro y hy
        have h1 : ∏ v, (1 - y v) ≤ Real.exp (-(∑ v, y v)) := by
          rw [← Finset.sum_neg_distrib, Real.exp_sum]
          apply Finset.prod_le_prod
          · intro v _; linarith [(hy v).2]
          · intro v _; linarith [Real.add_one_le_exp (-(y v))]
        have h2 : Real.exp (-(∑ v, y v)) ≤ 1 - (1 - 1 / Real.exp 1) * min (∑ v, y v) 1 := by
          have he : 1 / Real.exp 1 = Real.exp (-1) := by rw [Real.exp_neg]; ring
          rw [he]
          rcases le_total (∑ v, y v) 1 with hY | hY
          · rw [min_eq_left hY]
            have hY0 : 0 ≤ ∑ v, y v := Finset.sum_nonneg fun v _ => (hy v).1
            have := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-1:ℝ))
              (by linarith : 0 ≤ 1 - ∑ v, y v) hY0 (by ring)
            simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
            have e2 : (∑ v, y v) * -1 = -(∑ v, y v) := by ring
            rw [e2] at this
            linarith
          · rw [min_eq_right hY]
            have : Real.exp (-(∑ v, y v)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
            linarith
        linarith
      have hfLP : (1 - 1 / Real.exp 1) * lpValue I ≤ f I xstar := by
        obtain ⟨xLP, xAA, xSQ, m, hm, hLP, hAA, hSQ, hor, hf1, -, -⟩ := hx
        have hlp : lpValue I = lpObjective I xLP := by
          apply IsGreatest.csSup_eq
          refine ⟨⟨xLP, hLP.1, rfl⟩, ?_⟩
          rintro _ ⟨y, hy, rfl⟩
          exact hLP.2 y hy
        rw [hlp]
        refine le_trans ?_ hf1
        unfold lpObjective f
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro t _
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro s _
        have := hkey (fun v => xLP v s t * I.p v s) (fun v => by
          have h1 := ((hLP.1 v).1 s t)
          have h2 := I.p_mem v s
          simp only [Set.mem_Icc] at h2
          constructor
          · exact mul_nonneg h1.1 h2.1
          · nlinarith)
        have hl := I.lam_nonneg s t
        calc (1 - 1 / Real.exp 1) * (I.lam s t * min (∑ v, xLP v s t * I.p v s) 1)
            = I.lam s t * ((1 - 1 / Real.exp 1) * min (∑ v, xLP v s t * I.p v s) 1) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left this hl
      have harr : ∀ (a : Prim V S T → ℕ) (t : Fin T) (s : Fin S),
          arrivalOf a t = some s ↔ a (.arrival t) = s.val + 1 := by
        intro a t s
        unfold arrivalOf
        split
        · rename_i h; simp [h]
        · rename_i n h
          rw [h]
          split_ifs with hn
          · simp [Fin.ext_iff]
          · simp only [reduceCtorEq, false_iff]
            have := s.isLt
            omega
      have hDinv : ∀ (v : Fin V) (k : ℕ) (a a' : Prim V S T → ℕ),
          (∀ t' : Fin T, (t' : ℕ) < k → a (.arrival t') = a' (.arrival t') ∧
            (∀ s, a (.notify v s t') = a' (.notify v s t')) ∧ a (.gap v t') = a' (.gap v t')) →
          nextActive a v k = nextActive a' v k := by
        intro v k
        induction k with
        | zero => intro a a' _; simp [nextActive]
        | succ k ih =>
          intro a a' h
          have hk := ih a a' (fun t' ht' => h t' (by omega))
          by_cases hkT : k < T
          · obtain ⟨h1, h2, h3⟩ := h ⟨k, hkT⟩ (by simp)
            have hN : IsNotified a v ⟨k, hkT⟩ ↔ IsNotified a' v ⟨k, hkT⟩ := by
              unfold IsNotified arrivalOf
              simp only [h1, h2]
            simp only [nextActive, dif_pos hkT]
            rw [hk, hN, h3]
          · simp only [nextActive, dif_neg hkT]
            exact hk
      have hZ : ∀ (v : Fin V) (t' : Fin T) (j : ℕ), pr (fun a => j < a (.gap v t')) = 1 - cdf I.g j := by
        intro v t' j
        rw [Ucongr (fun a => j < a (.gap v t')) (fun a => ¬ ∃ i ∈ Finset.range (j+1), a (.gap v t') = i) (fun a => by
          simp only [Finset.mem_range, exists_eq_right']
          omega)]
        rw [Ucompl (fun a => ∃ i ∈ Finset.range (j+1), a (.gap v t') = i),
          U (Finset.range (j+1)) (fun i a => a (.gap v t') = i) ?hZd]
        case hZd => intro i _ j _ hij a h1 h2; exact hij (h1.symm.trans h2)
        simp only [Usingle, primMass]; rfl
      have hA : ∀ (t : Fin T) (s : Fin S), pr (fun a => a (.arrival t) = s.val + 1) = I.lam s t := by
        intro t s; rw [Usingle]; simp [primMass]
      have hNo : ∀ u s t, pr (fun a => a (.notify u s t) = 1) = sdnProb I xstar u s t := by
        intro u s t; rw [Usingle]; simp [primMass, coinMass]
      have hRe : ∀ u s t, pr (fun a => a (.respond u s t) = 1) = I.p u s := by
        intro u s t; rw [Usingle]; simp [primMass, coinMass]
      have hrec : ∀ v (k : ℕ), k ≤ T → ∀ m, k ≤ m →
          pr (fun a => m < nextActive a v k) =
            ∑ n ∈ Finset.univ.filter (fun n : Fin T => (n:ℕ) < k), ∑ s,
              I.lam s n * (xstar v s n / (2 - mdhr I.g)) * (1 - cdf I.g (m - n)) := by
        intro v k
        induction k with
        | zero =>
          intro _ m _
          have h0 : Finset.univ.filter (fun n : Fin T => (n:ℕ) < 0) = ∅ := by ext n; simp
          rw [h0, Finset.sum_empty]
          have : pr (fun a => m < nextActive a v 0) = pr (fun _ => False) :=
            Ucongr (fun a => m < nextActive a v 0) (fun _ => False) (fun a => by simp [nextActive])
          rw [this]; show μ.real _ = 0; simp
        | succ k ih =>
          intro hk m hm
          have hkT : k < T := by omega
          set tk : Fin T := ⟨k, hkT⟩ with htk
          have hne : ∀ t' : Fin T, (t':ℕ) < k → t' ≠ tk := by
            intro t' ht' h; rw [h] at ht'; simp [tk] at ht'
          have hdec : ∀ a : Prim V S T → ℕ, m < nextActive a v (k+1) ↔
              (m < nextActive a v k ∨ ∃ s ∈ (Finset.univ : Finset (Fin S)),
                ((nextActive a v k ≤ k ∧ a (.arrival tk) = s.val + 1) ∧ a (.notify v s tk) = 1) ∧
                  m - k < a (.gap v tk)) := by
            intro a
            have hN : IsNotified a v tk ↔ ∃ s, a (.arrival tk) = s.val + 1 ∧ a (.notify v s tk) = 1 := by
              unfold IsNotified; simp only [harr]
            simp only [nextActive, dif_pos hkT]
            try simp only [← htk]
            split_ifs with hc
            · obtain ⟨hc1, hc2⟩ := hc
              obtain ⟨s, hs1, hs2⟩ := hN.1 hc2
              constructor
              · intro h; right; exact ⟨s, Finset.mem_univ _, ⟨⟨hc1, hs1⟩, hs2⟩, by omega⟩
              · rintro (h | ⟨s', _, ⟨⟨h1, _⟩, _⟩, h4⟩)
                · omega
                · omega
            · constructor
              · intro h; left; exact h
              · rintro (h | ⟨s', _, ⟨⟨h1, h2⟩, h3⟩, h4⟩)
                · exact h
                · exact absurd ⟨h1, hN.2 ⟨s', h2, h3⟩⟩ hc
          rw [Ucongr _ _ hdec]
          rw [U2 (fun a => m < nextActive a v k) (fun a => ∃ s ∈ (Finset.univ : Finset (Fin S)),
                ((nextActive a v k ≤ k ∧ a (.arrival tk) = s.val + 1) ∧ a (.notify v s tk) = 1) ∧
                  m - k < a (.gap v tk)) ?hd1]
          case hd1 => rintro a h ⟨s, _, ⟨⟨h1, _⟩, _⟩, _⟩; omega
          rw [U Finset.univ (fun s a =>
                ((nextActive a v k ≤ k ∧ a (.arrival tk) = s.val + 1) ∧ a (.notify v s tk) = 1) ∧
                  m - k < a (.gap v tk)) ?hd2]
          case hd2 =>
            rintro i _ j _ hij a ⟨⟨⟨_, h1⟩, _⟩, _⟩ ⟨⟨⟨_, h2⟩, _⟩, _⟩
            exact hij (Fin.ext (by omega))
          rw [ih (by omega) m (by omega)]
          have hDk : pr (fun a => nextActive a v k ≤ k) = sdnBeta I xstar v tk := by
            have := Ucompl (fun a => k < nextActive a v k)
            rw [Ucongr (fun a => nextActive a v k ≤ k) (fun a => ¬ (k < nextActive a v k))
              (fun a => not_lt.symm), this, ih (by omega) k le_rfl]
            unfold sdnBeta
            congr 1
            apply Finset.sum_congr ?_ (fun _ _ => rfl)
            ext n; simp [Fin.lt_iff_val_lt_val, tk]
          have hB : ∀ s : Fin S, pr (fun a => ((nextActive a v k ≤ k ∧ a (.arrival tk) = s.val + 1) ∧
              a (.notify v s tk) = 1) ∧ m - k < a (.gap v tk)) =
              sdnBeta I xstar v tk * I.lam s tk * sdnProb I xstar v s tk * (1 - cdf I.g (m - k)) := by
            intro s
            have e1 := L {Prim.gap v tk}
              (fun a => (nextActive a v k ≤ k ∧ a (.arrival tk) = s.val + 1) ∧ a (.notify v s tk) = 1)
              (fun a => m - k < a (.gap v tk)) (by
                intro a a' h
                have hD := hDinv v k a a' (fun t' ht' => ⟨h _ (by simp), fun s' => h _ (by simp),
                  h _ (by simp [hne t' ht'])⟩)
                rw [hD, h _ (by simp), h _ (by simp)]) (by
                intro a a' h; rw [h _ (by simp)])
            have e2 := L {Prim.notify v s tk}
              (fun a => (nextActive a v k ≤ k ∧ a (.arrival tk) = s.val + 1))
              (fun a => a (.notify v s tk) = 1) (by
                intro a a' h
                have hD := hDinv v k a a' (fun t' ht' => ⟨h _ (by simp),
                  fun s' => h _ (by simp [hne t' ht']), h _ (by simp)⟩)
                rw [hD, h _ (by simp)]) (by
                intro a a' h; rw [h _ (by simp)])
            have e3 := L {Prim.arrival tk}
              (fun a => nextActive a v k ≤ k)
              (fun a => a (.arrival tk) = s.val + 1) (by
                intro a a' h
                have hD := hDinv v k a a' (fun t' ht' => ⟨h _ (by simp [hne t' ht']),
                  fun s' => h _ (by simp), h _ (by simp)⟩)
                rw [hD]) (by
                intro a a' h; rw [h _ (by simp)])
            rw [e1, e2, e3, hDk, hA, hNo, hZ]
          have hfil : Finset.univ.filter (fun n : Fin T => (n:ℕ) < k+1) =
              insert tk (Finset.univ.filter (fun n : Fin T => (n:ℕ) < k)) := by
            ext n; simp [Fin.ext_iff, tk]; omega
          rw [hfil, Finset.sum_insert (by simp [tk]), add_comm]
          congr 1
          apply Finset.sum_congr rfl; intro s _
          rw [hB s]
          have := hwb v s tk
          calc _ = I.lam s tk * (sdnBeta I xstar v tk * sdnProb I xstar v s tk) *
                (1 - cdf I.g (m - k)) := by ring
            _ = _ := by rw [this]
      have hact : ∀ v (t : Fin T), pr (fun a => nextActive a v t ≤ t) = sdnBeta I xstar v t := by
        intro v t
        rw [Ucongr (fun a => nextActive a v t ≤ t) (fun a => ¬ ((t:ℕ) < nextActive a v t))
          (fun a => not_lt.symm), Ucompl (fun a => (t:ℕ) < nextActive a v t), hrec v t t.isLt.le t le_rfl]
        unfold sdnBeta
        congr 1
        apply Finset.sum_congr ?_ (fun _ _ => rfl)
        ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
      have hNR : ∀ u s t, pr (fun a => a (.notify u s t) = 1 ∧ a (.respond u s t) = 1) =
          sdnProb I xstar u s t * I.p u s := by
        intro u s t
        rw [L {Prim.respond u s t} (fun a => a (.notify u s t) = 1) (fun a => a (.respond u s t) = 1)
          (by intro a a' h; rw [h _ (by simp)]) (by intro a a' h; rw [h _ (by simp)]), hNo, hRe]
      have hprodU : ∀ (v : Fin V) (s : Fin S) (t : Fin T) (U' : Finset (Fin V)),
          pr (fun a => (nextActive a v t ≤ t ∧ a (.arrival t) = s.val + 1) ∧
            ∀ u ∈ U', ¬ (a (.notify u s t) = 1 ∧ a (.respond u s t) = 1)) =
          pr (fun a => nextActive a v t ≤ t ∧ a (.arrival t) = s.val + 1) *
            ∏ u ∈ U', (1 - sdnProb I xstar u s t * I.p u s) := by
        intro v s t U'
        induction U' using Finset.induction_on with
        | empty =>
          rw [Finset.prod_empty, mul_one]
          show μ.real _ = μ.real _
          congr 1; ext ω; simp
        | insert u U' hu ih =>
          rw [Finset.prod_insert hu, mul_left_comm, ← ih, ← hNR u s t,
            ← Ucompl (fun a => a (.notify u s t) = 1 ∧ a (.respond u s t) = 1), mul_comm]
          rw [← L {Prim.notify u s t, Prim.respond u s t}
            (fun a => (nextActive a v t ≤ t ∧ a (.arrival t) = s.val + 1) ∧
              ∀ u' ∈ U', ¬ (a (.notify u' s t) = 1 ∧ a (.respond u' s t) = 1))
            (fun a => ¬ (a (.notify u s t) = 1 ∧ a (.respond u s t) = 1)) ?i1 ?i2]
          · show μ.real _ = μ.real _
            congr 1; ext ω
            simp only [Set.mem_setOf_eq, Finset.mem_insert, forall_eq_or_imp]
            tauto
          case i1 =>
            intro a a' h
            have hD := hDinv v t a a' (fun t' ht' => by
              have hne' : t' ≠ t := fun h' => by rw [h'] at ht'; omega
              exact ⟨h _ (by simp), fun s' => h _ (by simp [hne']), h _ (by simp)⟩)
            have hA' : a (.arrival t) = a' (.arrival t) := h _ (by simp)
            have hQ : (∀ u' ∈ U', ¬ (a (.notify u' s t) = 1 ∧ a (.respond u' s t) = 1)) ↔
                (∀ u' ∈ U', ¬ (a' (.notify u' s t) = 1 ∧ a' (.respond u' s t) = 1)) := by
              apply forall₂_congr; intro u' hu'
              have hne : u' ≠ u := fun h' => hu (h' ▸ hu')
              rw [h _ (by simp [hne]), h _ (by simp [hne])]
            rw [hD, hA', hQ]
          case i2 =>
            intro a a' h; rw [h _ (by simp), h _ (by simp)]
      have hE : ∀ (v : Fin V) (s : Fin S) (t : Fin T),
          pr (fun a => ((nextActive a v t ≤ t ∧ a (.arrival t) = s.val + 1) ∧
            ∀ u ∈ Finset.univ.filter (· < v), ¬ (a (.notify u s t) = 1 ∧ a (.respond u s t) = 1)) ∧
            (a (.notify v s t) = 1 ∧ a (.respond v s t) = 1)) =
          sdnBeta I xstar v t * I.lam s t *
            (∏ u ∈ Finset.univ.filter (· < v), (1 - sdnProb I xstar u s t * I.p u s)) *
            (sdnProb I xstar v s t * I.p v s) := by
        intro v s t
        rw [L {Prim.notify v s t, Prim.respond v s t}
          (fun a => (nextActive a v t ≤ t ∧ a (.arrival t) = s.val + 1) ∧
            ∀ u ∈ Finset.univ.filter (· < v), ¬ (a (.notify u s t) = 1 ∧ a (.respond u s t) = 1))
          (fun a => a (.notify v s t) = 1 ∧ a (.respond v s t) = 1) ?k1 ?k2, hprodU, hNR]
        · rw [L {Prim.arrival t} (fun a => nextActive a v t ≤ t) (fun a => a (.arrival t) = s.val + 1)
            ?k3 ?k4, hact, hA]
          case k3 =>
            intro a a' h
            have hD := hDinv v t a a' (fun t' ht' => by
              have hne' : t' ≠ t := fun h' => by rw [h'] at ht'; omega
              exact ⟨h _ (by simp [hne']), fun s' => h _ (by simp), h _ (by simp)⟩)
            rw [hD]
          case k4 =>
            intro a a' h; rw [h _ (by simp)]
        case k1 =>
          intro a a' h
          have hD := hDinv v t a a' (fun t' ht' => by
            have hne' : t' ≠ t := fun h' => by rw [h'] at ht'; omega
            exact ⟨h _ (by simp), fun s' => h _ (by simp [hne']), h _ (by simp)⟩)
          have hA' : a (.arrival t) = a' (.arrival t) := h _ (by simp)
          have hQ : (∀ u' ∈ Finset.univ.filter (· < v), ¬ (a (.notify u' s t) = 1 ∧ a (.respond u' s t) = 1)) ↔
              (∀ u' ∈ Finset.univ.filter (· < v), ¬ (a' (.notify u' s t) = 1 ∧ a' (.respond u' s t) = 1)) := by
            apply forall₂_congr; intro u' hu'
            have hne : u' ≠ v := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu'
              exact ne_of_lt hu'
            rw [h _ (by simp [hne]), h _ (by simp [hne])]
          rw [hD, hA', hQ]
        case k2 =>
          intro a a' h; rw [h _ (by simp), h _ (by simp)]
      have hPOL : POL P = ∑ t : Fin T, pr (fun a => (respondents a t).Nonempty) := by
        unfold POL completedCount
        have hfun : ∀ t : Fin T, (fun ω => if (respondents (fun i => P.prim i ω) t).Nonempty
            then (1:ℝ) else 0) = Set.indicator {ω | (respondents (fun i => P.prim i ω) t).Nonempty} 1 := by
          intro t; ext ω; simp [Set.indicator_apply]
        rw [integral_finset_sum]
        · apply Finset.sum_congr rfl; intro t _
          rw [hfun t, integral_indicator_one (M (fun a => (respondents a t).Nonempty))]
        · intro t _
          rw [hfun t]
          exact (integrable_const (1:ℝ)).indicator (M (fun a => (respondents a t).Nonempty))
      have hlow : ∀ t : Fin T, ∑ s, ∑ v, sdnBeta I xstar v t * I.lam s t *
            (∏ u ∈ Finset.univ.filter (· < v), (1 - sdnProb I xstar u s t * I.p u s)) *
            (sdnProb I xstar v s t * I.p v s) ≤ pr (fun a => (respondents a t).Nonempty) := by
        intro t
        rw [← Finset.sum_product' (f := fun s v => sdnBeta I xstar v t * I.lam s t *
            (∏ u ∈ Finset.univ.filter (· < v), (1 - sdnProb I xstar u s t * I.p u s)) *
            (sdnProb I xstar v s t * I.p v s))]
        rw [Finset.sum_congr rfl (fun sv _ => (hE sv.2 sv.1 t).symm)]
        rw [← U (Finset.univ ×ˢ Finset.univ) (fun sv a =>
          ((nextActive a sv.2 t ≤ t ∧ a (.arrival t) = sv.1.val + 1) ∧
            ∀ u ∈ Finset.univ.filter (· < sv.2),
              ¬ (a (.notify u sv.1 t) = 1 ∧ a (.respond u sv.1 t) = 1)) ∧
            (a (.notify sv.2 sv.1 t) = 1 ∧ a (.respond sv.2 sv.1 t) = 1)) ?dis]
        · show μ.real _ ≤ μ.real _
          refine measureReal_mono (fun ω hω => ?_)
          simp only [Set.mem_setOf_eq] at hω ⊢
          obtain ⟨⟨s, v⟩, _, ⟨⟨h1, h2⟩, _⟩, h3, h4⟩ := hω
          refine ⟨v, ?_⟩
          rw [respondents, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, h1, s, (harr _ t s).2 h2, h3, h4⟩
        case dis =>
          rintro ⟨s, v⟩ _ ⟨s', v'⟩ _ hne a ⟨⟨⟨_, h2⟩, h5⟩, h3, h4⟩ ⟨⟨⟨_, h2'⟩, h5'⟩, h3', h4'⟩
          have hs : s = s' := Fin.ext (by simp only at h2 h2'; omega)
          subst hs
          have hv : v ≠ v' := fun h => hne (by rw [h])
          rcases lt_or_gt_of_ne hv with hlt | hlt
          · exact h5' v (by simp [hlt]) ⟨h3, h4⟩
          · exact h5 v' (by simp [hlt]) ⟨h3', h4'⟩
      rw [hPOL]
      have hc' : (0:ℝ) ≤ 1 / (2 - mdhr I.g) := by positivity
      calc 1 / (2 - mdhr I.g) * (1 - 1 / Real.exp 1) * lpValue I
          = 1 / (2 - mdhr I.g) * ((1 - 1 / Real.exp 1) * lpValue I) := by ring
        _ ≤ 1 / (2 - mdhr I.g) * f I xstar := mul_le_mul_of_nonneg_left hfLP hc'
        _ = ∑ t, ∑ s, ∑ v, 1 / (2 - mdhr I.g) * (I.lam s t * ((xstar v s t * I.p v s) *
              ∏ u ∈ Finset.univ.filter (· < v), (1 - xstar u s t * I.p u s))) := by
            unfold f
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
            rw [Finset.prod_one_sub_ordered, sub_sub_cancel, Finset.mul_sum, Finset.mul_sum]
        _ ≤ ∑ t, ∑ s, ∑ v, sdnBeta I xstar v t * I.lam s t *
              (∏ u ∈ Finset.univ.filter (· < v), (1 - sdnProb I xstar u s t * I.p u s)) *
              (sdnProb I xstar v s t * I.p v s) := by
            apply Finset.sum_le_sum; intro t _
            apply Finset.sum_le_sum; intro s _
            apply Finset.sum_le_sum; intro v _
            have hp := I.p_mem
            have hprod : ∏ u ∈ Finset.univ.filter (· < v), (1 - xstar u s t * I.p u s) ≤
                ∏ u ∈ Finset.univ.filter (· < v), (1 - sdnProb I xstar u s t * I.p u s) := by
              apply Finset.prod_le_prod
              · intro u _; have := (hp u s); simp only [Set.mem_Icc] at this
                nlinarith [hxnn u s t, hx1 u s t]
              · intro u _; have := (hp u s); simp only [Set.mem_Icc] at this
                nlinarith [hwle u s t]
            have e : sdnBeta I xstar v t * I.lam s t *
                (∏ u ∈ Finset.univ.filter (· < v), (1 - sdnProb I xstar u s t * I.p u s)) *
                (sdnProb I xstar v s t * I.p v s) = (I.lam s t * (xstar v s t / (2 - mdhr I.g)) * I.p v s) *
                ∏ u ∈ Finset.univ.filter (· < v), (1 - sdnProb I xstar u s t * I.p u s) := by
              rw [← hwb v s t]; ring
            rw [e]
            have hnn : 0 ≤ I.lam s t * (xstar v s t / (2 - mdhr I.g)) * I.p v s := by
              have h1 := (hp v s); simp only [Set.mem_Icc] at h1
              exact mul_nonneg (mul_nonneg (I.lam_nonneg s t) (div_nonneg (hxnn v s t) hcpos.le)) h1.1
            calc _ = (I.lam s t * (xstar v s t / (2 - mdhr I.g)) * I.p v s) *
                  ∏ u ∈ Finset.univ.filter (· < v), (1 - xstar u s t * I.p u s) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hprod hnn
        _ ≤ ∑ t, pr (fun a => (respondents a t).Nonempty) := by
            apply Finset.sum_le_sum; intro t _
            exact hlow t
