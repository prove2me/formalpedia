-- Prove2me | solution 1 for AlignmentUniformity.contrastive_loss_asymptotics
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:54:30.092139+00:00
-- url     : https://prove2.me/submissions/dfdea6e9-b97f-46b4-b3dd-3561667ee38b

import Mathlib
import Definitions.hex_b6.hex_fb.Def_AlignmentUniformity_Basic

open MeasureTheory Filter Topology

namespace AlignmentUniformity

theorem _root_.solution {n m : ℕ} (hm : 1 ≤ m) {τ : ℝ} (hτ : 0 < τ)
    (pdata : Measure (Vec n)) [IsProbabilityMeasure pdata]
    (ppos : Measure (Vec n × Vec n)) [IsProbabilityMeasure ppos] (hpos : IsPosPairLaw pdata ppos)
    (f : Vec n → Vec m) (hf : IsEncoder f) :
    Tendsto (fun M : ℕ => contrastiveLoss pdata ppos f τ M - Real.log M) atTop
        (𝓝 (alignTerm ppos f τ + uniformTerm pdata f τ)) ∧
      ((∀ g : Vec n → Vec m, IsEncoder g → alignTerm ppos f τ ≤ alignTerm ppos g τ) ↔
        PerfectlyAligned ppos f) ∧
      ((∃ g : Vec n → Vec m, IsEncoder g ∧ PerfectlyUniform pdata g) →
        ((∀ g : Vec n → Vec m, IsEncoder g → uniformTerm pdata f τ ≤ uniformTerm pdata g τ) ↔
          PerfectlyUniform pdata f)) ∧
      ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M →
        |contrastiveLoss pdata ppos f τ M - Real.log M -
            (alignTerm ppos f τ + uniformTerm pdata f τ)| ≤ C / Real.sqrt M := by
  have unit_bound (g : Vec n → Vec m) (hg : IsEncoder g) (x y : Vec n) :
      inner ℝ (g x) (g y) ≤ 1 := by
    simpa [hg.2] using real_inner_le_norm (g x) (g y)
  have alignment_lb (g : Vec n → Vec m) (hg : IsEncoder g) :
      -(1/τ) ≤ alignTerm ppos g τ := by
    unfold alignTerm
    have hb : ∀ᵐ z : Vec n × Vec n ∂ppos, ‖inner ℝ (g z.1) (g z.2)‖ ≤ 1 :=
      ae_of_all _ fun z => by simpa [Real.norm_eq_abs, hg.2] using abs_real_inner_le_norm (g z.1) (g z.2)
    have h := norm_integral_le_of_norm_le_const hb
    simp [Real.norm_eq_abs] at h
    have hu := (abs_le.mp h).2
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1/τ) (sub_nonneg.mpr hu)]
  have align_iff :
      (∀ g : Vec n → Vec m, IsEncoder g → alignTerm ppos f τ ≤ alignTerm ppos g τ) ↔
          PerfectlyAligned ppos f := by
    let v := f 0
    have hv : ‖v‖ = 1 := hf.2 _
    have constEnc : IsEncoder (fun _ : Vec n => v) := ⟨measurable_const, fun _ => hv⟩
    have eq_one : alignTerm ppos f τ = -(1/τ) ↔ PerfectlyAligned ppos f := by
      let q (z : Vec n × Vec n) := inner ℝ (f z.1) (f z.2)
      have qi : Integrable q ppos := by
        apply Integrable.of_bound (C := 1)
        · unfold q
          exact ((hf.1.comp measurable_fst).inner (hf.1.comp measurable_snd)).aestronglyMeasurable
        · filter_upwards with z
          simpa [q,Real.norm_eq_abs,hf.2] using abs_real_inner_le_norm (f z.1) (f z.2)
      have hq := integral_eq_iff_of_ae_le qi (integrable_const (μ := ppos) (1:ℝ))
        (ae_of_all _ fun z => unit_bound f hf z.1 z.2)
      constructor
      · intro h
        change -(1/τ) * (∫ z, q z ∂ppos) = -(1/τ) at h
        have he : ∫ z, q z ∂ppos = 1 := by
          apply mul_left_cancel₀ (show -(1/τ) ≠ 0 from neg_ne_zero.mpr (div_ne_zero one_ne_zero hτ.ne'))
          simpa using h
        have ae := hq.mp (by simpa using he)
        filter_upwards [ae] with z hz
        apply sub_eq_zero.mp
        apply norm_eq_zero.mp
        have hn := norm_sub_sq_real (f z.1) (f z.2)
        change inner ℝ (f z.1) (f z.2) = 1 at hz
        rw [hf.2, hf.2, hz] at hn
        nlinarith
      · intro h
        have ae : q =ᵐ[ppos] fun _ => 1 := by
          filter_upwards [h] with z hz
          simp [q,hz,real_inner_self_eq_norm_sq,hf.2]
        change -(1/τ) * (∫ z, q z ∂ppos) = _
        simp [integral_congr_ae ae]
    constructor
    · intro h
      apply eq_one.mp
      apply le_antisymm _ (alignment_lb f hf)
      simpa [alignTerm, real_inner_self_eq_norm_sq, hv] using h _ constEnc
    · intro h g hg
      rw [eq_one.mpr h]
      exact alignment_lb g hg
  have hr : Tendsto (fun M : ℕ => contrastiveLoss pdata ppos f τ M - Real.log M) atTop
      (𝓝 (alignTerm ppos f τ + uniformTerm pdata f τ)) ∧
      ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M →
        |contrastiveLoss pdata ppos f τ M - Real.log M -
          (alignTerm ppos f τ + uniformTerm pdata f τ)| ≤ C / Real.sqrt M := by
    have marginal : ppos.map Prod.snd = pdata := by
      calc
        _ = (ppos.map Prod.swap).map Prod.fst := by
          rw [Measure.map_map measurable_fst measurable_swap]
          rfl
        _ = pdata := by rw [hpos.1, hpos.2]
    have logit (x y : Vec n) : |inner ℝ (f x) (f y)| ≤ 1 := by
      simpa [hf.2] using abs_real_inner_le_norm (f x) (f y)
    have log_identity (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (M : ℕ) (hM : 0 < M) :
        -Real.log (a / (a+b)) - Real.log M =
          -Real.log a + Real.log ((a+b)/M) := by
      rw [Real.log_div ha.ne' (by positivity), Real.log_div (by positivity) (by positivity)]
      ring
    let X (y x : Vec n) := Real.exp (inner ℝ (f x) (f y)/τ)
    let a := Real.exp (-1/τ)
    let b := Real.exp (1/τ)
    have bd (y x : Vec n) : X y x ∈ Set.Icc a b := by
      exact ⟨Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (abs_le.mp (logit x y)).1 hτ.le),
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (abs_le.mp (logit x y)).2 hτ.le)⟩
    have meas (y : Vec n) : Measurable (X y) := by
      unfold X
      exact ((hf.1.inner measurable_const).div_const τ).exp
    let Q (M : ℕ) := Measure.pi (fun _ : Fin M => pdata)
    let S (M : ℕ) (y : Vec n) : (Fin M → Vec n) → ℝ := ∑ i, fun z => X y (z i)
    have vb (M : ℕ) (y : Vec n) :
        ProbabilityTheory.variance (S M y) (Q M) ≤ (M:ℝ) * ((b-a)/2)^2 := by
      have hi := memLp_of_bounded (ae_of_all pdata (bd y)) (meas y).aestronglyMeasurable 2
      have hv := ProbabilityTheory.variance_sum_pi (fun _ : Fin M => hi)
      change ProbabilityTheory.variance (S M y) (Q M) = _ at hv
      rw [hv]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (ProbabilityTheory.variance_le_sq_of_bounded
        (ae_of_all pdata (bd y)) (meas y).aemeasurable) (Nat.cast_nonneg M)
    have lipschitz {x y : ℝ} (hx : a ≤ x) (hy : a ≤ y) :
        |Real.log x - Real.log y| ≤ |x-y|/a := by
      have ha : 0 < a := Real.exp_pos _
      have side (x y : ℝ) (h : a ≤ y) (hle : y ≤ x) :
          Real.log x - Real.log y ≤ (x-y)/a := by
        have yp := ha.trans_le h
        have xp := yp.trans_le hle
        rw [← Real.log_div xp.ne' yp.ne']
        calc
          _ ≤ x/y - 1 := Real.log_le_sub_one_of_pos (div_pos xp yp)
          _ = (x-y)/y := by field_simp
          _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr hle) ha h
      rcases le_total y x with h|h
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (ha.trans_le hy) h)),
          abs_of_nonneg (sub_nonneg.mpr h)]
        exact side x y hy h
      · rw [abs_sub_comm, abs_sub_comm x y]
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (ha.trans_le hx) h)),
          abs_of_nonneg (sub_nonneg.mpr h)]
        exact side y x hx h
    let U (y : Vec n) := ∫ x, X y x ∂pdata
    have intX (y : Vec n) := (memLp_of_bounded (ae_of_all pdata (bd y)) (meas y).aestronglyMeasurable 1).integrable (by simp)
    have ub (y : Vec n) : U y ∈ Set.Icc a b := by
      constructor
      · simpa [U] using integral_mono (integrable_const (μ := pdata) a) (intX y) (fun x => (bd y x).1)
      · simpa [U] using integral_mono (intX y) (integrable_const (μ := pdata) b) (fun x => (bd y x).2)
    have ha : 0 < a := Real.exp_pos _
    have hb : 0 < b := Real.exp_pos _
    have sbd (M : ℕ) (y : Vec n) (z : Fin M → Vec n) :
        S M y z ∈ Set.Icc ((M:ℝ)*a) ((M:ℝ)*b) := by
      dsimp [S]
      simp only [Finset.sum_apply]
      constructor
      · simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) (fun i _ => (bd y (z i)).1)
      · simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) (fun i _ => (bd y (z i)).2)
    have sm (M : ℕ) (y : Vec n) : Measurable (S M y) := by
      change Measurable (fun z => S M y z)
      simp only [S, Finset.sum_apply]
      exact Finset.measurable_sum _ (fun i _ => (meas y).comp (measurable_pi_apply i))
    have avg (M : ℕ) (y : Vec n) : (∫ z, S M y z ∂(Q M)) = M * U y := by
      unfold S
      simp only [Finset.sum_apply]
      rw [integral_finsetSum]
      · have coord (i : Fin M) : (∫ z, X y (z i) ∂(Q M)) = U y := by
          have hm := measurePreserving_eval (fun _ : Fin M => pdata) i
          rw [← integral_map hm.measurable.aemeasurable (meas y).aestronglyMeasurable, hm.map_eq]
        simp [coord]
      · intro i _
        exact (measurePreserving_eval (fun _ : Fin M => pdata) i).integrable_comp_of_integrable (intX y)
    have fluct (M : ℕ) (y : Vec n) :
        (∫ z, |S M y z - M * U y| ∂(Q M)) ≤ Real.sqrt M * b := by
      let R (z : Fin M → Vec n) := |S M y z - M * U y|
      have rm : Measurable R := ((sm M y).sub_const _).abs
      have rbd : ∀ z, R z ∈ Set.Icc 0 (M*b) := by
        intro z
        have hl := (sbd M y z).1
        have hr := (sbd M y z).2
        have hu := ub y
        have m0 : 0 ≤ (M:ℝ) := Nat.cast_nonneg _
        exact ⟨abs_nonneg _, abs_le.mpr ⟨by nlinarith [mul_nonneg m0 ha.le, mul_nonneg m0 (sub_nonneg.mpr hu.2)], by nlinarith [mul_nonneg m0 (ha.le.trans hu.1)]⟩⟩
      have hr := memLp_of_bounded (ae_of_all (Q M) rbd) rm.aestronglyMeasurable 2
      have h := ProbabilityTheory.variance_nonneg R (Q M)
      rw [ProbabilityTheory.variance_eq_sub hr] at h
      have h2 := vb M y
      rw [ProbabilityTheory.variance_eq_integral (sm M y).aemeasurable, avg] at h2
      simp only [Pi.pow_apply,R,sq_abs] at h
      have hm : 0 ≤ (M:ℝ) := Nat.cast_nonneg _
      have hab := (ub y).1.trans (ub y).2
      have hb2 : ((b-a)/2)^2 ≤ b^2 := by nlinarith [sq_nonneg (b-a), mul_nonneg ha.le (sub_nonneg.mpr hab), sq_nonneg b]
      have sq := Real.sq_sqrt hm
      have hh := mul_le_mul_of_nonneg_left hb2 hm
      have hh' : (Real.sqrt (M:ℝ)*b)^2 = (M:ℝ)*b^2 := by rw [mul_pow,sq]
      exact le_of_sq_le_sq (by linarith) (by positivity)
    have mU : Measurable U := by
      apply StronglyMeasurable.measurable
      apply StronglyMeasurable.integral_prod_right' (f := fun p : Vec n × Vec n => X p.1 p.2)
      exact (((hf.1.comp measurable_snd).inner (hf.1.comp measurable_fst)).div_const τ).exp.stronglyMeasurable
    let B (p : Vec n × Vec n) := -(inner ℝ (f p.1) (f p.2) / τ) + Real.log (U p.2)
    have normlog {u : ℝ} (hu : u ∈ Set.Icc a b) : |Real.log u| ≤ 1/τ := by
      have lo := Real.log_le_log ha hu.1
      have hi := Real.log_le_log (ha.trans_le hu.1) hu.2
      simp only [a,b,Real.log_exp] at lo hi
      exact abs_le.mpr ⟨by simpa only [neg_div] using lo, hi⟩
    have base : Integrable B ppos := by
      apply Integrable.of_bound (C := 2/τ)
      · exact ((((hf.1.comp measurable_fst).inner (hf.1.comp measurable_snd)).div_const τ).neg.add
          (mU.comp measurable_snd).log).aestronglyMeasurable
      · filter_upwards with p
        have hlo := logit p.1 p.2
        have hi := normlog (ub p.2)
        calc
          ‖B p‖ ≤ |-(inner ℝ (f p.1) (f p.2)/τ)| + |Real.log (U p.2)| := abs_add_le _ _
          _ ≤ 2/τ := by rw [abs_neg,abs_div,abs_of_pos hτ]; calc
            _ ≤ 1/τ + 1/τ := add_le_add (div_le_div_of_nonneg_right hlo hτ.le) hi
            _ = _ := by ring
    have evalB : ∫ p, B p ∂ppos = alignTerm ppos f τ + uniformTerm pdata f τ := by
      have hi : Integrable (fun p : Vec n × Vec n => inner ℝ (f p.1) (f p.2)) ppos :=
        Integrable.of_bound (((hf.1.comp measurable_fst).inner (hf.1.comp measurable_snd)).aestronglyMeasurable) 1
          (ae_of_all _ fun p => logit p.1 p.2)
      have hj : Integrable (fun p : Vec n × Vec n => Real.log (U p.2)) ppos :=
        Integrable.of_bound (mU.comp measurable_snd).log.aestronglyMeasurable (1/τ) (ae_of_all _ fun p => normlog (ub p.2))
      let J (p : Vec n × Vec n) := inner ℝ (f p.1) (f p.2)
      have h1 : Integrable (fun p => -(J p/τ)) ppos := (hi.div_const τ).neg
      have h2 : ∫ p : Vec n × Vec n, Real.log (U p.2) ∂ppos = uniformTerm pdata f τ := by
        rw [← integral_map (μ := ppos) (f := fun y => Real.log (U y)) measurable_snd.aemeasurable mU.log.aestronglyMeasurable, marginal]
        rfl
      change (∫ p, -(J p / τ) + Real.log (U p.2) ∂ppos) = _
      rw [integral_add h1 hj, integral_neg (fun p => J p/τ), integral_div τ J, h2]
      change -((∫ p, J p ∂ppos)/τ) + _ = -(1/τ)*(∫ p, J p ∂ppos) + _
      ring
    have rate (M : ℕ) (hM : 1 ≤ M) :
        |contrastiveLoss pdata ppos f τ M - Real.log M -
          (alignTerm ppos f τ + uniformTerm pdata f τ)| ≤ (2*b/a)/Real.sqrt M := by
      have m1 : 1 ≤ (M:ℝ) := by exact_mod_cast hM
      have m0 : 0 < (M:ℝ) := by linarith
      let Z (w : (Vec n × Vec n) × (Fin M → Vec n)) := (X w.1.2 w.1.1 + S M w.1.2 w.2)/M
      let D (w : (Vec n × Vec n) × (Fin M → Vec n)) := Real.log (Z w) - Real.log (U w.1.2)
      have zbd (p : Vec n × Vec n) (z : Fin M → Vec n) : Z (p,z) ∈ Set.Icc a (2*b) := by
        have hx := bd p.2 p.1
        have hs := sbd M p.2 z
        exact ⟨(le_div_iff₀ m0).mpr (by nlinarith [hx.1,hs.1]), (div_le_iff₀ m0).mpr (by nlinarith [hx.2,hs.2,mul_nonneg (sub_nonneg.mpr m1) hb.le])⟩
      have mz : Measurable Z := by
        unfold Z S X
        simp only [Finset.sum_apply]
        have mf := hf.1
        fun_prop
      have di : Integrable D (ppos.prod (Q M)) := by
        apply Integrable.of_bound (C := |Real.log a| + |Real.log (2*b)| + 1/τ)
        · exact (mz.log.sub (mU.comp (measurable_snd.comp measurable_fst)).log).aestronglyMeasurable
        · filter_upwards with w
          have hz := zbd w.1 w.2
          have hl := Real.log_le_log ha hz.1
          have hh := Real.log_le_log (ha.trans_le hz.1) hz.2
          have h := abs_sub (Real.log (Z w)) (Real.log (U w.1.2))
          change |Real.log (Z w) - Real.log (U w.1.2)| ≤ _
          exact h.trans (add_le_add (abs_le.mpr ⟨by linarith [neg_abs_le (Real.log a),abs_nonneg (Real.log (2*b))], by linarith [le_abs_self (Real.log (2*b)),abs_nonneg (Real.log a)]⟩) (normlog (ub _)))
      have ident : contrastiveLoss pdata ppos f τ M =
          (∫ p, B p ∂ppos) + Real.log M + ∫ w, D w ∂(ppos.prod (Q M)) := by
        unfold contrastiveLoss
        calc
          _ = ∫ w, (B w.1 + Real.log M) + D w ∂(ppos.prod (Q M)) := by
            apply integral_congr_ae
            filter_upwards with w
            have h := log_identity (X w.1.2 w.1.1) (S M w.1.2 w.2) (Real.exp_pos _)
              ((mul_nonneg m0.le ha.le).trans (sbd M _ _).1) M (by omega)
            simp only [X,Real.log_exp,S,Finset.sum_apply] at h
            dsimp [D,B,Z,X,S]
            simp only [Finset.sum_apply]
            linarith
          _ = _ := by
            have bi : Integrable (fun w : (Vec n × Vec n) × (Fin M → Vec n) => B w.1 + Real.log M) (ppos.prod (Q M)) :=
              (base.comp_fst (Q M)).add (integrable_const _)
            rw [integral_add bi di,
                integral_add (base.comp_fst (ν := Q M)) (integrable_const _)]
            simp [integral_fun_fst]
      rw [ident,evalB]
      rw [show ∀ x y z : ℝ, x+y+z-y-x=z by intros; ring]
      rw [integral_prod _ di]
      have rr := Real.sq_sqrt m0.le
      have rp := Real.sqrt_pos.mpr m0
      have r1 : 1 ≤ Real.sqrt (M:ℝ) := by nlinarith [Real.sqrt_nonneg (M:ℝ)]
      apply le_trans (le_of_eq (Real.norm_eq_abs _).symm)
      have hinner (p : Vec n × Vec n) :
          ‖∫ z, D (p,z) ∂(Q M)‖ ≤ (2*b/a)/Real.sqrt M := by
        let G (z : Fin M → Vec n) := (b + |S M p.2 z - M * U p.2|)/M/a
        have hg : Integrable (fun z => |S M p.2 z - M * U p.2|) (Q M) :=
          (((memLp_of_bounded (ae_of_all _ (sbd M p.2)) (sm M p.2).aestronglyMeasurable 1).integrable (by simp)).sub (integrable_const _)).abs
        have hgi : Integrable G (Q M) := (((integrable_const _).add hg).div_const _).div_const _
        calc
          _ ≤ ∫ z, ‖D (p,z)‖ ∂(Q M) := norm_integral_le_integral_norm _
          _ ≤ ∫ z, G z ∂(Q M) := by
            apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hgi
            filter_upwards with z
            apply (lipschitz (zbd p z).1 (ub p.2).1).trans
            apply div_le_div_of_nonneg_right _ ha.le
            have eq : Z (p,z) - U p.2 = (X p.2 p.1 + (S M p.2 z - M * U p.2))/M := by
              dsimp [Z]
              field_simp
              <;> ring
            rw [eq,abs_div,abs_of_pos m0]
            apply div_le_div_of_nonneg_right _ m0.le
            have hx : |X p.2 p.1| ≤ b := by rw [abs_of_pos (show 0 < X p.2 p.1 from Real.exp_pos _)]; exact (bd _ _).2
            exact (abs_add_le _ _).trans (add_le_add hx le_rfl)
          _ = (b + ∫ z, |S M p.2 z - M * U p.2| ∂(Q M))/M/a := by
            unfold G
            rw [integral_div,integral_div,integral_add (integrable_const _) hg]
            simp
          _ ≤ _ := by
            rw [div_le_div_iff₀ ha rp]
            have h := fluct M p.2
            calc
              _ ≤ ((b + Real.sqrt M*b)/M)*Real.sqrt M := by gcongr
              _ ≤ _ := by
                field_simp
                nlinarith [mul_nonneg (mul_nonneg hb.le rp.le) (sub_nonneg.mpr r1), congrArg (fun r : ℝ => r*b) rr]
      simpa using norm_integral_le_of_norm_le_const (ae_of_all ppos hinner)
    refine ⟨?_, 2*b/a, rate⟩
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 1).mono fun M hM => rate M hM)
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨hr.1,align_iff,?_,hr.2⟩
  rintro ⟨g,hg,hgu⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have uniq : ∀ μ : Measure (Vec (d+1)), IsSphereProb μ →
      relaxedObjective τ (sphereUnif (d+1)) ≤ relaxedObjective τ μ ∧
        (relaxedObjective τ μ = relaxedObjective τ (sphereUnif (d+1)) → μ = sphereUnif (d+1)) := by
    have kernel (u v : Vec (d+1)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
        Real.exp (inner ℝ u v / τ) =
          Real.exp (1/τ) * gaussKernel (1/(2*τ)) u v := by
      rw [gaussKernel, ← Real.exp_add, norm_sub_sq_real, hu, hv]
      congr 1
      field_simp
      <;> ring
    intro μ hμ
    letI := hμ.1
    let t := 1/(2*τ)
    have ht : 0 < t := by dsimp [t]; positivity
    have sphereProb : IsSphereProb (sphereUnif (d+1)) := by
      let σ := (volume : Measure (Vec (d+1))).toSphere
      have h0 : σ Set.univ ≠ 0 := by
        exact mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero _)
      haveI : IsProbabilityMeasure ((σ Set.univ)⁻¹ • σ) :=
        ⟨by simp [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]⟩
      constructor
      · exact Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
      · unfold sphereUnif
        rw [Measure.map_apply measurable_subtype_coe (Metric.isClosed_sphere.measurableSet.compl)]
        simp
    let σ := sphereUnif (d+1)
    let cone (S : Set (Vec (d+1))) := Set.image2 (fun (r : ℝ) (x : (Vec (d+1))) => r • x)
      (Set.Ioo 0 1) ((Metric.sphere 0 1) ∩ S)
    have form (S : Set (Vec (d+1))) (hS : MeasurableSet S) :
        σ S = ((volume : Measure (Vec (d+1))).toSphere Set.univ)⁻¹ *
          ((Module.finrank ℝ (Vec (d+1)) : ENNReal) * volume (cone S)) := by
      unfold σ sphereUnif
      rw [Measure.map_apply measurable_subtype_coe hS, Measure.smul_apply,
          Measure.toSphere_apply' _ (measurable_subtype_coe hS)]
      congr 3
      dsimp [cone]
      congr 1
      ext x
      simp [and_comm]
    have inv (L : (Vec (d+1)) ≃ₗᵢ[ℝ] (Vec (d+1))) : σ.map L = σ := by
      ext S hS
      rw [Measure.map_apply L.continuous.measurable hS, form _ (L.continuous.measurable hS), form _ hS]
      have he : cone (L ⁻¹' S) = L ⁻¹' cone S := by
        ext x
        constructor
        · rintro ⟨r,hr,y,⟨hy,hs⟩,rfl⟩
          exact ⟨r,hr,L y,⟨by simpa only [Metric.mem_sphere,dist_zero_right,L.norm_map] using hy,hs⟩,(L.map_smul r y).symm⟩
        · rintro ⟨r,hr,y,⟨hy,hs⟩,h⟩
          refine ⟨r,hr,L.symm y,⟨by simpa only [Metric.mem_sphere,dist_zero_right,L.symm.norm_map] using hy,by simpa using hs⟩, L.injective ?_⟩
          simpa using h
      rw [he, L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding]
    have pot (x y : (Vec (d+1))) (h : ‖x‖ = ‖y‖) :
        (∫ v, gaussKernel t x v ∂σ) = ∫ v, gaussKernel t y v ∂σ := by
      let L := (Submodule.span ℝ {x-y})ᗮ.reflection
      have hL : L x = y := Submodule.reflection_sub h
      calc
        _ = ∫ v, gaussKernel t y (L v) ∂σ := by
          apply integral_congr_ae
          filter_upwards with v
          rw [← hL]
          simp only [gaussKernel, ← L.map_sub, L.norm_map]
        _ = ∫ v, gaussKernel t y v ∂(σ.map L) := by
          rw [integral_map L.continuous.measurable.aemeasurable]
          unfold gaussKernel
          fun_prop
        _ = _ := by rw [inv]
    letI : IsProbabilityMeasure σ := sphereProb.1
    let u : (Vec (d+1)) := EuclideanSpace.single (0 : Fin (d+1)) (1 : ℝ)
    have hu : ‖u‖ = 1 := (EuclideanSpace.norm_single (0 : Fin (d+1)) (1 : ℝ)).trans norm_one
    let c := ∫ v, gaussKernel t u v ∂σ
    have strict (ν₁ ν₂ : Measure (Vec (d+1))) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
        0 ≤ signedEnergy (gaussKernel t) ν₁ ν₂ ∧
          (signedEnergy (gaussKernel t) ν₁ ν₂ = 0 → ν₁ = ν₂) := by
      let s := Real.sqrt (2*t)
      have hs : s ^ 2 = 2*t := Real.sq_sqrt (by positivity)
      have spectral (u v : Vec (d+1)) :
          (gaussKernel t u v : ℂ) = charFun (ProbabilityTheory.stdGaussian (Vec (d+1))) (s • (u-v)) := by
        rw [ProbabilityTheory.charFun_stdGaussian, gaussKernel, Complex.ofReal_exp]
        congr 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        push_cast
        have hs' : (s : ℂ)^2 = 2*(t : ℂ) := by exact_mod_cast hs
        linear_combination (‖u-v‖ : ℂ)^2 / 2 * hs'
      let γ := ProbabilityTheory.stdGaussian (Vec (d+1))
      let P (z x : Vec (d+1)) := Complex.exp ((inner ℝ x (s • z) : ℝ) * Complex.I)
      let F (z : Vec (d+1)) (p : Vec (d+1) × Vec (d+1)) :=
        P z p.1 * (starRingEnd ℂ) (P z p.2)
      have mass (μ ν : Measure (Vec (d+1))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
          (energy (gaussKernel t) μ ν : ℂ) =
            ∫ z, charFun μ (s • z) * (starRingEnd ℂ) (charFun ν (s • z)) ∂γ := by
        have intF : Integrable (Function.uncurry F) (γ.prod (μ.prod ν)) := by
          apply Integrable.of_bound (C := 1)
          · unfold Function.uncurry F P
            fun_prop
          · filter_upwards with x
            simp [Function.uncurry, F, P, Complex.norm_exp_ofReal_mul_I]
        have eqF (x y : Vec (d+1)) : (gaussKernel t x y : ℂ) = ∫ z, F z (x,y) ∂γ := by
          rw [spectral, charFun_apply]
          apply integral_congr_ae
          filter_upwards with z
          dsimp [F,P]
          rw [← Complex.exp_conj, ← Complex.exp_add]
          congr 1
          simp [real_inner_smul_right, inner_sub_right, real_inner_comm z, mul_sub]
          <;> ring
        have ki : Integrable (fun p : Vec (d+1) × Vec (d+1) => (gaussKernel t p.1 p.2 : ℂ)) (μ.prod ν) := by
          apply Integrable.of_bound (C := 1)
          · unfold gaussKernel
            fun_prop
          · filter_upwards with p
            rw [Complex.norm_real, Real.norm_eq_abs, gaussKernel, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _))
        unfold energy
        push_cast
        simp_rw [← integral_complex_ofReal]
        rw [← integral_prod _ ki]
        calc
          _ = ∫ p, ∫ z, F z p ∂γ ∂(μ.prod ν) := integral_congr_ae (ae_of_all _ fun p => eqF p.1 p.2)
          _ = _ := by
            rw [← integral_integral_swap intF]
            apply integral_congr_ae
            filter_upwards [intF.prod_right_ae] with z hz
            rw [integral_prod (F z) hz]
            simp [F,P, integral_const_mul, integral_mul_const, integral_conj, charFun_apply]
      let A (μ : Measure (Vec (d+1))) (z : Vec (d+1)) := charFun μ (s • z)
      let B (μ ν : Measure (Vec (d+1))) (z : Vec (d+1)) := A μ z * (starRingEnd ℂ) (A ν z)
      have cont (μ : Measure (Vec (d+1))) [IsFiniteMeasure μ] : Continuous (A μ) :=
        continuous_charFun.comp (show Continuous (fun z : Vec (d+1) => s • z) by fun_prop)
      have intB (μ ν : Measure (Vec (d+1))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] : Integrable (B μ ν) γ := by
        apply Integrable.of_bound (C := μ.real Set.univ * ν.real Set.univ)
        · exact ((cont μ).mul (Complex.continuous_conj.comp (cont ν))).aestronglyMeasurable
        · filter_upwards with z
          simpa [B,A] using mul_le_mul (norm_charFun_le (μ := μ) (s • z))
            (norm_charFun_le (μ := ν) (s • z)) (norm_nonneg _) (by positivity)
      let D (z : Vec (d+1)) := ‖A ν₁ z - A ν₂ z‖ ^ 2
      have diff (z : Vec (d+1)) : (D z : ℂ) =
          B ν₁ ν₁ z - B ν₁ ν₂ z - B ν₂ ν₁ z + B ν₂ ν₂ z := by
        simp only [D, Complex.ofReal_pow, B]
        rw [← Complex.mul_conj', map_sub]
        ring
      have integr : Integrable D γ := by
        refine Integrable.of_bound (f := D) (C := (ν₁.real Set.univ + ν₂.real Set.univ)^2) ?_ ?_
        · exact (((cont ν₁).sub (cont ν₂)).norm.pow 2).aestronglyMeasurable
        · filter_upwards with z
          change ‖(‖A ν₁ z - A ν₂ z‖ ^ 2 : ℝ)‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          apply pow_le_pow_left₀ (norm_nonneg _) _ 2
          exact (norm_sub_le _ _).trans (add_le_add (norm_charFun_le _) (norm_charFun_le _))
      have rep : signedEnergy (gaussKernel t) ν₁ ν₂ = ∫ z, D z ∂γ := by
        apply Complex.ofReal_injective
        rw [← integral_complex_ofReal]
        simp_rw [diff]
        rw [integral_add (f := fun x => B ν₁ ν₁ x - B ν₁ ν₂ x - B ν₂ ν₁ x) (((intB _ _).sub (intB _ _)).sub (intB _ _)) (intB _ _),
          integral_sub (f := fun x => B ν₁ ν₁ x - B ν₁ ν₂ x) ((intB _ _).sub (intB _ _)) (intB _ _), integral_sub (intB ν₁ ν₁) (intB ν₁ ν₂)]
        simp [signedEnergy, mass, B,A]
      rw [rep]
      refine ⟨integral_nonneg (fun z => sq_nonneg _), ?_⟩
      intro he
      have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all γ (fun z => (sq_nonneg _ : 0 ≤ D z))) integr).mp he
      have ha : A ν₁ =ᵐ[γ] A ν₂ := by
        filter_upwards [hz] with z hz
        simpa [D,sub_eq_zero] using hz
      haveI : (ProbabilityTheory.gaussianReal 0 1).IsOpenPosMeasure :=
        ⟨fun U ho hn he => ho.measure_ne_zero (μ := volume) hn
          (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero he)⟩
      haveI : γ.IsOpenPosMeasure := by
        dsimp [γ]
        rw [← ProbabilityTheory.map_pi_eq_stdGaussian]
        exact (PiLp.continuous_toLp 2 _).isOpenPosMeasure_map (fun x => ⟨WithLp.ofLp x, rfl⟩)
      have allz := Measure.eq_of_ae_eq ha (cont ν₁) (cont ν₂)
      apply Measure.ext_of_charFun
      funext z
      have h := congrFun allz (s⁻¹ • z)
      simpa [A,smul_smul, mul_inv_cancel₀ (show s ≠ 0 from (Real.sqrt_pos.mpr (by positivity)).ne')] using h
    let K := gaussKernel (k := d+1) t
    let V (x : (Vec (d+1))) := ∫ y, K x y ∂μ
    have sym (x y : (Vec (d+1))) : K x y = K y x := by simp only [K,gaussKernel,norm_sub_rev x]
    have kbd (x y : (Vec (d+1))) : K x y ∈ Set.Icc 0 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _))⟩
    have weighted (w : (Vec (d+1)) → ℝ) (wm : Measurable w) (C : ℝ) (wc : ∀ x, |w x| ≤ C) :
        (∫ x, ∫ y, K x y * w x * w y ∂μ ∂μ) ≤ ∫ x, V x * (w x)^2 ∂μ := by
      let L (p : (Vec (d+1)) × (Vec (d+1))) := K p.1 p.2 * w p.1^2
      let R (p : (Vec (d+1)) × (Vec (d+1))) := K p.1 p.2 * w p.2^2
      let T (p : (Vec (d+1)) × (Vec (d+1))) := K p.1 p.2 * w p.1 * w p.2
      have km : Measurable (fun p : (Vec (d+1)) × (Vec (d+1)) => K p.1 p.2) := by unfold K gaussKernel; fun_prop
      have wb (x : (Vec (d+1))) : |w x|^2 ≤ C^2 := pow_le_pow_left₀ (abs_nonneg _) (wc x) 2
      have li : Integrable L (μ.prod μ) := by
        refine Integrable.of_bound (f := L) (km.mul ((wm.comp measurable_fst).pow_const 2)).aestronglyMeasurable (C^2) ?_
        filter_upwards with p
        dsimp only [L]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kbd _ _).1, abs_sq]
        exact (mul_le_of_le_one_left (sq_nonneg _) (kbd _ _).2).trans (by simpa only [sq_abs] using wb p.1)
      have ri : Integrable R (μ.prod μ) := by
        have eq : R = (L ∘ Prod.swap) := by funext p; simp only [R,L,Function.comp_apply,Prod.swap]; rw [sym p.1 p.2]
        rw [eq]
        exact li.swap
      have ti : Integrable T (μ.prod μ) := by
        refine Integrable.of_bound (f := T) ((km.mul (wm.comp measurable_fst)).mul (wm.comp measurable_snd)).aestronglyMeasurable (C*C) ?_
        filter_upwards with p
        simp only [T,Real.norm_eq_abs,abs_mul,abs_of_nonneg (kbd _ _).1]
        exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (kbd _ _).2).trans (wc _)) (wc _) (abs_nonneg _) ((abs_nonneg _).trans (wc p.1))
      have eqR : (∫ p, R p ∂(μ.prod μ)) = ∫ p, L p ∂(μ.prod μ) := by
        rw [← integral_prod_swap L]
        apply integral_congr_ae
        filter_upwards with p
        simp only [R,L,Prod.swap,Function.comp_apply]
        rw [sym p.1 p.2]
      have mono := integral_mono (ti.add ti) (li.add ri) (fun p => show T p + T p ≤ L p + R p by
        dsimp [T,L,R]; nlinarith only [mul_nonneg (kbd p.1 p.2).1 (sq_nonneg (w p.1 - w p.2))])
      change (∫ p, T p + T p ∂(μ.prod μ)) ≤ ∫ p, L p + R p ∂(μ.prod μ) at mono
      rw [integral_add ti ti, integral_add li ri, eqR] at mono
      have he : (∫ p, T p ∂(μ.prod μ)) ≤ ∫ p, L p ∂(μ.prod μ) := by linarith
      rw [integral_prod _ ti, integral_prod _ li] at he
      simpa only [L,T,V,integral_mul_const] using he
    let δ := Real.exp (-4*t)
    have hd : 0 < δ := Real.exp_pos _
    have sp (ν : Measure (Vec (d+1))) (hv : IsSphereProb ν) : ∀ᵐ x ∂ν, ‖x‖ = 1 :=
      (show ∀ᵐ x ∂ν, x ∈ Metric.sphere 0 1 from ae_iff.mpr hv.2).mono fun _ h => mem_sphere_zero_iff_norm.mp h
    have km : Measurable (fun p : (Vec (d+1)) × (Vec (d+1)) => K p.1 p.2) := by unfold K gaussKernel; fun_prop
    have pm (ν : Measure (Vec (d+1))) [IsFiniteMeasure ν] : Measurable (fun x => ∫ y, K x y ∂ν) :=
      (km.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
    have vb (ν : Measure (Vec (d+1))) (hv : IsSphereProb ν) (x : (Vec (d+1))) (hx : ‖x‖ = 1) :
        (∫ y, K x y ∂ν) ∈ Set.Icc δ 1 := by
      letI := hv.1
      have ki := (memLp_of_bounded (ae_of_all ν (kbd x)) ((km.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) 1).integrable (by simp)
      constructor
      · have h : ∀ᵐ y ∂ν, δ ≤ K x y := by
          filter_upwards [sp ν hv] with y hy
          have hn := norm_sub_le x y
          rw [hx,hy] at hn
          have hn2 : ‖x-y‖^2 ≤ (2:ℝ)^2 := by gcongr; linarith
          exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr hn2)])
        simpa using integral_mono_ae (integrable_const (μ := ν) δ) ki h
      · simpa using integral_mono ki (integrable_const (μ := ν) (1:ℝ)) (fun y => (kbd x y).2)
    have hc : 0 < c := hd.trans_le (vb σ sphereProb u hu).1
    have unif (x : (Vec (d+1))) (hx : ‖x‖ = 1) : ∫ y, K x y ∂σ = c := pot x u (hx.trans hu.symm)
    let w (x : (Vec (d+1))) := c / max δ (V x)
    have wm : Measurable w := measurable_const.div (measurable_const.max (pm μ))
    have wp (x : (Vec (d+1))) : 0 < w x := div_pos hc (hd.trans_le (le_max_left _ _))
    have wc (x : (Vec (d+1))) : |w x| ≤ c/δ := by
      rw [abs_of_pos (wp x)]
      exact div_le_div_of_nonneg_left hc.le hd (le_max_left _ _)
    have wi : Integrable w μ := Integrable.of_bound wm.aestronglyMeasurable (c/δ) (ae_of_all _ wc)
    have wv (x : (Vec (d+1))) (hx : ‖x‖ = 1) : w x * V x = c := by
      dsimp only [w]
      rw [max_eq_right (vb μ hμ x hx).1,div_mul_cancel₀ _ (hd.trans_le (vb μ hμ x hx).1).ne']
    let η := μ.withDensity (fun x => ENNReal.ofReal (w x))
    haveI : IsFiniteMeasure η := isFiniteMeasure_withDensity_ofReal wi.2
    have dens (g : (Vec (d+1)) → ℝ) : ∫ x, g x ∂η = ∫ x, w x * g x ∂μ := by
      rw [integral_withDensity_eq_integral_toReal_smul wm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g]
      simp only [ENNReal.toReal_ofReal (wp _).le,smul_eq_mul]
      <;> rfl
    let m := ∫ x, w x ∂μ
    have mixed : energy K η σ = c*m := by
      unfold energy
      rw [dens,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [sp μ hμ] with x hx
      rw [unif x hx,mul_comm]
    have self : energy K σ σ = c := by
      unfold energy
      calc
        _ = ∫ _ : (Vec (d+1)), c ∂σ := integral_congr_ae ((sp σ sphereProb).mono unif)
        _ = c := by simp
    have swap (ν ξ : Measure (Vec (d+1))) [IsFiniteMeasure ν] [IsFiniteMeasure ξ] :
        energy K ν ξ = energy K ξ ν := by
      unfold energy
      have ki : Integrable (Function.uncurry K) (ν.prod ξ) :=
        Integrable.of_bound km.aestronglyMeasurable 1 (ae_of_all _ fun p => by
          change |K p.1 p.2| ≤ 1
          rw [abs_of_nonneg (kbd _ _).1]; exact (kbd _ _).2)
      rw [integral_integral_swap ki]
      apply integral_congr_ae
      filter_upwards with x
      exact integral_congr_ae (ae_of_all _ fun y => sym y x)
    have eub : energy K η η ≤ c*m := by
      unfold energy
      simp_rw [dens]
      calc
        _ = ∫ x, ∫ y, K x y * w x * w y ∂μ ∂μ := by
          apply integral_congr_ae
          filter_upwards with x
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with y
          ring
        _ ≤ _ := weighted w wm (c/δ) wc
        _ = _ := by
          unfold m
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards [sp μ hμ] with x hx
          linear_combination w x * wv x hx
    have mle : m ≤ 1 := by
      have h := (strict η σ).1
      change 0 ≤ energy K η η - energy K η σ - energy K σ η + energy K σ σ at h
      rw [swap σ η,mixed,self] at h
      by_contra! hlt
      nlinarith only [h,eub,mul_pos hc (sub_pos.mpr hlt)]
    let A := Real.exp (1/τ)
    have hA : 0 < A := Real.exp_pos _
    have expPot (ν : Measure (Vec (d+1))) (hv : IsSphereProb ν) (x : (Vec (d+1))) (hx : ‖x‖ = 1) :
        expPotential τ ν x = A * ∫ y, K x y ∂ν := by
      unfold expPotential
      rw [← integral_const_mul]
      exact integral_congr_ae ((sp ν hv).mono fun y hy => kernel x y hx hy)
    have value : relaxedObjective τ σ = Real.log (A*c) := by
      unfold relaxedObjective
      calc
        _ = ∫ _ : (Vec (d+1)), Real.log (A*c) ∂σ := by
          apply integral_congr_ae
          filter_upwards [sp σ sphereProb] with x hx
          rw [expPot σ sphereProb x hx,unif x hx]
        _ = _ := by simp
    have logi : Integrable (fun x => Real.log (w x)) μ := by
      have hb : ∀ᵐ x ∂μ, Real.log (w x) ∈ Set.Icc (Real.log c) (Real.log (c/δ)) := by
        filter_upwards [sp μ hμ] with x hx
        have vx := vb μ hμ x hx
        have wh : c ≤ w x := by
          dsimp only [w]
          rw [max_eq_right vx.1,le_div_iff₀ (hd.trans_le vx.1)]
          exact mul_le_of_le_one_right hc.le vx.2
        exact ⟨Real.log_le_log hc wh,Real.log_le_log (wp x) ((le_abs_self _).trans (wc x))⟩
      exact (memLp_of_bounded hb wm.log.aestronglyMeasurable 1).integrable (by simp)
    have formula : relaxedObjective τ μ = Real.log (A*c) - ∫ x, Real.log (w x) ∂μ := by
      unfold relaxedObjective
      calc
        _ = ∫ x, Real.log (A*c) - Real.log (w x) ∂μ := by
          apply integral_congr_ae
          filter_upwards [sp μ hμ] with x hx
          rw [expPot μ hμ x hx, ← Real.log_div (mul_pos hA hc).ne' (wp x).ne']
          congr 1
          apply (eq_div_iff (wp x).ne').2
          change A * V x * w x = A*c
          linear_combination A * wv x hx
        _ = _ := by rw [integral_sub (integrable_const _) logi]; simp <;> rfl
    have upper := integral_mono logi (wi.sub (integrable_const (μ := μ) (1:ℝ))) (fun x => Real.log_le_sub_one_of_pos (wp x))
    change (∫ x, Real.log (w x) ∂μ) ≤ ∫ x, w x - 1 ∂μ at upper
    rw [integral_sub wi (integrable_const _)] at upper
    simp only [integral_const,probReal_univ,one_smul] at upper
    change (∫ x, Real.log (w x) ∂μ) ≤ m-1 at upper
    change relaxedObjective τ σ ≤ _ ∧ (_ = relaxedObjective τ σ → _)
    rw [value,formula]
    constructor
    · linarith only [upper,mle]
    · intro he
      have heq : (∫ x, Real.log (w x) ∂μ) = ∫ x, w x - 1 ∂μ := by
        rw [integral_sub wi (integrable_const _)]
        simp only [integral_const,probReal_univ,one_smul]
        change _ = m-1
        linarith only [he,upper,mle]
      have heqa := (integral_eq_iff_of_ae_le logi (wi.sub (integrable_const _)) (ae_of_all μ (fun x => Real.log_le_sub_one_of_pos (wp x)))).mp heq
      have hV : V =ᵐ[μ] fun _ => c := by
        filter_upwards [sp μ hμ,heqa] with x hx heq
        have hw : w x = 1 := by
          by_contra hn
          exact (Real.log_lt_sub_one_of_pos (wp x) hn).ne heq
        simpa only [hw,one_mul] using wv x hx
      have mm : energy K μ σ = c := by
        unfold energy
        calc
          _ = ∫ _ : (Vec (d+1)), c ∂μ := integral_congr_ae ((sp μ hμ).mono unif)
          _ = c := by simp
      have ee : energy K μ μ = c := by simpa [energy,V] using integral_congr_ae hV
      apply (strict μ σ).2
      change energy K μ μ - energy K μ σ - energy K σ μ + energy K σ σ = 0
      rw [swap σ μ,mm,self,ee]
      ring
  have push (k : Vec n → Vec (d+1)) (hk : IsEncoder k) : IsSphereProb (pdata.map k) := by
    constructor
    · exact Measure.isProbabilityMeasure_map hk.1.aemeasurable
    · rw [Measure.map_apply hk.1 Metric.isClosed_sphere.measurableSet.compl]
      have he : k ⁻¹' (Metric.sphere 0 1)ᶜ = ∅ := by
        ext x
        simp [Metric.mem_sphere,hk.2]
      rw [he,measure_empty]
  have obj (k : Vec n → Vec (d+1)) (hk : IsEncoder k) :
      uniformTerm pdata k τ = relaxedObjective τ (pdata.map k) := by
    have km : Measurable (fun p : Vec (d+1) × Vec (d+1) => Real.exp (inner ℝ p.1 p.2 / τ)) := by fun_prop
    haveI := (push k hk).1
    have pm : Measurable (expPotential τ (pdata.map k)) :=
      (km.stronglyMeasurable.integral_prod_right' (ν := pdata.map k)).measurable
    unfold relaxedObjective uniformTerm
    rw [integral_map hk.1.aemeasurable pm.log.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with x
    unfold expPotential
    rw [integral_map hk.1.aemeasurable (by fun_prop)]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    rw [real_inner_comm]
  constructor
  · intro h
    apply (uniq _ (push f hf)).2
    apply le_antisymm _ (uniq _ (push f hf)).1
    have hh := h g hg
    rw [obj f hf,obj g hg,hgu] at hh
    exact hh
  · intro h k hk
    rw [obj f hf,obj k hk,h]
    exact (uniq _ (push k hk)).1

end AlignmentUniformity
