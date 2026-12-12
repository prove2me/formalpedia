-- Prove2me | solution 1 for ExPostPrivacy.positive_moment_boundary
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:32:36.612744+00:00
-- url     : https://prove2.me/submissions/3f8dc81c-d542-43bd-9ec4-1c03293539d1

import Theorems.hex_ed.hex_50.Thm_ExPostPrivacy_conditional_mgf_product
import Definitions.hex_e9.hex_87.Def_ExPostPrivacy_Filters
open MeasureTheory ProbabilityTheory PrivInfoHier.Main ExPostPrivacy
open scoped ENNReal NNReal ProbabilityTheory

open Filter
noncomputable section
private def ex (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

private theorem ex_add (s t : ℝ) : ex (s+t) = ex s * ex t := by
  unfold ex
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

private theorem ex_pow (s t : ℝ) : ex s ^ t = ex (s*t) := by
  unfold ex
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), Real.exp_mul]

private theorem ex_fin (s : ℝ) : ex s ≠ ⊤ := ENNReal.ofReal_ne_top
private theorem ex_pos (s : ℝ) : 0 < ex s := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
private theorem ex_zero : ex 0 = 1 := by simp [ex]


variable {X R Y : Type} [MeasurableSpace R] [MeasurableSpace Y]

private theorem first_law (P : Process X R Y) (A : RequestStrategy R Y) (x : X) :
    (interLaw P A x).map (fun w => w 0) = roundKernel P A x 0 isEmptyElim := by
  let m := roundKernel P A x 0 isEmptyElim
  let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) => R × Y)
  have hh : (interLaw P A x).map (Preorder.frestrictLe 0) = m.map e.symm := by
    unfold interLaw Kernel.trajMeasure
    rw [Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp]
  have he : e ∘ (Preorder.frestrictLe 0 : Path R Y → _) = fun w => w 0 := by
    funext w
    change w (default : Finset.Iic (0 : ℕ)).val = _
    congr 1
  rw [← he, ← Measure.map_map e.measurable (by fun_prop), hh]
  exact e.symm.map_symm_map

private def roundAvg (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (n : ℕ) (F : Path R Y → ℝ≥0∞) (w : Path R Y) :=
  ∫⁻ z, F (Function.update w n z) ∂roundKernel P A x n (fun i => w i.val)

private theorem round_disintegrate (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (n : ℕ) {F : Path R Y → ℝ≥0∞} (hF : Measurable F)
    (hdep : ∀ w w', (∀ i, i ≤ n → w i = w' i) → F w = F w') :
    (∫⁻ w, F w ∂interLaw P A x) =
      ∫⁻ w, roundAvg P A x n F w ∂interLaw P A x := by
  let μ := interLaw P A x
  have hμ : IsProbabilityMeasure μ := by unfold μ interLaw; infer_instance
  cases n with
  | zero =>
    let G := fun z : R × Y => F (fun _ => z)
    have hG : Measurable G := hF.comp (measurable_pi_lambda _ fun _ => measurable_id)
    have hG' : F = fun w => G (w 0) := funext fun w => hdep w _ (fun i hi => by
      rw [Nat.eq_zero_of_le_zero hi])
    have hK (w : Path R Y) : roundAvg P A x 0 F w =
        ∫⁻ z, G z ∂roundKernel P A x 0 isEmptyElim := by
      unfold roundAvg
      rw [show (fun i : Fin 0 => w i.val) = (isEmptyElim : Hist R Y 0) from Subsingleton.elim _ _]
      apply lintegral_congr
      intro z
      exact hdep _ _ (fun i hi => by rw [Nat.eq_zero_of_le_zero hi, Function.update_self])
    have : IsProbabilityMeasure (interLaw P A x) := hμ
    simp_rw [hK]
    rw [lintegral_const, measure_univ, mul_one, ← first_law P A x,
       lintegral_map hG (measurable_pi_apply 0), hG']
  | succ n =>
    let H := Finset.Iic n → R × Y
    let pre : Path R Y → H := Preorder.frestrictLe n
    have hpre : Measurable pre := measurable_pi_lambda _ fun i => measurable_pi_apply _
    let K := stepKernel P A x n
    have he : (μ.map pre) ⊗ₘ K = μ.map (fun w => (pre w, w (n+1))) :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ => R × Y) (κ := stepKernel P A x)
        (μ₀ := roundKernel P A x 0 isEmptyElim) (a := n)
    let fill := fun (p : H × (R × Y)) i => if hi : i ≤ n then
        p.1 ⟨i,Finset.mem_Iic.mpr hi⟩ else p.2
    have hf : Measurable fill := by
      apply measurable_pi_lambda
      intro i
      by_cases hi : i ≤ n
      · simp only [fill,dif_pos hi]
        exact (measurable_pi_apply _).comp measurable_fst
      · simp only [fill,dif_neg hi]
        exact measurable_snd
    let G := F ∘ fill
    have hG : Measurable G := hF.comp hf
    have hval (w : Path R Y) (z : R × Y) : G (pre w,z) = F (Function.update w (n+1) z) := by
      apply hdep
      intro i hi
      by_cases hl : i ≤ n
      · simp only [fill,dif_pos hl,Function.update_of_ne (show i ≠ n+1 by omega)]
        rfl
      · have : i = n+1 := by omega
        subst i
        simp [fill]
    have hEq := Measure.lintegral_compProd (μ := μ.map pre) (κ := K) hG
    rw [he, lintegral_map hG (hpre.prodMk (measurable_pi_apply _)),
      lintegral_map (Measurable.lintegral_kernel_prod_right' (κ := K) hG) hpre] at hEq
    simp_rw [hval,Function.update_eq_self] at hEq
    exact hEq


private def past (m : ℕ) (w : Path R Y) : Hist R Y m := fun i => w i.val

private theorem past_meas (m : ℕ) : Measurable (past (R := R) (Y := Y) m) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

private def pack (m : ℕ) (p : (Hist R Y m × R) × Y) : Hist R Y (m+1) :=
  Fin.snoc (α := fun _ => R × Y) p.1.1 (p.1.2,p.2)

private theorem pack_meas (m : ℕ) : Measurable (pack (R := R) (Y := Y) m) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [pack,Fin.snoc_last]
    exact measurable_fst.snd.prodMk measurable_snd
  · simp only [pack,Fin.snoc_castSucc]
    exact (measurable_pi_apply _).comp measurable_fst.fst

private theorem pack_embed [StandardBorelSpace R] [StandardBorelSpace Y] (m : ℕ) :
    MeasurableEmbedding (pack (R := R) (Y := Y) m) := by
  apply (pack_meas m).measurableEmbedding
  rintro ⟨⟨h,r⟩,y⟩ ⟨⟨h',r'⟩,y'⟩ he
  have he1 : h = h' := funext fun i => by
    simpa only [pack,Fin.snoc_castSucc] using congrFun he i.castSucc
  have he2 : (r,y) = (r',y') := by
    simpa only [pack,Fin.snoc_last] using congrFun he (Fin.last m)
  simp_all

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem pack_update (m : ℕ) (w : Path R Y) (z : R × Y) :
    past (m+1) (Function.update w m z) = pack m ((past m w,z.1),z.2) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [past,pack]
  · simp [past,pack,Function.update_of_ne j.isLt.ne]

private theorem front_eq (P : Process X R Y) (A : RequestStrategy R Y) (x : X) (m : ℕ) :
    front P A (m+1) x = (front P A m x ⊗ₘ A.kernel m ⊗ₘ mechKernel P x m).map (pack m) := by
  have : IsProbabilityMeasure (interLaw P A x) := by unfold interLaw; infer_instance
  let q := pack (R := R) (Y := Y) m ∘ MeasurableEquiv.prodAssoc.symm
  have hq : Measurable q := (pack_meas m).comp MeasurableEquiv.prodAssoc.symm.measurable
  have hm : Measurable (past (R := R) (Y := Y) m) := past_meas m
  rw [← Measure.compProd_assoc,Measure.map_map (pack_meas m) MeasurableEquiv.prodAssoc.symm.measurable]
  change (interLaw P A x).map (past (m+1)) =
    ((interLaw P A x).map (past m) ⊗ₘ roundKernel P A x m).map q
  ext1 S hS
  let F : Hist R Y (m+1) → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hS
  have hv : ∀ w v, (∀ i, i ≤ m → w i = v i) →
      (F ∘ past (m+1)) w = (F ∘ past (m+1)) v := by
    intro w v he
    exact congrArg F (funext fun i => he i.val (Nat.le_of_lt_succ i.isLt))
  have hw (M : Measure (Hist R Y (m+1))) : M S = ∫⁻ z, F z ∂M := by
    simp [F,lintegral_indicator hS]
  rw [hw,hw,lintegral_map hF (past_meas _),lintegral_map hF hq]
  change (∫⁻ w, (F ∘ past (m+1)) w ∂interLaw P A x) =
    ∫⁻ u, (F ∘ q) u ∂(interLaw P A x).map (past m) ⊗ₘ roundKernel P A x m
  rw [round_disintegrate P A x m (hF.comp (past_meas _)) hv,
    Measure.lintegral_compProd (hF.comp hq),
    lintegral_map (Measurable.lintegral_kernel_prod_right' (κ := roundKernel P A x m) (hF.comp hq)) hm]
  apply lintegral_congr
  intro w
  unfold roundAvg
  apply lintegral_congr
  intro z
  exact congrArg F (pack_update m w z)


private def cost (c : (n : ℕ) → Hist R Y n × R → Y → ℝ) (m : ℕ) (h : Hist R Y m) :=
  ∑ i : Fin m, c i.val
    ((fun j => h (j.castLT (lt_trans j.isLt i.isLt))), (h i).1) (h i).2

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem cost_pack (c : (n : ℕ) → Hist R Y n × R → Y → ℝ) (m : ℕ) (p : (Hist R Y m × R) × Y) :
    cost c (m+1) (pack m p) = cost c m p.1.1 + c m p.1 p.2 := by
  unfold cost
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp only [pack,Fin.snoc_castSucc, Fin.val_castSucc]
    congr 3
    funext j
    exact Fin.snoc_castSucc (α := fun _ => R × Y) _ _ (j.castLT (lt_trans j.isLt i.isLt))
  · simp only [pack,Fin.snoc_last,Fin.val_last]
    have he : (fun j : Fin m => pack m p j.castSucc) = p.1.1 :=
      funext fun j => Fin.snoc_castSucc (α := fun _ => R × Y) _ _ _
    exact congrArg (fun h => c m (h,p.1.2) p.2) he

private theorem cost_meas (c : (n : ℕ) → Hist R Y n × R → Y → ℝ) (hc : ∀ n, Measurable (Function.uncurry (c n))) (m : ℕ) : Measurable (cost c m) := by
  apply Finset.measurable_fun_sum
  intro i _
  apply (hc i.val).comp
    (Measurable.prodMk (Measurable.prodMk (measurable_pi_lambda _ (fun _ => measurable_pi_apply _))
      (measurable_pi_apply i).fst) (measurable_pi_apply i).snd)

end

section
variable {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y] [StandardBorelSpace Y]
    (M N : Measure H) [IsProbabilityMeasure M] [IsProbabilityMeasure N]
    (K L : Kernel H Y) [IsMarkovKernel K] [IsMarkovKernel L]

private theorem cert_rn :
    ∀ᵐ p ∂M ⊗ₘ K, N.rnDeriv M p.1 * L.rnDeriv K p.1 p.2 ≤
      (N ⊗ₘ L).rnDeriv (M ⊗ₘ K) p := by
  let f := fun p : H × Y => N.rnDeriv M p.1 * L.rnDeriv K p.1 p.2
  have hf : Measurable f := ((Measure.measurable_rnDeriv _ _).comp measurable_fst).mul
    (Kernel.measurable_rnDeriv L K)
  have h : (M ⊗ₘ K).withDensity f ≤ N ⊗ₘ L := by
    apply Measure.le_iff.mpr
    intro S hS
    rw [withDensity_apply f hS, ← lintegral_indicator hS,
      Measure.lintegral_compProd (hf.indicator hS), Measure.compProd_apply hS]
    refine le_trans ?_ (lintegral_mono' (Measure.withDensity_rnDeriv_le N M)
      (le_refl (fun a => L a (Prod.mk a ⁻¹' S))))
    rw [lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _)
      (Kernel.measurable_kernel_prodMk_left hS)]
    apply lintegral_mono
    intro a
    let T := Prod.mk a ⁻¹' S
    have hT : MeasurableSet T := measurable_prodMk_left hS
    have eq : (fun y => S.indicator f (a,y)) = T.indicator
        (fun y => N.rnDeriv M a * L.rnDeriv K a y) := by
      funext y
      by_cases hy : (a,y) ∈ S <;> simp [T,hy,f]
    dsimp only [Pi.mul_apply]
    rw [eq,lintegral_indicator hT,
      lintegral_const_mul (N.rnDeriv M a) (Kernel.measurable_rnDeriv_right _ _ _)]
    apply mul_le_mul_right
    have hk : L.rnDeriv K a =ᵐ[K a] (L a).rnDeriv (K a) := Kernel.rnDeriv_eq_rnDeriv_measure
    exact (lintegral_congr_ae (ae_restrict_of_ae hk)).trans_le (Measure.setLIntegral_rnDeriv_le T)
  have : IsFiniteMeasure ((M ⊗ₘ K).withDensity f) := isFiniteMeasure_of_le _ h
  have hr := Measure.rnDeriv_add' ((N ⊗ₘ L) - (M ⊗ₘ K).withDensity f)
    ((M ⊗ₘ K).withDensity f) (M ⊗ₘ K)
  rw [Measure.sub_add_cancel_of_le h] at hr
  filter_upwards [hr,Measure.rnDeriv_withDensity (M ⊗ₘ K) hf] with p hp hpf
  rw [hp,Pi.add_apply,hpf]
  exact le_add_self


end

noncomputable section
variable {X R Y : Type} [MeasurableSpace R] [MeasurableSpace Y]
    [StandardBorelSpace R] [StandardBorelSpace Y]
    (P : Process X R Y) (A : RequestStrategy R Y) (x x' : X)

private def loss (n : ℕ) (h : Hist R Y n × R) (y : Y) :=
  Real.log (((mechKernel P x n).rnDeriv (mechKernel P x' n) h y).toReal)

omit [StandardBorelSpace R] in
private theorem lm (n : ℕ) : Measurable (Function.uncurry (loss P x x' n)) :=
  (Kernel.measurable_rnDeriv _ _).ennreal_toReal.log

omit [StandardBorelSpace R] in
private theorem law_loss (n : ℕ) (h : Hist R Y n × R)
    (ha : (P.rule n h).law x ≪ (P.rule n h).law x') :
    ∀ᵐ y ∂(P.rule n h).law x,
      ex (loss P x x' n h y) = ((P.rule n h).law x).rnDeriv ((P.rule n h).law x') y ∧
      ex (-loss P x x' n h y) = (mechKernel P x' n).rnDeriv (mechKernel P x n) h y := by
  let K := mechKernel P x n
  let L := mechKernel P x' n
  have h1 : K.rnDeriv L h =ᵐ[L h] (K h).rnDeriv (L h) := Kernel.rnDeriv_eq_rnDeriv_measure
  have h2 : L.rnDeriv K h =ᵐ[K h] (L h).rnDeriv (K h) := Kernel.rnDeriv_eq_rnDeriv_measure
  change K h ≪ L h at ha
  change ∀ᵐ y ∂K h, _
  filter_upwards [ha.ae_le h1,h2,Measure.rnDeriv_pos ha,
    ha.ae_le (Measure.rnDeriv_ne_top (K h) (L h)), Measure.inv_rnDeriv ha] with y hy hy' hp ht hi
  have he : ex (loss P x x' n h y) = (K h).rnDeriv (L h) y := by
    change ENNReal.ofReal (Real.exp (Real.log (K.rnDeriv L h y).toReal)) = _
    rw [hy,Real.exp_log (ENNReal.toReal_pos hp.ne' ht), ENNReal.ofReal_toReal ht]
  refine ⟨he,?_⟩
  change ex _ = L.rnDeriv K h y
  rw [hy', ← hi, Pi.inv_apply, ← he]
  unfold ex
  rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]

omit [StandardBorelSpace R] [StandardBorelSpace Y] in
private theorem pr (n : ℕ) : IsProbabilityMeasure (front P A n x) := by
  have : IsProbabilityMeasure (interLaw P A x) := by unfold interLaw; infer_instance
  exact Measure.isProbabilityMeasure_map (past_meas n).aemeasurable

private theorem frn
    (ha : ∀ n h, (P.rule n h).law x ≪ (P.rule n h).law x') (m : ℕ) :
    front P A m x ≪ front P A m x' ∧
    ∀ᵐ h ∂front P A m x, ex (-cost (loss P x x') m h) ≤
      (front P A m x').rnDeriv (front P A m x) h := by
  induction m with
  | zero =>
    have : IsProbabilityMeasure (front P A 0 x) := pr P A x _
    have : IsProbabilityMeasure (front P A 0 x') := pr P A x' _
    have he : front P A 0 x' = front P A 0 x := by
      ext1 s _
      rcases Set.eq_empty_or_nonempty s with hs|⟨y,hy⟩
      · simp [hs]
      · have h : s = Set.univ := Set.eq_univ_of_forall fun z => (Subsingleton.elim y z) ▸ hy
        simp [h]
    rw [he]
    refine ⟨Measure.AbsolutelyContinuous.rfl,?_⟩
    filter_upwards [Measure.rnDeriv_self (front P A 0 x)] with h hh
    simp [hh,cost,ex]
  | succ n ih =>
    let M := front P A n x
    let N := front P A n x'
    have : IsProbabilityMeasure M := pr P A x _
    have : IsProbabilityMeasure N := pr P A x' _
    let B := A.kernel n
    have : IsMarkovKernel B := A.isMarkov n
    let K := mechKernel P x n
    let L := mechKernel P x' n
    have h1 : M ⊗ₘ B ≪ N ⊗ₘ B :=
      ih.1.compProd (Eventually.of_forall fun _ => Measure.AbsolutelyContinuous.rfl)
    have h2 : M ⊗ₘ B ⊗ₘ K ≪ N ⊗ₘ B ⊗ₘ L := h1.compProd (Eventually.of_forall (ha n))
    rw [front_eq P A x,front_eq P A x']
    refine ⟨h2.map (pack_meas _), (ae_map_iff (pack_meas n).aemeasurable
      (measurableSet_le ((cost_meas _ (lm P x x') _).neg.exp.ennreal_ofReal)
      (Measure.measurable_rnDeriv _ _))).mpr ?_⟩
    have hprev : ∀ᵐ p ∂M ⊗ₘ B, ex (-cost (loss P x x') n p.1) ≤ (N ⊗ₘ B).rnDeriv (M ⊗ₘ B) p := by
      filter_upwards [cert_rn M N B B, show ∀ᵐ p ∂M ⊗ₘ B, ex (-cost (loss P x x') n p.1) ≤
        N.rnDeriv M p.1 ∧ B.rnDeriv B p.1 p.2 = 1 from by
        apply Measure.ae_compProd_of_ae_ae
        · exact (measurableSet_le (((cost_meas _ (lm P x x') _).comp measurable_fst).neg.exp.ennreal_ofReal)
            ((Measure.measurable_rnDeriv _ _).comp measurable_fst)).inter
            (measurableSet_eq_fun (Kernel.measurable_rnDeriv _ _) measurable_const)
        filter_upwards [ih.2] with h hh
        have he : B.rnDeriv B h =ᵐ[B h] (B h).rnDeriv (B h) := Kernel.rnDeriv_eq_rnDeriv_measure
        filter_upwards [he.trans (Measure.rnDeriv_self _)] with y hy using ⟨hh,hy⟩] with p hp he
      rw [he.2,mul_one] at hp
      exact he.1.trans hp
    filter_upwards [(pack_embed n).rnDeriv_map (N ⊗ₘ B ⊗ₘ L) (M ⊗ₘ B ⊗ₘ K),
      cert_rn (M ⊗ₘ B) (N ⊗ₘ B) K L,
      show ∀ᵐ p ∂M ⊗ₘ B ⊗ₘ K, ex (-cost (loss P x x') n p.1.1) ≤
        (N ⊗ₘ B).rnDeriv (M ⊗ₘ B) p.1 ∧ ex (-loss P x x' n p.1 p.2) = L.rnDeriv K p.1 p.2 from by
          apply Measure.ae_compProd_of_ae_ae
          · exact (measurableSet_le (((cost_meas _ (lm P x x') _).comp measurable_fst.fst).neg.exp.ennreal_ofReal)
              ((Measure.measurable_rnDeriv _ _).comp measurable_fst)).inter
              (measurableSet_eq_fun (lm P x x' n).neg.exp.ennreal_ofReal (Kernel.measurable_rnDeriv _ _))
          filter_upwards [hprev] with h hh
          filter_upwards [law_loss P x x' n h (ha n h)] with y hy using ⟨hh,hy.2⟩] with p hp he h
    change ex (-cost (loss P x x') (n+1) (pack n p)) ≤ _
    rw [cost_pack,neg_add,ex_add]
    exact (mul_le_mul' h.1 h.2.le).trans (he.trans hp.ge)

private theorem clip_est
    (ha : ∀ n h, (P.rule n h).law x ≪ (P.rule n h).law x') (n : ℕ) :
    ∀ᵐ w ∂interLaw P A x, ex (-cost (loss P x x') (n+1) (past _ w)) ≤
      (prefixLaw (interLaw P A) n x').rnDeriv (prefixLaw (interLaw P A) n x) (clip n w) := by
  let f : Hist R Y (n+1) → Path R Y := fun h i => h ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hf : Measurable f := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have he := hf.measurableEmbedding (by
    intro h k e
    funext i
    have hi : min i.val n = i.val := min_eq_left (Nat.le_of_lt_succ i.isLt)
    simpa only [f,hi] using congrFun e i.val)
  have : IsProbabilityMeasure (front P A (n+1) x) := pr P A x _
  have : IsProbabilityMeasure (front P A (n+1) x') := pr P A x' _
  have h := he.rnDeriv_map (front P A (n+1) x') (front P A (n+1) x)
  have eq (z : X) : (front P A (n+1) z).map f = prefixLaw (interLaw P A) n z :=
    Measure.map_map hf (past_meas _)
  rw [eq,eq] at h
  exact ae_of_ae_map (past_meas _).aemeasurable ((frn P A x x' ha (n+1)).2.and h |>.mono
    fun z hz => hz.1.trans hz.2.ge)

private def gmass (v : ℝ) := Real.sqrt (Real.pi / (v/2))

private theorem gint (v : ℝ) (hv : 0 < v) :
    (∫⁻ r : ℝ, ex (-(v/2) * r^2)) = ENNReal.ofReal (gmass v) := by
  unfold gmass ex
  rw [← integral_gaussian, ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_neg_mul_sq (half_pos hv)) (Eventually.of_forall fun r => (Real.exp_pos _).le)]

private def bet (γ a l r : ℝ) := ex (-(γ/2) * r^2) * ex (|r| *l - |r| *(|r|+1)*a)

private theorem g_price (γ β a l : ℝ) (hg : 0 < γ) (hb : 0 < β) (hb' : β < 1)
    (ha : 0 ≤ a) (hl : a + mix (2*a) γ β ≤ l) :
    ENNReal.ofReal (gmass γ / β) ≤ ∫⁻ r, bet γ a l r := by
  let v := 2*a + γ
  let b := mix (2*a) γ β
  have hv : 0 < v := by unfold v; positivity
  have h0 : 0 ≤ b := Real.sqrt_nonneg _
  have hq : 1 ≤ v / (γ*β^2) := by
    rw [le_div_iff₀ (by positivity)]
    have : β^2 ≤ 1 := by nlinarith
    unfold v
    nlinarith
  have hb2 : b^2 = v * Real.log (v / (γ*β^2)) :=
    Real.sq_sqrt (mul_nonneg hv.le (Real.log_nonneg hq))
  have h1 : gmass γ / β = Real.exp (b^2/(2*v)) * gmass v := by
    have hh : Real.exp (b^2/(2*v))^2 = v / (γ*β^2) := by
      rw [sq,← Real.exp_add,hb2,show v * Real.log (v / (γ*β^2)) / (2*v) +
        v * Real.log (v / (γ*β^2)) / (2*v) = Real.log (v / (γ*β^2)) by field_simp; ring,
        Real.exp_log (by positivity)]
    unfold gmass
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow, Real.sq_sqrt (by positivity), mul_pow,hh, Real.sq_sqrt (by positivity)]
    field_simp
  rw [h1, ENNReal.ofReal_mul (Real.exp_pos _).le, ← gint _ hv,
    ← lintegral_sub_right_eq_self (fun r : ℝ => ex (-(v/2)*r^2)) (b/v),
    ← lintegral_const_mul _ (by unfold ex; fun_prop)]
  apply lintegral_mono
  intro r
  change ex _ * ex _ ≤ ex _ * ex _
  rw [← ex_add, ← ex_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have he : b^2 / (2*v) + -(v/2)*(r - b/v)^2 = r*b - (v/2)*r^2 := by field_simp; ring
  rw [he]
  have h3 : r*b ≤ |r| *(l-a) := (mul_le_mul_of_nonneg_right (le_abs_self _) h0).trans
    (mul_le_mul_of_nonneg_left (show b ≤ l-a by change a+b ≤ l at hl; linarith) (abs_nonneg r))
  unfold v
  nlinarith [congrArg (fun t => t*a) (sq_abs r)]

private def account (γ : ℝ) (c : Charge R Y) (n : ℕ) (w : Path R Y) :=
  ∫⁻ r, bet γ (cost c.val n (past n w)) (cost (loss P x x') n (past n w)) r

private theorem acct_swap (γ : ℝ) (c : Charge R Y) (n : ℕ) (μ : Measure (Path R Y)) [IsFiniteMeasure μ] :
    (∫⁻ w, account P x x' γ c n w ∂μ) =
    ∫⁻ r, ∫⁻ w, bet γ (cost c.val n (past n w)) (cost (loss P x x') n (past n w)) r ∂μ := by
  apply lintegral_lintegral_swap
  have h1 := (cost_meas _ c.meas n).comp (past_meas n)
  have h2 := (cost_meas _ (lm P x x') n).comp (past_meas n)
  have u : Measurable (fun z : Path R Y × ℝ => |z.2|) := measurable_snd.abs
  have v : Measurable (fun z : Path R Y × ℝ => -(γ/2)*z.2^2) :=
    measurable_const.mul (measurable_snd.pow_const _)
  exact (v.exp.ennreal_ofReal.mul (((u.mul (h2.comp measurable_fst)).sub
    ((u.mul (u.add measurable_const)).mul (h1.comp measurable_fst))).exp.ennreal_ofReal)).aemeasurable

private theorem acct_step (γ : ℝ) (c : Charge R Y)
    (hs : ∀ n h,
      let U := (P.rule n h).law x
      let V := (P.rule n h).law x'
      U ≪ V ∧ V ≪ U ∧ ∀ r : ℝ, 0 < r →
        (∫⁻ y, (U.rnDeriv V y)^r *
          ENNReal.ofReal (Real.exp (-(r*(r+1)*c.val n h y))) ∂U) ≤ 1)
    (n : ℕ) (S : Set (Hist R Y n)) (hS : MeasurableSet S) :
    (∫⁻ w in past n ⁻¹' S, account P x x' γ c (n+1) w ∂interLaw P A x) ≤
    (∫⁻ w in past n ⁻¹' S, account P x x' γ c n w ∂interLaw P A x) := by
  have : IsProbabilityMeasure (interLaw P A x) := by unfold interLaw; infer_instance
  rw [acct_swap,acct_swap]
  apply lintegral_mono
  intro r
  let l := fun i h y => |r| * loss P x x' i h y - |r| * (|r|+1) * c.val i h y
  have hl (i : ℕ) : Measurable (Function.uncurry (l i)) :=
    (measurable_const.mul (lm P x x' i)).sub (measurable_const.mul (c.meas i))
  have hm (i : ℕ) (h : Hist R Y i × R) : (∫⁻ y, ex (l i h y) ∂(P.rule i h).law x) ≤ 1 := by
    by_cases hr : r = 0
    · have : IsProbabilityMeasure ((P.rule i h).law x) := by
        change IsProbabilityMeasure (mechKernel P x i h)
        infer_instance
      simp [l,hr,ex]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) ((hs i h).2.2 _ (abs_pos.mpr hr))
    filter_upwards [law_loss P x x' i h (hs i h).1] with y hy
    unfold l
    rw [sub_eq_add_neg,ex_add,mul_comm |r| (loss _ _ _ _ _ _), ← ex_pow,hy.1]
    rfl
  let M := fun (k : ℕ) (w : Path R Y) => Real.exp (∑ i ∈ Finset.range k, l i (context i w) (w i).2)
  have H := conditional_mgf_product P A x l hl hm
  have he (k : ℕ) (w : Path R Y) :
      bet γ (cost c.val k (past k w)) (cost (loss P x x') k (past k w)) r =
      ex (-(γ/2) * r^2) * ENNReal.ofReal (M k w) := by
    unfold bet M ex
    rw [← Fin.sum_univ_eq_sum_range (fun i => l i (context i w) (w i).2)]
    simp only [l, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  have hM (k : ℕ) : Measurable (fun w => ENNReal.ofReal (M k w)) := by
    apply Measurable.ennreal_ofReal
    apply Measurable.exp
    apply Finset.measurable_fun_sum
    intro i _
    exact (hl i).comp (((past_meas i).prodMk (measurable_pi_apply i).fst).prodMk (measurable_pi_apply i).snd)
  simp_rw [he]
  rw [lintegral_const_mul _ (hM _),lintegral_const_mul _ (hM _)]
  apply mul_le_mul_right
  have hq (k : ℕ) : (∫⁻ w in past n ⁻¹' S, ENNReal.ofReal (M k w) ∂interLaw P A x) =
      ENNReal.ofReal (∫ w in past n ⁻¹' S, M k w ∂interLaw P A x) :=
    (ofReal_integral_eq_lintegral_ofReal (H k).1.integrableOn
      (Eventually.of_forall fun w => (Real.exp_pos _).le)).symm
  rw [hq,hq]
  exact ENNReal.ofReal_le_ofReal ((H n).2 S hS)

end

theorem solution {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Process X R Y) (A : RequestStrategy R Y) (x x' : X) (c : Charge R Y)
    (γ β : ℝ) (hg : 0 < γ) (hb : 0 < β) (hb' : β < 1)
    (hs : ∀ n h,
      let U := (P.rule n h).law x
      let V := (P.rule n h).law x'
      U ≪ V ∧ V ≪ U ∧ ∀ r : ℝ, 0 < r →
        (∫⁻ y, (U.rnDeriv V y)^r *
          ENNReal.ofReal (Real.exp (-(r*(r+1)*c.val n h y))) ∂U) ≤ 1) :
    (∀ m, front P A m x ≪ front P A m x') ∧
      interLaw P A x (crossing P A x x' c γ β) ≤ ENNReal.ofReal β := by
  classical
  have ha : ∀ n h, (P.rule n h).law x ≪ (P.rule n h).law x' := fun n h => (hs n h).1
  refine ⟨fun m => (frn P A x x' ha m).1,?_⟩
  let μ := interLaw P A x
  have : IsProbabilityMeasure μ := by unfold μ interLaw; infer_instance
  let M := account P x x' γ c
  let C := ENNReal.ofReal (gmass γ / β)
  let G := ENNReal.ofReal (gmass γ)
  let safe (i : ℕ) := {h : Hist R Y (i+1) |
      cost (loss P x x') (i+1) h < cost c.val (i+1) h + mix (2*cost c.val (i+1) h) γ β}
  have ms (i : ℕ) : MeasurableSet (safe i) := by
    have hh := cost_meas _ c.meas (i+1)
    refine measurableSet_lt (cost_meas _ (lm P x x') _) (hh.add ?_)
    unfold mix
    fun_prop
  let E (n : ℕ) := {w : Path R Y | ∀ i, i < n → past (i+1) w ∈ safe i}
  have me (n : ℕ) : MeasurableSet (E n) := by
    simp only [E,Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => MeasurableSet.iInter fun _ => (past_meas (i+1)) (ms i))
  have we (n : ℕ) : E (n+1) ⊆ E n := fun _ hw i hi => hw i (Nat.lt_succ_of_lt hi)
  have step (n : ℕ) : (∫⁻ w in E n, M (n+1) w ∂μ) ≤ ∫⁻ w in E n, M n w ∂μ := by
    let S := {h : Hist R Y n | ∀ i, ∀ hi : i < n,
      (fun j : Fin (i+1) => h (j.castLE hi)) ∈ safe i}
    have hS : MeasurableSet S := by
      simp only [S,Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
        (measurable_pi_lambda _ (fun j => measurable_pi_apply (j.castLE hi))) (ms i)
    exact acct_step P A x x' γ c hs n S hS
  have cap (n : ℕ) : C * μ (E n)ᶜ + (∫⁻ w in E n, M n w ∂μ) ≤ G := by
    induction n with
    | zero =>
      have h0 (w : Path R Y) : M 0 w = G := by
        simp only [M,account,cost,Finset.univ_eq_empty,Finset.sum_empty,bet,mul_zero,
          sub_zero,ex_zero,mul_one]
        exact gint γ hg
      simp [show E 0 = Set.univ by simp [E], h0]
    | succ n ih =>
      let H := E n \ E (n+1)
      have hhit : C * μ H ≤ ∫⁻ w in H, M (n+1) w ∂μ := by
        rw [← setLIntegral_const]
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem ((me n).diff (me (n+1)))] with w hw
        apply g_price _ _ _ _ hg hb hb'
        · exact Finset.sum_nonneg fun i _ => c.pos _ _ _
        · by_contra! hu
          apply hw.2
          intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
          · exact hw.1 i h
          · exact hu
      have hm : μ (E (n+1))ᶜ ≤ μ (E n)ᶜ + μ H :=
        (measure_mono (show (E (n+1))ᶜ ⊆ (E n)ᶜ ∪ H by unfold H; grind)).trans (measure_union_le _ _)
      refine le_trans (add_le_add_left (mul_le_mul_right hm C) _) ?_
      rw [mul_add,add_assoc]
      refine le_trans (add_le_add_right (le_trans (add_le_add_left hhit _) ?_) _) ih
      rw [← lintegral_union (me (n+1)) Set.disjoint_sdiff_left,
        show H ∪ E (n+1) = E n from Set.sdiff_union_of_subset (we n)]
      exact step n
  have hC : C * ENNReal.ofReal β = G := by
    unfold C G gmass
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hb.ne']
  have hu : μ (⋃ n, (E n)ᶜ) ≤ ENNReal.ofReal β := by
    rw [measure_iUnion_eq_iSup_accumulate]
    apply iSup_le
    intro n
    have hne : C ≠ 0 := by unfold C gmass; positivity
    refine le_trans (measure_mono (t := (E n)ᶜ) ?_) ?_
    · rintro w hw
      obtain ⟨i,hi,hiw⟩ := Set.mem_accumulate.mp hw
      exact fun hn => hiw (fun j hj => hn j (hj.trans_le hi))
    · apply (ENNReal.mul_le_mul_iff_right hne ENNReal.ofReal_ne_top).mp
      rw [hC]
      exact le_trans le_self_add (cap n)
  refine le_trans (measure_mono_ae ?_) hu
  filter_upwards [ae_all_iff.mpr (clip_est P A x x' ha)] with w hw
  rintro ⟨n,hn⟩
  refine Set.mem_iUnion.mpr ⟨n+1,fun hh => ?_⟩
  have hp : paid c (n+1) w = cost c.val (n+1) (past (n+1) w) :=
    (Fin.sum_univ_eq_sum_range (fun i => c.val i (context i w) (w i).2) (n+1)).symm
  have h := (hw n).trans hn
  rw [hp] at h
  exact (not_le.mpr (hh n n.lt_succ_self)) (neg_le_neg_iff.mp
    (Real.exp_le_exp.mp ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h)))

