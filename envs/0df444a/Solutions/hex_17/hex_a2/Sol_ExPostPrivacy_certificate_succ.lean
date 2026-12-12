-- Prove2me | solution 1 for ExPostPrivacy.certificate_succ
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:20:33.152897+00:00
-- url     : https://prove2.me/submissions/a4f20b57-290b-414e-8d0f-766212b63908

import Definitions.hex_e9.hex_87.Def_ExPostPrivacy_Filters
open MeasureTheory ProbabilityTheory PrivInfoHier.Main ExPostPrivacy
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section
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

private theorem bill_pack (c : Charge R Y) (m : ℕ) (p : (Hist R Y m × R) × Y) :
    bill c (m+1) (pack m p) = bill c m p.1.1 + c.val m p.1 p.2 := by
  unfold bill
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
    exact congrArg (fun h => c.val m (h,p.1.2) p.2) he

private theorem bill_meas (c : Charge R Y) (m : ℕ) : Measurable (bill c m) := by
  apply Finset.measurable_fun_sum
  intro i _
  apply (c.meas i.val).comp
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

private theorem cert_fail (e : H → ℝ) (c : H × Y → ℝ)
    (he : Measurable e) (hc : Measurable c)
    (D d : ℝ) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (hp : M {h | fails M N e h} ≤ ENNReal.ofReal D)
    (hs : ∀ h, K h {y | fails (K h) (L h) (fun z => c (h,z)) y} ≤ ENNReal.ofReal d) :
    (M ⊗ₘ K) {p | fails (M ⊗ₘ K) (N ⊗ₘ L) (fun z => e z.1 + c z) p} ≤
       ENNReal.ofReal (D+d) := by
  let E := {h | fails M N e h}
  let F := {p : H × Y | L.rnDeriv K p.1 p.2 < ENNReal.ofReal (Real.exp (-c p))}
  have hE : MeasurableSet E := measurableSet_lt (Measure.measurable_rnDeriv _ _)
    he.neg.exp.ennreal_ofReal
  have hF : MeasurableSet F := measurableSet_lt (Kernel.measurable_rnDeriv _ _)
    hc.neg.exp.ennreal_ofReal
  have hb : (M ⊗ₘ K) (E ×ˢ Set.univ) ≤ ENNReal.ofReal D := by
    rw [Measure.compProd_apply_prod hE MeasurableSet.univ]
    simpa using hp
  have ha : (M ⊗ₘ K) F ≤ ENNReal.ofReal d := by
    rw [Measure.compProd_apply hF]
    refine le_trans ?_ (show (∫⁻ _h, ENNReal.ofReal d ∂M) ≤ ENNReal.ofReal d by simp)
    apply lintegral_mono
    intro h
    refine le_trans (measure_mono_ae ?_) (hs h)
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := L) (η := K) (a := h)] with y hy
    change L.rnDeriv K h y < _ → (L h).rnDeriv (K h) y < _
    rw [hy]
    exact id
  rw [ENNReal.ofReal_add hD hd]
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add hb ha))
  filter_upwards [cert_rn M N K L] with p hr
  intro h
  by_cases h1 : p.1 ∈ E
  · exact Or.inl ⟨h1,Set.mem_univ _⟩
  right
  by_contra h2
  have h1' : ENNReal.ofReal (Real.exp (-e p.1)) ≤ N.rnDeriv M p.1 := le_of_not_gt h1
  have h2' : ENNReal.ofReal (Real.exp (-c p)) ≤ L.rnDeriv K p.1 p.2 := le_of_not_gt h2
  apply not_lt.mpr _ h
  change ENNReal.ofReal (Real.exp (-(e p.1 + c p))) ≤ _
  rw [neg_add,Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact (mul_le_mul' h1' h2').trans hr

end

theorem solution {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (c : Charge R Y)
    (m : ℕ) (D d : ℝ) (hd : 0 ≤ d)
    (hprev : Certified adj (front P A m) (bill c m) D)
    (hstep : ∀ h, Certified adj (P.rule m h).law (c.val m h) d) :
    Certified adj (front P A (m+1)) (bill c (m+1)) (D + d) := by
  have hf (x : X) : IsProbabilityMeasure (front P A (m+1) x) := by
    have : IsProbabilityMeasure (interLaw P A x) := by unfold interLaw; infer_instance
    exact Measure.isProbabilityMeasure_map (past_meas _).aemeasurable
  have hD := hprev.2.2.2.1
  refine ⟨hf, bill_meas c _, fun _ => Finset.sum_nonneg (fun i _ => c.pos _ _ _),
    add_nonneg hD hd, ?_⟩
  intro x y hxy
  let M := front P A m x
  let N := front P A m y
  let K := A.kernel m
  have hM : IsProbabilityMeasure M := hprev.1 x
  have hN : IsProbabilityMeasure N := hprev.1 y
  have hK : IsMarkovKernel K := A.isMarkov m
  have hr : (M ⊗ₘ K) {h | fails (M ⊗ₘ K) (N ⊗ₘ K) (fun p => bill c m p.1) h} ≤
      ENNReal.ofReal D := by
    have ha := cert_fail M N K K (bill c m) (fun _ => 0)
      hprev.2.1 measurable_const D 0 hD le_rfl (hprev.2.2.2.2 x y hxy) (by
        intro h
        rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero]
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [Measure.rnDeriv_self (K h)] with z hz
        simp [fails,hz])
    simpa only [add_zero] using ha
  let U := M ⊗ₘ K ⊗ₘ mechKernel P x m
  let V := N ⊗ₘ K ⊗ₘ mechKernel P y m
  have hfail := cert_fail (M ⊗ₘ K) (N ⊗ₘ K) (mechKernel P x m) (mechKernel P y m)
    (fun p => bill c m p.1) (Function.uncurry (c.val m))
    (hprev.2.1.comp measurable_fst) (c.meas m) D d hD hd hr
    (fun h => (hstep h).2.2.2.2 x y hxy)
  rw [front_eq P A x, front_eq P A y]
  change (U.map (pack m)) {p | fails (U.map (pack m)) (V.map (pack m)) (bill c (m+1)) p} ≤ _
  have hset : MeasurableSet {p | fails (U.map (pack m)) (V.map (pack m)) (bill c (m+1)) p} :=
    measurableSet_lt (Measure.measurable_rnDeriv _ _) (bill_meas c _).neg.exp.ennreal_ofReal
  rw [Measure.map_apply (pack_meas m) hset]
  refine le_trans (measure_mono_ae ?_) hfail
  filter_upwards [(pack_embed m).rnDeriv_map V U] with p hp
  change (V.map (pack m)).rnDeriv (U.map (pack m)) (pack m p) = V.rnDeriv U p at hp
  intro hw
  change (V.map (pack m)).rnDeriv (U.map (pack m)) (pack m p) <
    ENNReal.ofReal (Real.exp (-bill c (m+1) (pack m p))) at hw
  rw [hp,bill_pack] at hw
  exact hw
