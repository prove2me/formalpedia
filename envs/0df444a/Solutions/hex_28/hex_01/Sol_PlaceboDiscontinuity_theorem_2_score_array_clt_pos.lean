-- Prove2me | solution 1 for PlaceboDiscontinuity.theorem_2_score_array_clt_pos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:03:57.530696+00:00
-- url     : https://prove2.me/submissions/5fb32531-2a42-4a28-afd2-d9f767322dfd

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics
import Theorems.hex_b9.hex_e9.Thm_TriangularCLT_lyapunov_clt_iid_rows
import Theorems.hex_b1.hex_8e.Thm_PlaceboDiscontinuity_lemma_F_11

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology Set Matrix PlaceboDiscontinuity

noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {O : Design q} {P : Measure Ω}
    {X : ℕ → Ω → Obs q} {K : ℝ → ℝ} {ε c : ℝ}

private theorem lawD_prob (O : Design q) : IsProbabilityMeasure O.lawD := by
  constructor
  rw [Design.lawD, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact O.fD_total

private theorem bandwidth (hc : 0 < c) :
    Tendsto (bwSeq c) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [mul_zero, Function.comp_def] using!
      ((tendsto_rpow_neg_atTop (show 0 < (1 / 5 : ℝ) by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul c
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change 0 < c * (n : ℝ) ^ (-(1/5 : ℝ))
    positivity

private abbrev Mark (q : ℕ) := ℝ × Vec q × Vec q × ℝ

private theorem sideBase (s : Side) : sideFilter s = 𝓝[halfLine s] (0:ℝ) := by cases s <;> rfl

private theorem sideMeas (s : Side) : MeasurableSet (halfLine s) := by
  cases s; exact measurableSet_Ioi; exact measurableSet_Iio

private theorem sideScale (s : Side) {u h : ℝ} (hh : 0 < h) :
    h*u ∈ halfLine s ↔ u ∈ halfLine s := by
  cases s
  · exact mul_pos_iff_of_pos_left hh
  · change h * u < 0 ↔ u < 0
    exact ⟨fun hu => lt_of_not_ge fun h' => hu.not_ge (mul_nonneg hh.le h'), mul_neg_of_pos_of_neg hh⟩

private theorem oneSide {s : Side} {A : ℝ → ℝ} (hl : HasSideLim s A) :
    Tendsto A (sideFilter s) (𝓝 (sideLim s A)) := by
  have : (sideFilter s).NeBot := by cases s <;> unfold sideFilter <;> infer_instance
  obtain ⟨L,h⟩ := hl
  rw [sideLim,h.limUnder_eq]; exact h

private theorem nearSide {s : Side} (he : 0 < ε) : ∀ᶠ t in sideFilter s, t ∈ sideInt s ε := by
  cases s
  · exact Ioo_mem_nhdsGT he
  · exact Ioo_mem_nhdsLT (neg_lt_zero.mpr he)

private theorem sideSupport {s : Side} {p : ℝ → Prop} (hp : ∀ᶠ t in sideFilter s, p t)
    (hc : 0 < c) (R : ℝ) : ∀ᶠ n in atTop, ∀ u ∈ halfLine s, |u| ≤ R → p (bwSeq c n * u) := by
  rw [sideBase] at hp
  obtain ⟨S,hS,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
  obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp hS
  have hh := bandwidth hc
  have hs := (show Tendsto (fun n => bwSeq c n * R) atTop (𝓝 0) by
    simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const R).eventually (gt_mem_nhds hr)
  filter_upwards [hs,hh.eventually self_mem_nhdsWithin] with n hn hh' u hu hR
  change 0 < bwSeq c n at hh'
  apply hsub
  refine ⟨hrS ?_,(sideScale s hh').mpr hu⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos hh']
  exact (mul_le_mul_of_nonneg_left hR hh'.le).trans_lt hn

private theorem kernelShape (hk : Assumption8 K) {ξ : ℝ} (hξ : 0 < ξ) (i : Coord q) :
    Measurable (coordKernel K ξ i) ∧ ∃ R C : ℝ,
      (∀ u, R < |u| → coordKernel K ξ i u = 0) ∧ (∀ u, |coordKernel K ξ i u| ≤ C) := by
  obtain ⟨C,hC⟩ := hk.2.2.1
  obtain ⟨R,hR⟩ := hk.2.2.2.2.1
  have hK := hk.2.2.2.2.2
  let b := if i.isB then ξ else 1
  have hb : 0 < b := by unfold b; split <;> positivity
  have h : coordKernel K ξ i = fun u => K (b*u) * (b*u)^i.pow := by
    ext u; unfold coordKernel b; split <;> simp
  rw [h]
  refine ⟨by fun_prop, R/b, |C| * |R|^i.pow, ?_, ?_⟩
  · intro u hu
    change K (b*u) * (b*u)^i.pow = 0
    rw [hR (b*u) (by rw [abs_mul,abs_of_pos hb,mul_comm]; exact (div_lt_iff₀ hb).mp hu),zero_mul]
  · intro u
    change |K (b*u) * (b*u)^i.pow| ≤ _
    by_cases hr : R < |b*u|
    · rw [hR _ hr,zero_mul,abs_zero]; positivity
    rw [abs_mul,abs_pow,abs_of_nonneg (hk.1 _)]
    exact mul_le_mul ((hC _).trans (le_abs_self _))
      (pow_le_pow_left₀ (abs_nonneg _) ((le_of_not_gt hr).trans (le_abs_self _)) _)
      (by positivity) (by positivity)

private def scoreResidual (O : Design q) (g : ℝ → ℝ) (γ : Vec q) (i : Coord q) (t : ℝ) (y : Mark q) : ℝ :=
  (match i.wRes with | none => Design.epsY g γ t y | some j => O.epsW j t y) *
  (match i.zIdx with | none => 1 | some j => y.2.2.1 j)

private def valid (i : Coord q) := i.wRes = none ∨ i.zIdx = none

private theorem cm (O : Design q) (g : ℝ → ℝ) (γ : Vec q) (i j : Coord q) (t : ℝ) :
    O.coordMoment g γ i j t = O.condE (fun y => scoreResidual O g γ i t y * scoreResidual O g γ j t y) (O.dstar+t) := by
  unfold Design.coordMoment scoreResidual; congr 1; ext y
  exact (show ∀ a b c d : ℝ, a*b*c*d = a*c*(b*d) by intros; ring) _ _ _ _

private theorem residualSq {g : Side → ℝ → ℝ} {γ : Side → Vec q} (h7 : O.Assumption7 ε g γ)
    (s : Side) (i : Coord q) (hv : valid i) (t : ℝ) (ht : t ∈ sideInt s ε) :
    Integrable (fun y => scoreResidual O (g s) (γ s) i t y ^ 2) (O.obs (O.dstar+t)) := by
  obtain ⟨ζ,hζ,M,hM⟩ := h7.2.2.2
  unfold scoreResidual
  cases hw : i.wRes with
  | none =>
    cases hz : i.zIdx with
    | none =>
      simp only [mul_one]
      obtain ⟨a,ha,hb⟩ := (h7.2.1 s).1.2
      by_contra hn
      have h := hb _ ht
      rw [Design.sigma2Y,Design.condE,integral_undef hn] at h
      exact ha.not_ge h
    | some j =>
      have hm : Measurable (fun y : Mark q => y.2.2.1 j * Design.epsY (g s) (γ s) t y) := by
        unfold Design.epsY dotProduct; fun_prop
      have h := integrable_norm_rpow_of_le hm.aestronglyMeasurable
        (show 0 ≤ (2:ℝ) by norm_num) (show 0 ≤ 2+ζ by positivity) (by linarith)
        (by simpa only [Real.norm_eq_abs] using! (hM s t ht j).2.2.1 : Integrable _ (O.obs (O.dstar+t)))
      simpa only [Real.norm_eq_abs,Real.rpow_two,sq_abs,mul_comm] using h
  | some j =>
    have hz : i.zIdx = none := hv.resolve_left (by simp [hw])
    rw [hz]
    simp only [mul_one]
    obtain ⟨a,ha,hb⟩ := ((h7.2.1 s).2.1 j).2
    by_contra hn
    have h := hb _ ht
    rw [Design.sigma2W,Design.condE,integral_undef hn] at h
    exact ha.not_ge h

private theorem residualMeas (O : Design q) {g : ℝ → ℝ} (hm : Measurable g) (γ : Vec q) (i : Coord q) :
    Measurable (fun o : Obs q => scoreResidual O g γ i (o.1-O.dstar) o.2) := by
  have hμ (j : Fin q) : Measurable (O.muW j) := by
    have hw : Measurable (fun y : Mark q => y.2.1 j) := by fun_prop
    exact (hw.stronglyMeasurable.integral_kernel (κ := O.obs)).measurable.comp
      (measurable_const.add measurable_id)
  unfold scoreResidual
  cases i.wRes <;> cases i.zIdx <;> simp only [Design.epsY,Design.epsW,dotProduct] <;> fun_prop

private theorem localVersion {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    {M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha} {Zε : Set (Vec q)} {ch cb : ℝ}
    {g : Side → ℝ → ℝ} {γ : Side → Vec q}
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ) (s : Side) :
    ∃ G : ℝ → ℝ, Measurable G ∧ ∀ᶠ t in sideFilter s, G t = g s t := by
  obtain ⟨hp,hm,hp',hm',heq⟩ := hc.a5
  let h := match s with | .plus => hp | .minus => hm
  have hh : Measurable (fun x : ℝ × Vec q => h x.1 x.2) := by
    cases s; exact hp'.1; exact hm'.1
  let F := fun p : Obs q => h (p.1-O.dstar) p.2.2.1 - p.2.2.1 ⬝ᵥ γ s
  have hf : Measurable F := by
    unfold F dotProduct
    exact (hh.comp (show Measurable (fun p : Obs q => (p.1-O.dstar,p.2.2.1)) by fun_prop)).sub (by fun_prop)
  refine ⟨fun t => ∫ y, F (O.dstar+t,y) ∂O.obs (O.dstar+t),
    (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := O.obs)).measurable.comp
      (measurable_const.add measurable_id), ?_⟩
  filter_upwards [nearSide hc.eps_pos] with t ht
  let d := O.dstar+t
  have hd : d-M.dstar = t := by unfold d; rw [hc.gen.1,add_sub_cancel_left]
  have hh' : ∀ᵐ w ∂M.lawW_D d, h t w = g s t + w ⬝ᵥ γ s := by
    cases s with
    | plus =>
      have hi : d ∈ Dplus M.dstar ε := by
        change t ∈ Ioo 0 ε at ht; exact ⟨sub_pos.mp (hd.symm ▸ ht.1), by linarith [ht.2]⟩
      simpa only [hd] using! heq.1 d hi
    | minus =>
      have hi : d ∈ Dminus M.dstar ε := by
        change t ∈ Ioo (-ε) 0 at ht; constructor <;> linarith [ht.1,ht.2]
      simpa only [hd] using! heq.2 d hi
  have hmap : (O.obs d).map (fun y => y.2.1) = M.lawW_D d := by
    let J := fun p : 𝒰 × Vec q × Hy × Hw × Ha =>
      (M.Yof d p.2.1 p.1 p.2.2, M.Wof d p.2.1 p.1 p.2.2, p.2.1, M.Aof d p.2.1 p.1 p.2.2)
    have hj : AEMeasurable J (M.lawD d) := AEMeasurable.of_map_ne_zero (by
      rw [show (M.lawD d).map J = O.obs d from (hc.gen.2 d).symm]
      exact IsProbabilityMeasure.ne_zero _)
    rw [hc.gen.2 d, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hj]; rfl
  rw [← hmap] at hh'
  have ht' := ae_of_ae_map (show AEMeasurable (fun y : Mark q => y.2.1) (O.obs d) by fun_prop) hh'
  calc
    _ = ∫ _ : Mark q, g s t ∂O.obs d := by
      apply integral_congr_ae
      filter_upwards [ht'] with y hy
      simp only [F,add_sub_cancel_left,hy,add_sub_cancel_right]
    _ = _ := by simp


private theorem inD {s : Side} {t : ℝ} (h : t ∈ sideInt s ε) (d : ℝ) :
    d+t ∈ Dnbhd d ε := by
  cases s with
  | plus => exact Or.inr ⟨lt_add_of_pos_right _ h.1,add_lt_add_right h.2 _⟩
  | minus => exact Or.inl ⟨by rw [sub_eq_add_neg]; exact add_lt_add_right h.1 _, add_lt_of_neg_right _ h.2⟩

section Structural
variable {𝒰 Hy Hw Ha : Type*} [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw]
    [MeasurableSpace Ha] {M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha} {Zε : Set (Vec q)}

private theorem keep {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ] :
    μ.bind (fun a => (κ a).map (Prod.mk a)) = μ ⊗ₘ κ := by
  have hm : Measurable (fun a => (κ a).map (Prod.mk a)) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.map_apply measurable_prodMk_left hs]
    exact Kernel.measurable_kernel_prodMk_left hs
  ext s hs
  rw [Measure.bind_apply hs hm.aemeasurable, Measure.compProd_apply hs]
  simp only [Measure.map_apply measurable_prodMk_left hs]

private def nz (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) (u : 𝒰) :=
  M.noise.comap (fun z => (d,z,u)) (by fun_prop)

private instance (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) (u : 𝒰) : IsMarkovKernel (nz M d u) := by
  unfold nz; infer_instance

private theorem duLaw (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) (u : 𝒰) :
    M.lawDU d u = M.zGivenDU (d,u) ⊗ₘ nz M d u := keep (M.zGivenDU (d,u)) (nz M d u)

private instance (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) (u : 𝒰) :
    IsProbabilityMeasure (M.lawDU d u) := by rw [duLaw]; infer_instance

private def du (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) :=
  (M.zGivenDU.comap (fun u => (d,u)) (by fun_prop)) ⊗ₖ
    (M.noise.comap (fun p : 𝒰 × Vec q => (d,p.2,p.1)) (by fun_prop))

private instance (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) : IsMarkovKernel (du M d) := by
  unfold du; infer_instance

private theorem duApply (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) (u : 𝒰) :
    du M d u = M.lawDU d u := by
  rw [duLaw]
  ext s hs
  rw [du,Kernel.compProd_apply hs,Measure.compProd_apply hs]; rfl

private theorem dLaw (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) :
    M.lawD d = M.lawU d ⊗ₘ du M d := by
  rw [← keep,Model.lawD]
  congr 1
  funext u
  have hk : (fun z => (M.noise (d,z,u)).map fun η => (u,z,η)) =
      fun z => ((nz M d u z).map (Prod.mk z)).map (Prod.mk u) := by
    funext z; rw [Measure.map_map measurable_prodMk_left measurable_prodMk_left]; rfl
  rw [hk,duApply,duLaw]
  have hm : Measurable (fun z => (nz M d u z).map (Prod.mk z)) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.map_apply measurable_prodMk_left hs]
    exact Kernel.measurable_kernel_prodMk_left hs
  ext s hs
  have hm' : Measurable (fun z => ((nz M d u z).map (Prod.mk z)).map (Prod.mk u)) :=
    (Measure.measurable_map (Prod.mk u) measurable_prodMk_left).comp hm
  rw [Measure.bind_apply hs hm'.aemeasurable,
    Measure.map_apply measurable_prodMk_left hs,Measure.compProd_apply (measurable_prodMk_left hs)]
  simp only [Measure.map_apply measurable_prodMk_left hs,Measure.map_apply measurable_prodMk_left (measurable_prodMk_left hs)]

private instance (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) : IsProbabilityMeasure (M.lawD d) := by
  rw [dLaw]; infer_instance

private def observe (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ)
    (p : 𝒰 × Vec q × Hy × Hw × Ha) : Mark q :=
  (M.Yof d p.2.1 p.1 p.2.2, M.Wof d p.2.1 p.1 p.2.2, p.2.1, M.Aof d p.2.1 p.1 p.2.2)

private theorem sharpValue (hs : M.IsSharp ε) (s : Side) (t : ℝ) (ht : t ∈ sideInt s ε) :
    ∀ z u η, M.A (M.dstar+t) z u η = (if s = Side.plus then 1 else 0) := by
  obtain ⟨a,ha⟩ := hs.1
  have he (d) : M.EA_D d = a d := by simp [Model.EA_D,Model.Aof,ha]
  intro z u η
  rw [ha,← he]
  cases s with
  | plus => exact (hs.2 t ht).2
  | minus =>
    change t ∈ Ioo (-ε) 0 at ht
    simpa using (hs.2 (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩).1

private theorem obsMeas (hs : M.IsSharp ε) (d : ℝ) : Measurable (observe M d) := by
  obtain ⟨a,ha⟩ := hs.1
  unfold observe Model.Yof Model.Wof Model.Aof
  simp only [ha]
  exact ((M.measurable_Y (a d) d).comp (show Measurable (fun p : 𝒰 × Vec q × Hy × Hw × Ha =>
    (p.2.1,p.1,p.2.2.1)) by fun_prop)).prodMk (((M.measurable_W (a d) d).comp
      (show Measurable (fun p : 𝒰 × Vec q × Hy × Hw × Ha => (p.2.1,p.1,p.2.2.2.1)) by fun_prop)).prodMk
        (measurable_snd.fst.prodMk measurable_const))

private theorem pushW (hg : Generates M O) (hs : M.IsSharp ε) (d : ℝ) :
    M.lawW_D d = (O.obs d).map (fun y => y.2.1) := by
  have he : O.obs d = (M.lawD d).map (observe M d) := hg.2 d
  rw [he,Measure.map_map (by fun_prop) (obsMeas hs d)]; rfl

private theorem intD {d : ℝ} {f : 𝒰 × Vec q × Hy × Hw × Ha → ℝ} (hi : Integrable f (M.lawD d)) :
    (∫ p, f p ∂M.lawD d) = ∫ u, ∫ y, f (u,y) ∂M.lawDU d u ∂M.lawU d := by
  rw [dLaw] at hi ⊢
  rw [Measure.integral_compProd hi]; simp only [duApply]

private theorem condSharp (hs : M.IsSharp ε) (hz : M.IsPlaceboSupport ε Zε)
    (h2 : M.Assumption2 ε Zε) (s : Side) (t : ℝ) (ht : t ∈ sideInt s ε)
    (h : Vec q → ℝ) (hm : Measurable h) {C : ℝ} (hb : ∀ w, |h w| ≤ C) (u : 𝒰) :
    let d := M.dstar+t
    let a := if s = Side.plus then (1:ℝ) else 0
    M.EY_DU d u = M.EYr_DU a d u ∧
    ∀ᵐ z ∂M.zGivenDU (d,u),
      (∫ η, M.Yof d z u η ∂M.noise (d,z,u)) = M.EY_DU d u ∧
      (∫ η, h (M.Wof d z u η) ∂M.noise (d,z,u)) = ∫ w, h w ∂M.lawW_DU d u := by
  let d := M.dstar+t
  let a := if s = Side.plus then (1:ℝ) else 0
  have ha : a ∈ ({0,1} : Set ℝ) := by unfold a; split <;> simp
  have hd := inD ht M.dstar
  have has := sharpValue hs _ _ ht
  have hz' : ∀ᵐ z ∂M.zGivenDU (d,u), z ∈ Zε := hz.2 _ hd u
  have hY (z) (h : z ∈ Zε) : M.Yof d z u =ᵐ[M.noise (d,z,u)] (fun η => M.Yr a d u η.1) := by
    unfold Model.Yof Model.Aof d; simp only [has]; exact h2.2.2.2.1 _ hd _ h _ a ha
  have hy : M.EY_DU d u = M.EYr_DU a d u := by
    apply integral_congr_ae
    rw [duLaw]
    apply Measure.ae_compProd_of_ae_ae
    · have hy' : Measurable (fun p : Vec q × Hy × Hw × Ha => M.Yof d p.1 u p.2) := by
        unfold Model.Yof Model.Aof d; simp only [has]
        exact (M.measurable_Y a d).comp (show Measurable (fun p : Vec q × Hy × Hw × Ha => (p.1,u,p.2.1)) by fun_prop)
      exact measurableSet_eq_fun hy' ((M.measurable_Yr a d).comp (show Measurable (fun p : Vec q × Hy × Hw × Ha => (u,p.2.1)) by fun_prop))
    · filter_upwards [hz'] with z h using hY z h
  refine ⟨hy, ?_⟩
  obtain ⟨ν,hν⟩ := h2.2.1
  obtain ⟨W,hW,hWe⟩ := h2.2.2.2.2.1
  have hmeas : Measurable (fun e => h (W u e)) := hm.comp (hW.comp measurable_prodMk_left)
  have hw (z) (hZ : z ∈ Zε) : (∫ η, h (M.Wof d z u η) ∂M.noise (d,z,u)) = ∫ e, h (W u e) ∂ν u := by
    rw [← hν d hd z hZ u,integral_map (by fun_prop) hmeas.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hWe d hd z hZ u a ha] with η hη
    unfold Model.Wof Model.Aof d; simp only [has]; exact congrArg h hη
  have hw' : (∫ w, h w ∂M.lawW_DU d u) = ∫ e, h (W u e) ∂ν u := by
    have hmw : Measurable (fun p : Vec q × Hy × Hw × Ha => M.Wof d p.1 u p.2) := by
      unfold Model.Wof Model.Aof d; simp only [has]
      exact (M.measurable_W a d).comp (show Measurable (fun p : Vec q × Hy × Hw × Ha => (p.1,u,p.2.2.1)) by fun_prop)
    have hi : Integrable (fun p : Vec q × Hy × Hw × Ha => h (M.Wof d p.1 u p.2)) (M.lawDU d u) :=
      (integrable_const C).mono' (hm.comp hmw).aestronglyMeasurable
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb _)
    rw [Model.lawW_DU,integral_map hmw.aemeasurable hm.aestronglyMeasurable]
    rw [duLaw] at hi ⊢
    rw [Measure.integral_compProd hi]
    apply Eq.trans _ (show (∫ _ : Vec q, (∫ e, h (W u e) ∂ν u) ∂M.zGivenDU (d,u)) = _ by simp)
    apply integral_congr_ae
    filter_upwards [hz'] with z hZ using hw z hZ
  filter_upwards [hz'] with z hZ
  refine ⟨?_, (hw z hZ).trans hw'.symm⟩
  rw [integral_congr_ae (hY z hZ),hy]
  have hj := h2.1 d hd z hZ u
  have hy' : Measurable (fun y : Hy × Ha => M.Yr a d u y.1) := (M.measurable_Yr a d).comp (show Measurable (fun y : Hy × Ha => (u,y.1)) by fun_prop)
  have heq := congrArg (fun μ => ∫ y : Hy × Ha, M.Yr a d u y.1 ∂μ) hj
  simp only [integral_map (by fun_prop : Measurable (fun η : Hy × Hw × Ha => (η.1,η.2.2))).aemeasurable
    hy'.aestronglyMeasurable, integral_map (by fun_prop : Measurable (fun p : Vec q × Hy × Hw × Ha =>
      (p.2.1,p.2.2.2))).aemeasurable hy'.aestronglyMeasurable] at heq
  exact heq

private theorem orth (hg : Generates M O) (hs : M.IsSharp ε) (hz : M.IsPlaceboSupport ε Zε)
    (h2 : M.Assumption2 ε Zε) (s : Side) (t : ℝ) (ht : t ∈ sideInt s ε)
    (h : Vec q → ℝ) (hm : Measurable h) {C : ℝ} (hb : ∀ w, |h w| ≤ C)
    (hbri : ∀ᵐ u ∂M.lawU (M.dstar+t), M.EY_DU (M.dstar+t) u = ∫ w, h w ∂M.lawW_DU (M.dstar+t) u)
    (a : ℝ) (v : Vec q) (he : ∀ᵐ w ∂M.lawW_D (M.dstar+t), h w = a + w ⬝ᵥ v)
    (r : Vec q → ℝ) (hr : Measurable r)
    (hi : Integrable (fun y : Mark q => (y.1 - (a + y.2.1 ⬝ᵥ v)) * r y.2.2.1) (O.obs (M.dstar+t))) :
    O.condE (fun y => (y.1 - (a + y.2.1 ⬝ᵥ v)) * r y.2.2.1) (M.dstar+t) = 0 := by
  let d := M.dstar+t
  let F := fun y : Mark q => (y.1 - h y.2.1) * r y.2.2.1
  have hf : Measurable F := by unfold F; fun_prop
  rw [pushW hg hs] at he
  have he' := ae_of_ae_map (show AEMeasurable (fun y : Mark q => y.2.1) (O.obs d) by fun_prop) he
  have heq : (fun y : Mark q => (y.1 - (a + y.2.1 ⬝ᵥ v)) * r y.2.2.1) =ᵐ[O.obs d] F := by
    filter_upwards [he'] with y hy; simp only [F,hy]
  have hi' : Integrable F (O.obs d) := hi.congr heq
  unfold Design.condE
  have hgen : O.obs d = (M.lawD d).map (observe M d) := hg.2 d
  rw [integral_congr_ae heq,hgen,integral_map (obsMeas hs d).aemeasurable hf.aestronglyMeasurable]
  rw [hgen] at hi'
  have hif : Integrable (fun p => F (observe M d p)) (M.lawD d) := hi'.comp_measurable (obsMeas hs d)
  rw [intD (M := M) hif]
  rw [dLaw] at hif
  have hiau := ((Measure.integrable_compProd_iff hif.aestronglyMeasurable).mp hif).1
  suffices h0 : ∀ᵐ u ∂M.lawU d, (∫ p, F (observe M d (u,p)) ∂M.lawDU d u) = 0 by
    exact (integral_congr_ae h0).trans (integral_zero _ _)
  filter_upwards [hbri,hiau] with u hbridge hu
  change Integrable (fun p => F (observe M d (u,p))) (du M d u) at hu
  rw [duApply,duLaw] at hu
  rw [duLaw,Measure.integral_compProd hu]
  have hiaz := ((Measure.integrable_compProd_iff hu.aestronglyMeasurable).mp hu).1
  have hu' := (condSharp hs hz h2 s t ht h hm hb u).2
  refine Eq.trans ?_ (show (∫ _ : Vec q, (0:ℝ) ∂M.zGivenDU (d,u)) = 0 by simp)
  apply integral_congr_ae
  filter_upwards [hu',hiaz] with z hz' hzint
  change (∫ η, (M.Yof d z u η - h (M.Wof d z u η)) * r z ∂M.noise (d,z,u)) = 0
  by_cases hrz : r z = 0
  · simp [hrz]
  have hmW : Measurable (M.Wof d z u) := by
    unfold Model.Wof Model.Aof d; simp only [sharpValue hs s t ht]
    exact (M.measurable_W (if s = Side.plus then 1 else 0) d).comp
      (show Measurable (fun η : Hy × Hw × Ha => (z,u,η.2.1)) by fun_prop)
  have hwi : Integrable (fun η => h (M.Wof d z u η)) (M.noise (d,z,u)) :=
    (integrable_const C).mono' (hm.comp hmW).aestronglyMeasurable
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hb _)
  have hyi : Integrable (M.Yof d z u) (M.noise (d,z,u)) := by
    change Integrable (fun η => (M.Yof d z u η - h (M.Wof d z u η)) * r z) (M.noise (d,z,u)) at hzint
    refine ((hzint.mul_const (r z)⁻¹).add hwi).congr (Eventually.of_forall fun η => ?_)
    simp [mul_inv_cancel_right₀ hrz]
  rw [integral_mul_const,integral_sub hyi hwi,hz'.1,hz'.2,hbridge,sub_self,zero_mul]

end Structural

/-! ## New material for the score-array CLT -/

private theorem scRep (O : Design q) (K : ℝ → ℝ) (ch cb : ℝ) (hch : ch ≠ 0) (hcb : cb ≠ 0) (n : ℕ) (hn : 0 < n)
    (s : Side) (k : Coord q) (G : ℝ → ℝ) (γs : Vec q) (o : Obs q) :
    (tuningAt K O.dstar ch cb n).scoreCoord s k (O.residY G γs) O.residW o =
      (tuningAt K O.dstar ch cb n).sideInd s o.1 *
        coordKernel K (ch / cb) k ((o.1 - O.dstar) / bwSeq ch n) *
        scoreResidual O G γs k (o.1 - O.dstar) o.2 := by
  have hn'' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hrat : (o.1-O.dstar)/bwSeq cb n = (ch / cb) * ((o.1-O.dstar)/bwSeq ch n) := by
    unfold bwSeq
    have : (n:ℝ) ^ (-(1/5:ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn'' _).ne'
    field_simp
  have hw (a : Fin q) : O.residW a o = O.epsW a (o.1-O.dstar) o.2 := rfl
  have hy : O.residY G γs o = Design.epsY G γs (o.1-O.dstar) o.2 := rfl
  simp only [Tuning.scoreCoord, Obs.D, tuningAt, coordKernel, scoreResidual, hw, hy, Obs.Z]
  cases k.isB <;> simp only [Bool.false_eq_true, if_false, if_true, hrat] <;>
    exact (show ∀ a b c d e : ℝ, a*b*c*d*e = a*(b*c)*(e*d) by intros; ring) _ _ _ _ _

/-- A measurable modification of `g s` that agrees with it at `0` and near the cutoff on side `s`. -/
private theorem gTilde {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    {M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha} {Zε : Set (Vec q)} {ch cb : ℝ}
    {g : Side → ℝ → ℝ} {γ : Side → Vec q}
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ) (s : Side) :
    ∃ G : ℝ → ℝ, Measurable G ∧ ∃ δ > 0, ∀ t, (t = 0 ∨ (t ∈ halfLine s ∧ |t| < δ)) → G t = g s t := by
  obtain ⟨G, hG, hev⟩ := localVersion hc s
  rw [sideBase] at hev
  obtain ⟨S, hS, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨fun t => if t = 0 then g s 0 else G t, ?_, r, hr, ?_⟩
  · exact Measurable.piecewise (measurableSet_singleton 0) measurable_const hG
  · rintro t (rfl | ⟨ht, htr⟩)
    · simp
    · have hne : t ≠ 0 := by cases s <;> simp only [halfLine, mem_Ioi, mem_Iio] at ht <;> [exact ht.ne'; exact ht.ne]
      simp only [hne, if_false]
      exact hsub ⟨hrS (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact htr), ht⟩

private theorem kernelBound (O : Design q) (s : Side) (hc : 0 < c)
    (hl : O.MeanLimits) (H : ℝ → ℝ) (hm : Measurable H) (R C : ℝ)
    (hr : ∀ u, R < |u| → H u = 0) (hb : ∀ u, |H u| ≤ C)
    (F : Obs q → ℝ) (hF : Measurable F) (D : ℝ)
    (hi : ∀ᶠ t in sideFilter s, Integrable (fun y => F (O.dstar+t,y)) (O.obs (O.dstar+t)) ∧
      (∫ y, |F (O.dstar+t,y)| ∂O.obs (O.dstar+t)) ≤ D)
 :
    ∃ B : ℝ, ∀ᶠ n in atTop, Integrable (fun o : Obs q =>
      (halfLine s).indicator H ((o.1-O.dstar)/bwSeq c n) * F o) O.law ∧
      (bwSeq c n)⁻¹ * ∫ o : Obs q, (halfLine s).indicator H ((o.1-O.dstar)/bwSeq c n) * F o ∂O.law ≤ B := by
  let := lawD_prob O
  let A := fun d => ∫ y, F (d,y) ∂O.obs d
  have hA : Measurable A := hF.stronglyMeasurable.integral_kernel_prod_right'.measurable
  let W := fun n d => (halfLine s).indicator H ((d-O.dstar)/bwSeq c n)
  have hw (n d) : |W n d| ≤ C := by
    have h := (abs_nonneg _).trans (hb 0)
    unfold W
    by_cases hu : (d-O.dstar)/bwSeq c n ∈ halfLine s
    · rw [indicator_of_mem hu]; exact hb _
    · rw [indicator_of_notMem hu,abs_zero]; exact h
  have hh := bandwidth hc
  have hp : ∀ᶠ n in atTop, 0 < bwSeq c n := hh.eventually self_mem_nhdsWithin
  have hi' : ∀ᶠ n in atTop, Integrable (fun o : Obs q => W n o.1 * F o) O.law := by
    filter_upwards [sideSupport hi hc R,hp] with n hn hp'
    have hmeas : Measurable (fun o : Obs q => W n o.1 * F o) :=
      ((hm.indicator (sideMeas s)).comp (by fun_prop)).mul hF
    have hloc (d : ℝ) (hd : W n d ≠ 0) : Integrable (fun y => F (d,y)) (O.obs d) ∧
        (∫ y, |F (d,y)| ∂O.obs d) ≤ D := by
      let u := (d-O.dstar)/bwSeq c n
      have hu : u ∈ halfLine s := by
        by_contra h; exact hd (indicator_of_notMem h _)
      have hR : |u| ≤ R := by
        by_contra! h; exact hd ((indicator_of_mem hu _).trans (hr _ h))
      have h := hn u hu hR
      rw [show O.dstar + bwSeq c n * u = d by unfold u; rw [mul_div_cancel₀ _ hp'.ne']; ring] at h
      exact h
    apply (Measure.integrable_compProd_iff hmeas.aestronglyMeasurable).mpr
    constructor
    · refine Eventually.of_forall fun d => ?_
      change Integrable (fun y => W n d * F (d,y)) _
      by_cases hd : W n d = 0
      · simp [hd]
      · exact (hloc d hd).1.const_mul _
    · refine (integrable_const (C * |D|)).mono'
        (hmeas.stronglyMeasurable.norm.integral_kernel_prod_right').aestronglyMeasurable ?_
      refine Eventually.of_forall fun d => ?_
      change ‖∫ y, ‖W n d * F (d,y)‖ ∂O.obs d‖ ≤ _
      simp only [Real.norm_eq_abs, abs_mul, integral_const_mul, abs_abs]
      have hc' := (abs_nonneg _).trans (hw n d)
      by_cases hd : W n d = 0
      · rw [hd,abs_zero,zero_mul]; positivity
      · rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
        exact mul_le_mul (hw n d) ((hloc d hd).2.trans (le_abs_self _))
          (integral_nonneg fun _ => abs_nonneg _) hc'
  let V := fun n u => H u * (O.fD (O.dstar + bwSeq c n*u) * A (O.dstar + bwSeq c n*u))
  have heq : (fun n => ∫ u in halfLine s, V n u) =ᶠ[atTop]
      (fun n => (bwSeq c n)⁻¹ * ∫ o : Obs q, W n o.1 * F o ∂O.law) := by
    filter_upwards [hi',hp] with n hn hp'
    rw [Design.law, Measure.integral_compProd hn]
    simp only [integral_const_mul]
    rw [Design.lawD, integral_withDensity_eq_integral_toReal_smul O.fD_measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (O.fD_nonneg _), smul_eq_mul]
    let G := fun t => O.fD (O.dstar+t) * (W n (O.dstar+t) * A (O.dstar+t))
    have sc := Measure.integral_comp_mul_left G (bwSeq c n)
    rw [abs_of_pos (inv_pos.mpr hp'),smul_eq_mul] at sc
    conv_rhs => rw [← integral_add_left_eq_self _ O.dstar]
    change _ = (bwSeq c n)⁻¹ * ∫ t, G t
    rw [← sc, ← integral_indicator (sideMeas s)]
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    simp only [G,V,W,add_sub_cancel_left,mul_div_cancel_left₀ _ hp'.ne']
    by_cases hu : u ∈ halfLine s
    · rw [indicator_of_mem hu,indicator_of_mem hu]; ring
    · rw [indicator_of_notMem hu,indicator_of_notMem hu]; ring
  let B := (Icc (-|R|) |R|).indicator (fun _ : ℝ => |C| * ((|O.fSide s| + 1)*|D|))
  have hib : Integrable B volume := by
    unfold B; rw [integrable_indicator_iff measurableSet_Icc]; exact integrableOn_const measure_Icc_lt_top.ne
  have hfd := oneSide (hl s).1
  have hdf : ∀ᶠ t in sideFilter s, |O.fD (O.dstar+t)| < |O.fSide s| + 1 :=
    hfd.abs.eventually (gt_mem_nhds (by change |O.fSide s| < |O.fSide s| + 1; linarith))
  have hB0 : ∀ u, 0 ≤ B u := fun u => Set.indicator_nonneg (fun _ _ => by positivity) _
  refine ⟨∫ u, B u, ?_⟩
  filter_upwards [sideSupport (hi.and hdf) hc R, heq, hi'] with n hn hq hint
  refine ⟨hint, ?_⟩
  rw [← hq]
  have hdom : ∀ᵐ u ∂(volume.restrict (halfLine s)), ‖V n u‖ ≤ B u := by
    filter_upwards [ae_restrict_mem (sideMeas s)] with u hu
    by_cases h : |u| ≤ R
    · have hmem := abs_le.mp (h.trans (le_abs_self _))
      have hx := hn u hu h
      have hA' : |A (O.dstar + bwSeq c n*u)| ≤ D := abs_integral_le_integral_abs.trans hx.1.2
      unfold B V
      rw [indicator_of_mem (show u ∈ Icc (-|R|) |R| from hmem)]
      simp only [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul ((hb u).trans (le_abs_self _)) (mul_le_mul hx.2.le (hA'.trans (le_abs_self _))
        (by positivity) (by positivity)) (by positivity) (by positivity)
    · simp only [V,hr u (lt_of_not_ge h),zero_mul,norm_zero]
      exact hB0 u
  calc (∫ u in halfLine s, V n u) ≤ ‖∫ u in halfLine s, V n u‖ := Real.le_norm_self _
    _ ≤ ∫ u in halfLine s, B u := norm_integral_le_of_norm_le hib.integrableOn hdom
    _ ≤ ∫ u, B u := setIntegral_le_integral hib (Eventually.of_forall hB0)

private theorem powLe {x p r : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hpr : p ≤ r) : x ^ p ≤ 1 + x ^ r := by
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_one hx h hp
    have := Real.rpow_nonneg hx r
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h hpr
    linarith

private theorem momentLower {f : Mark q → ℝ} {ζ Mb d p : ℝ} (hf : Measurable f) (hζ : 0 < ζ)
    (hp : 0 ≤ p) (hpz : p ≤ 2 + ζ) (h : O.MomentLt f ζ Mb d) :
    Integrable (fun y => |f y| ^ p) (O.obs d) ∧ ∫ y, |f y| ^ p ∂O.obs d ≤ 1 + Mb := by
  have hm : Measurable (fun y => |f y| ^ p) := (hf.abs).pow_const _
  have hle (y : Mark q) : |f y| ^ p ≤ 1 + |f y| ^ (2 + ζ) := powLe (abs_nonneg _) hp hpz
  have hi : Integrable (fun y => |f y| ^ p) (O.obs d) :=
    ((integrable_const 1).add h.1).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hle y)
  refine ⟨hi, (integral_mono hi ((integrable_const 1).add h.1) hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const 1) h.1]
  simp only [integral_const, probReal_univ, one_smul]
  linarith [h.2]

private theorem sideIndEq {ch cb : ℝ} (s : Side) (n : ℕ) (hpos : 0 < bwSeq ch n) (o : Obs q)
    (ho : o.1 ≠ O.dstar) :
    (tuningAt K O.dstar ch cb n).sideInd s o.1 =
      (halfLine s).indicator (fun _ => (1:ℝ)) ((o.1-O.dstar)/bwSeq ch n) := by
  let u := (o.1-O.dstar)/bwSeq ch n
  have hdu : bwSeq ch n * u = o.1-O.dstar := mul_div_cancel₀ _ hpos.ne'
  by_cases hu : u ∈ halfLine s
  · rw [indicator_of_mem hu]
    have h := (sideScale s hpos).mpr hu
    rw [hdu] at h
    cases s with
    | plus => exact if_pos (sub_pos.mp h).le
    | minus => exact if_pos (sub_neg.mp h)
  · rw [indicator_of_notMem hu]
    have h := mt (sideScale s hpos).mp hu
    rw [hdu] at h
    cases s with
    | plus => exact if_neg (fun hle => h (sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm ho))))
    | minus => exact if_neg (fun hlt => h (sub_neg.mpr hlt))

private theorem lawNe (O : Design q) : ∀ᵐ o ∂O.law, o.1 ≠ O.dstar := by
  unfold Design.law
  apply Measure.ae_compProd_of_ae_fst _ (measurableSet_singleton _).compl
  unfold Design.lawD
  exact Measure.ae_ne _ _

private theorem momentBound {ch cb : ℝ} (hk : Assumption8 K) (hch : 0 < ch) (hcb : 0 < cb)
    (hl : O.MeanLimits) (s : Side) (k : Coord q) (G : ℝ → ℝ) (hGm : Measurable G) (γs : Vec q)
    {ζ Mb : ℝ} (hζ : 0 < ζ)
    (hres : ∀ᶠ t in sideFilter s, O.MomentLt (scoreResidual O G γs k t) ζ Mb (O.dstar+t))
    {p : ℝ} (hp : 0 < p) (hpz : p ≤ 2 + ζ) :
    ∃ B : ℝ, ∀ᶠ n in atTop,
      Integrable (fun o => |(tuningAt K O.dstar ch cb n).scoreCoord s k (O.residY G γs) O.residW o| ^ p) O.law ∧
      ∫ o, |(tuningAt K O.dstar ch cb n).scoreCoord s k (O.residY G γs) O.residW o| ^ p ∂O.law
        ≤ B * bwSeq ch n := by
  have hξ : 0 < ch / cb := div_pos hch hcb
  obtain ⟨hmk, R, C, hr, hb⟩ := kernelShape hk hξ k
  let H := fun u => |coordKernel K (ch/cb) k u| ^ p
  have hmH : Measurable H := hmk.abs.pow_const p
  have hr' (u : ℝ) (hu : R < |u|) : H u = 0 := by
    simp only [H, hr u hu, abs_zero, Real.zero_rpow hp.ne']
  have hb' (u : ℝ) : |H u| ≤ C ^ p := by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hb u) hp.le
  let F := fun o : Obs q => |scoreResidual O G γs k (o.1-O.dstar) o.2| ^ p
  have hF : Measurable F := (residualMeas O hGm γs k).abs.pow_const p
  have hi : ∀ᶠ t in sideFilter s, Integrable (fun y => F (O.dstar+t,y)) (O.obs (O.dstar+t)) ∧
      (∫ y, |F (O.dstar+t,y)| ∂O.obs (O.dstar+t)) ≤ 1 + Mb := by
    filter_upwards [hres] with t ht
    have hm : Measurable (fun y : Mark q => scoreResidual O G γs k t y) := by
      have := (residualMeas O hGm γs k).comp (show Measurable (fun y : Mark q => (O.dstar+t,y)) by fun_prop)
      simpa only [Function.comp_def, add_sub_cancel_left] using this
    have h := momentLower hm hζ hp.le hpz ht
    simp only [F, add_sub_cancel_left, abs_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact h
  obtain ⟨B, hB⟩ := kernelBound O s hch hl H hmH R (C ^ p) hr' hb' F hF (1 + Mb) hi
  refine ⟨B, ?_⟩
  filter_upwards [hB, eventually_gt_atTop 0] with n hn hn0
  have hpos : 0 < bwSeq ch n := by unfold bwSeq; positivity
  have hae : (fun o => (halfLine s).indicator H ((o.1-O.dstar)/bwSeq ch n) * F o) =ᵐ[O.law]
      (fun o => |(tuningAt K O.dstar ch cb n).scoreCoord s k (O.residY G γs) O.residW o| ^ p) := by
    filter_upwards [lawNe O] with o ho
    rw [scRep O K ch cb hch.ne' hcb.ne' n hn0, sideIndEq s n hpos o ho]
    by_cases hu : (o.1-O.dstar)/bwSeq ch n ∈ halfLine s
    · rw [indicator_of_mem hu, indicator_of_mem hu, one_mul, abs_mul,
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    · rw [indicator_of_notMem hu, indicator_of_notMem hu, zero_mul, zero_mul, zero_mul, abs_zero,
        Real.zero_rpow hp.ne']
  refine ⟨hn.1.congr hae, ?_⟩
  rw [← integral_congr_ae hae]
  have := hn.2
  rw [inv_mul_le_iff₀ hpos] at this
  linarith

private theorem eqTilde {ch cb : ℝ} (hk : Assumption8 K) (hch : 0 < ch) (hcb : 0 < cb)
    (s : Side) (k : Coord q) (G g' : ℝ → ℝ) (γs : Vec q) {δ : ℝ} (hδ : 0 < δ)
    (hG : ∀ t, (t = 0 ∨ (t ∈ halfLine s ∧ |t| < δ)) → G t = g' t) :
    ∀ᶠ n in atTop, ∀ o : Obs q,
      (tuningAt K O.dstar ch cb n).scoreCoord s k (O.residY G γs) O.residW o =
        (tuningAt K O.dstar ch cb n).scoreCoord s k (O.residY g' γs) O.residW o := by
  have hξ : 0 < ch / cb := div_pos hch hcb
  obtain ⟨_, R, C, hr, _⟩ := kernelShape hk hξ k
  have h0 : Tendsto (fun n => bwSeq ch n * (|R| + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp (bandwidth hch)).1.mul_const (|R| + 1)
  filter_upwards [h0.eventually (gt_mem_nhds hδ), eventually_gt_atTop 0] with n hn hn0 o
  have hpos : 0 < bwSeq ch n := by unfold bwSeq; positivity
  rw [scRep O K ch cb hch.ne' hcb.ne' n hn0, scRep O K ch cb hch.ne' hcb.ne' n hn0]
  by_cases hs : (tuningAt K O.dstar ch cb n).sideInd s o.1 = 0
  · simp [hs]
  by_cases hk0 : coordKernel K (ch / cb) k ((o.1 - O.dstar) / bwSeq ch n) = 0
  · simp [hk0]
  have hu : |(o.1 - O.dstar) / bwSeq ch n| ≤ R := le_of_not_gt fun h => hk0 (hr _ h)
  have ht : |o.1 - O.dstar| < δ := by
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hu
    nlinarith [le_abs_self R, abs_nonneg (o.1 - O.dstar)]
  have hGt : G (o.1 - O.dstar) = g' (o.1 - O.dstar) := by
    apply hG
    cases s with
    | plus =>
      have : O.dstar ≤ o.1 := by
        by_contra h; exact hs (if_neg h)
      rcases (sub_nonneg.mpr this).eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h, ht⟩
    | minus =>
      have : o.1 < O.dstar := by
        by_contra h; exact hs (if_neg h)
      exact Or.inr ⟨sub_neg.mpr this, ht⟩
  congr 1
  unfold scoreResidual
  cases k.wRes <;> simp [Design.epsY, hGt]

private theorem gaussNoAtom (V x : ℝ) (h : 0 < V ∨ x ≠ 0) :
    gaussianReal 0 V.toNNReal {x} = 0 := by
  rcases h with h | h
  · have : V.toNNReal ≠ 0 := by simpa using h
    have := nullSingletonClass_gaussianReal (μ := 0) this
    exact measure_singleton (μ := gaussianReal 0 V.toNNReal) x
  · by_cases hV : V.toNNReal = 0
    · rw [hV, gaussianReal_zero_var]
      simp [h.symm]
    · have := nullSingletonClass_gaussianReal (μ := 0) hV
      exact measure_singleton (μ := gaussianReal 0 V.toNNReal) x

private theorem toConv (P : Measure Ω) [IsProbabilityMeasure P] (S : ℕ → Ω → ℝ)
    (hS : ∀ n, Measurable (S n)) (V : ℝ) (hV : 0 ≤ V)
    (h : TendstoInDistribution S atTop id (fun _ => P) (gaussianReal 0 V.toNNReal)) :
    ConvInDistNormal P S V := by
  refine ⟨hV, fun x hx => ?_⟩
  have hfr : (gaussianReal 0 V.toNNReal) (frontier (Iic x)) = 0 := by
    rw [frontier_Iic]; exact gaussNoAtom V x hx
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto
    (E := Iic x) (by simpa using hfr)
  have h1' : Tendsto (fun i => (P.map (S i)) (Iic x)) atTop
      (𝓝 (gaussianReal 0 V.toNNReal (Iic x))) := by simpa [Measure.map_id] using h1
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1'
  simp only [Function.comp_def] at h2
  rw [cdf_eq_real, measureReal_def]
  refine h2.congr fun n => ?_
  rw [Measure.map_apply (hS n) measurableSet_Iic]
  rfl

private theorem scMeas (T : Tuning) (hK : Measurable T.K) (s : Side) (k : Coord q) {G : ℝ → ℝ}
    (hG : Measurable G) (γs : Vec q) :
    Measurable (fun o : Obs q => T.scoreCoord s k (O.residY G γs) O.residW o) := by
  have hμ (j : Fin q) : Measurable (O.muW j) := by
    have hw : Measurable (fun y : Mark q => y.2.1 j) := by fun_prop
    exact (hw.stronglyMeasurable.integral_kernel (κ := O.obs)).measurable.comp
      (measurable_const.add measurable_id)
  have hI : Measurable (fun o : Obs q => T.sideInd s o.D) := by
    cases s
    · exact Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const measurable_const
  unfold Tuning.scoreCoord
  have h1 : Measurable (fun o : Obs q => T.K ((o.D - T.dstar) / (if k.isB then T.b else T.h))) :=
    hK.comp (by unfold Obs.D; fun_prop)
  have h2 : Measurable (fun o : Obs q => ((o.D - T.dstar) / (if k.isB then T.b else T.h)) ^ k.pow) := by
    unfold Obs.D; fun_prop
  have h3 : Measurable (fun o : Obs q => (match k.zIdx with | none => 1 | some j => o.Z j : ℝ)) := by
    cases k.zIdx <;> simp only [Obs.Z] <;> fun_prop
  have h4 : Measurable (fun o : Obs q => (match k.wRes with | none => O.residY G γs o | some j => O.residW j o : ℝ)) := by
    cases k.wRes <;> simp only [Design.residY, Design.residW, Obs.D, Obs.W, Obs.Y, dotProduct] <;> fun_prop
  exact (((hI.mul h1).mul h2).mul h3).mul h4

private theorem sumMoment {ι : Type*} [Fintype ι] (μ : Measure (Obs q)) (φ : ι → Obs q → ℝ)
    (hφ : ∀ c, Measurable (φ c)) (a : ι → ℝ) {p : ℝ} (hp : 1 ≤ p) (B : ι → ℝ) (h : ℝ)
    (hi : ∀ c, Integrable (fun o => |φ c o| ^ p) μ) (hb : ∀ c, ∫ o, |φ c o| ^ p ∂μ ≤ B c * h) :
    Integrable (fun o => |∑ c, a c * φ c o| ^ p) μ ∧
    ∫ o, |∑ c, a c * φ c o| ^ p ∂μ ≤ ((Fintype.card ι : ℝ) ^ (p - 1) * ∑ c, |a c| ^ p * B c) * h := by
  have hp0 : 0 ≤ p := by linarith
  let N : ℝ := (Fintype.card ι : ℝ) ^ (p - 1)
  have hN : 0 ≤ N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let D := fun o => N * ∑ c, |a c| ^ p * |φ c o| ^ p
  have hle (o : Obs q) : |∑ c, a c * φ c o| ^ p ≤ D o := by
    calc |∑ c, a c * φ c o| ^ p ≤ (∑ c, |a c * φ c o|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) hp0
      _ ≤ N * ∑ c, |a c * φ c o| ^ p := by
          have := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ hp
            (f := fun c => |a c * φ c o|) (fun c _ => abs_nonneg _)
          simpa [N] using this
      _ = D o := by
          simp only [D, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hDi : Integrable D μ :=
    (integrable_finsetSum _ fun c _ => (hi c).const_mul (|a c| ^ p)).const_mul N
  have hm : Measurable (fun o => |∑ c, a c * φ c o| ^ p) :=
    (Finset.measurable_sum _ fun c _ => (hφ c).const_mul (a c)).abs.pow_const p
  have hint : Integrable (fun o => |∑ c, a c * φ c o| ^ p) μ :=
    hDi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun o => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hle o)
  refine ⟨hint, (integral_mono hint hDi hle).trans ?_⟩
  simp only [D]
  rw [integral_const_mul, integral_finsetSum _ fun c _ => (hi c).const_mul (|a c| ^ p)]
  simp only [integral_const_mul]
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) hN
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb c) (Real.rpow_nonneg (abs_nonneg _) _)

private theorem nhTop {ch : ℝ} (hch : 0 < ch) :
    Tendsto (fun n : ℕ => (n : ℝ) * bwSeq ch n) atTop atTop := by
  have h : ∀ᶠ n : ℕ in atTop, ch * (n : ℝ) ^ (4/5 : ℝ) = (n : ℝ) * bwSeq ch n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    unfold bwSeq
    rw [show (4/5 : ℝ) = 1 + (-(1/5)) by norm_num, Real.rpow_add hn', Real.rpow_one]; ring
  refine Tendsto.congr' h (Tendsto.const_mul_atTop hch ?_)
  exact (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

private theorem lyapRate {ch : ℝ} (hch : 0 < ch) (B : ℝ) {p : ℝ} (hp : 2 < p) :
    Tendsto (fun n : ℕ => B * ((n : ℝ) * bwSeq ch n) ^ (1 - p / 2)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show 0 < p / 2 - 1 by linarith)).comp (nhTop hch)
  simpa [Function.comp_def, show -(p/2-1) = 1 - p/2 by ring] using h.const_mul B

private theorem crossZero (T : Tuning) (k k' : Coord q) (r r' : Obs q → ℝ) (w w' : Fin q → Obs q → ℝ)
    (o : Obs q) : T.scoreCoord Side.plus k r w o * T.scoreCoord Side.minus k' r' w' o = 0 := by
  unfold Tuning.scoreCoord Tuning.sideInd
  by_cases h : T.dstar ≤ o.D
  · simp [h, not_lt.mpr h]
  · simp [h]

private theorem convCongr (P : Measure Ω) (A B : ℕ → Ω → ℝ) (V : ℝ)
    (h : ∀ᶠ n in atTop, ∀ ω, A n ω = B n ω) (hB : ConvInDistNormal P B V) :
    ConvInDistNormal P A V := by
  refine ⟨hB.1, fun x hx => (hB.2 x hx).congr' ?_⟩
  filter_upwards [h] with n hn
  simp only [hn]

private theorem lowerInt {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {φ : α → ℝ} (hφ : Measurable φ) {p r : ℝ} (hr : 0 ≤ r) (hrp : r ≤ p)
    (h : Integrable (fun o => |φ o| ^ p) μ) : Integrable (fun o => |φ o| ^ r) μ := by
  have := integrable_norm_rpow_of_le hφ.aestronglyMeasurable hr (hr.trans hrp) hrp
    (by simpa only [Real.norm_eq_abs] using h)
  simpa only [Real.norm_eq_abs] using this

private theorem intOne {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {φ : α → ℝ} (hφ : Measurable φ) {p : ℝ} (hp : 1 ≤ p)
    (h : Integrable (fun o => |φ o| ^ p) μ) : Integrable φ μ := by
  have := lowerInt hφ zero_le_one hp h
  simp only [Real.rpow_one] at this
  exact (integrable_norm_iff hφ.aestronglyMeasurable).mp (by simpa only [Real.norm_eq_abs] using this)

private theorem intTwo {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {φ : α → ℝ} (hφ : Measurable φ) {p : ℝ} (hp : 2 ≤ p)
    (h : Integrable (fun o => |φ o| ^ p) μ) : Integrable (fun o => φ o ^ 2) μ := by
  have := lowerInt hφ zero_le_two hp h
  simpa only [Real.rpow_two, sq_abs] using this

private theorem intProd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ ψ : α → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (h1 : Integrable (fun o => φ o ^ 2) μ) (h2 : Integrable (fun o => ψ o ^ 2) μ) :
    Integrable (fun o => φ o * ψ o) μ :=
  (h1.add h2).mono' (hφ.mul hψ).aestronglyMeasurable (Eventually.of_forall fun o => by
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    apply abs_le.mpr; constructor <;> nlinarith [sq_nonneg (φ o + ψ o), sq_nonneg (φ o - ψ o)])

private theorem scalePow {x p : ℝ} (hx : 0 < x) :
    ((Real.sqrt x)⁻¹) ^ p * x = x ^ (1 - p / 2) := by
  rw [Real.sqrt_eq_rpow, Real.inv_rpow (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
    ← Real.rpow_neg hx.le, ← Real.rpow_add_one hx.ne']
  congr 1; ring

section Means
variable {𝒰 Hy Hw Ha : Type*} [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw]
    [MeasurableSpace Ha] {M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha} {Zε : Set (Vec q)}
    {ch cb : ℝ} {g : Side → ℝ → ℝ} {γ : Side → Vec q}

private theorem sideBridge (hc : Thm2Conditions M O P X ε Zε K ch cb g γ) (s : Side) :
    ∃ h : ℝ → Vec q → ℝ, Measurable (fun p : ℝ × Vec q => h p.1 p.2) ∧ ∃ C : ℝ,
      (∀ t ∈ sideInt s ε, ∀ w, |h t w| ≤ C) ∧
      (∀ t ∈ sideInt s ε, ∀ᵐ u ∂M.lawU (M.dstar+t),
        M.EY_DU (M.dstar+t) u = ∫ w, h t w ∂M.lawW_DU (M.dstar+t) u) ∧
      (∀ t ∈ sideInt s ε, ∀ᵐ w ∂M.lawW_D (M.dstar+t), h t w = g s t + w ⬝ᵥ γ s) := by
  obtain ⟨hp, hm, hbp, hbm, heq1⟩ := hc.a5
  cases s with
  | plus =>
    obtain ⟨C,hC⟩ := hbp.2.1
    refine ⟨hp, hbp.1, C, hC, ?_, ?_⟩
    · intro t ht
      have hd : M.dstar+t ∈ Dplus M.dstar ε := ⟨lt_add_of_pos_right _ ht.1,add_lt_add_right ht.2 _⟩
      simpa using hbp.2.2 _ hd
    · intro t ht
      have hd : M.dstar+t ∈ Dplus M.dstar ε := ⟨lt_add_of_pos_right _ ht.1,add_lt_add_right ht.2 _⟩
      simpa using heq1.1 _ hd
  | minus =>
    obtain ⟨C,hC⟩ := hbm.2.1
    refine ⟨hm, hbm.1, C, hC, ?_, ?_⟩
    · intro t ht
      have hd : M.dstar+t ∈ Dminus M.dstar ε :=
        ⟨by rw [sub_eq_add_neg]; exact add_lt_add_right ht.1 _,add_lt_of_neg_right _ ht.2⟩
      simpa using hbm.2.2 _ hd
    · intro t ht
      have hd : M.dstar+t ∈ Dminus M.dstar ε :=
        ⟨by rw [sub_eq_add_neg]; exact add_lt_add_right ht.1 _,add_lt_of_neg_right _ ht.2⟩
      simpa using heq1.2 _ hd

/-- Each valid score residual is conditionally integrable and has conditional mean zero. -/
private theorem residZero (hc : Thm2Conditions M O P X ε Zε K ch cb g γ) (hs : M.IsSharp ε)
    (s : Side) (k : Coord q) (hv : valid k) (t : ℝ) (ht : t ∈ sideInt s ε) :
    Integrable (fun y => scoreResidual O (g s) (γ s) k t y) (O.obs (O.dstar+t)) ∧
    ∫ y, scoreResidual O (g s) (γ s) k t y ∂O.obs (O.dstar+t) = 0 := by
  obtain ⟨h, hm, C, hb, hbri, heq⟩ := sideBridge hc s
  have hgen := hc.gen
  have hd := hc.meansIntegrable _ (inD ht O.dstar)
  have hw (j) := (hd.2.1 j).mul_const (γ s j)
  have hw' := integrable_finsetSum Finset.univ fun j _ => hw j
  have hY : Integrable (fun y : Mark q => Design.epsY (g s) (γ s) t y) (O.obs (O.dstar+t)) := by
    simp only [Design.epsY, dotProduct]; exact (hd.1.sub (integrable_const _)).sub hw'
  have hm' : Measurable (h t) := hm.comp measurable_prodMk_left
  unfold scoreResidual
  cases hwr : k.wRes with
  | some j =>
    have hz : k.zIdx = none := hv.resolve_left (by simp [hwr])
    simp only [hz, mul_one, Design.epsW]
    refine ⟨(hd.2.1 j).sub (integrable_const _), ?_⟩
    rw [integral_sub (hd.2.1 j) (integrable_const _)]
    simp [Design.muW, Design.condE]
  | none =>
    cases hzr : k.zIdx with
    | none =>
      simp only [mul_one]
      refine ⟨hY, ?_⟩
      have hor := orth hgen hs hc.support hc.a2 s t ht _ hm' (hb t ht) (hbri t ht) _ _ (heq t ht)
        (fun _ => 1) measurable_const (by
          rw [← hgen.1]; simp only [mul_one]
          refine hY.congr (Eventually.of_forall fun y => ?_); simp only [Design.epsY]; ring)
      rw [← hgen.1] at hor
      simp only [Design.condE, mul_one] at hor
      rw [← hor]; congr 1; ext y; simp only [Design.epsY]; ring
    | some j =>
      obtain ⟨ζ,hζ,Mb,hM⟩ := hc.a7.2.2.2
      have hmz : Measurable (fun y : Mark q => y.2.2.1 j * Design.epsY (g s) (γ s) t y) := by
        unfold Design.epsY dotProduct; fun_prop
      have h1 := integrable_norm_rpow_of_le hmz.aestronglyMeasurable
        (show 0 ≤ (1:ℝ) by norm_num) (show 0 ≤ 2+ζ by positivity) (by linarith)
        (by simpa only [Real.norm_eq_abs] using! (hM s t ht j).2.2.1 : Integrable _ (O.obs (O.dstar+t)))
      have hZ : Integrable (fun y : Mark q => y.2.2.1 j * Design.epsY (g s) (γ s) t y) (O.obs (O.dstar+t)) :=
        (integrable_norm_iff hmz.aestronglyMeasurable).mp (by simpa only [Real.rpow_one] using h1)
      have hZ' : Integrable (fun y : Mark q => Design.epsY (g s) (γ s) t y * y.2.2.1 j) (O.obs (O.dstar+t)) :=
        hZ.congr (Eventually.of_forall fun y => by ring)
      refine ⟨hZ', ?_⟩
      have hor := orth hgen hs hc.support hc.a2 s t ht _ hm' (hb t ht) (hbri t ht) _ _ (heq t ht)
        (fun z => z j) (measurable_pi_apply j) (by
          rw [← hgen.1]
          refine hZ'.congr (Eventually.of_forall fun y => ?_); simp only [Design.epsY]; ring)
      rw [← hgen.1] at hor
      simp only [Design.condE] at hor
      rw [← hor]; congr 1; ext y; simp only [Design.epsY]; ring

private theorem scMeanZero (hc : Thm2Conditions M O P X ε Zε K ch cb g γ) (hs : M.IsSharp ε)
    (s : Side) (k : Coord q) (hv : valid k) (G : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hG : ∀ t, (t = 0 ∨ (t ∈ halfLine s ∧ |t| < δ)) → G t = g s t) :
    ∀ᶠ n in atTop, Integrable (fun o => (tuningAt K O.dstar ch cb n).scoreCoord s k
        (O.residY G (γ s)) O.residW o) O.law →
      ∫ o, (tuningAt K O.dstar ch cb n).scoreCoord s k (O.residY G (γ s)) O.residW o ∂O.law = 0 := by
  have hch := hc.ch_pos
  have hcb := hc.cb_pos
  have hξ : 0 < ch / cb := div_pos hch hcb
  obtain ⟨_, R, C, hr, _⟩ := kernelShape hc.a8 hξ k
  have hm : 0 < min δ ε := lt_min hδ hc.eps_pos
  have h0 : Tendsto (fun n => bwSeq ch n * (|R| + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp (bandwidth hch)).1.mul_const (|R| + 1)
  filter_upwards [h0.eventually (gt_mem_nhds hm), eventually_gt_atTop 0] with n hn hn0 hint
  have hpos : 0 < bwSeq ch n := by unfold bwSeq; positivity
  have := lawD_prob O
  rw [Design.law, Measure.integral_compProd hint]
  have hne : ∀ᵐ d ∂O.lawD, d ≠ O.dstar := by unfold Design.lawD; exact Measure.ae_ne _ _
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [hne] with d hd
  change ∫ y, (tuningAt K O.dstar ch cb n).scoreCoord s k (O.residY G (γ s)) O.residW (d, y) ∂O.obs d = 0
  simp only [scRep O K ch cb hch.ne' hcb.ne' n hn0]
  rw [integral_const_mul]
  by_cases hs0 : (tuningAt K O.dstar ch cb n).sideInd s d *
      coordKernel K (ch / cb) k ((d - O.dstar) / bwSeq ch n) = 0
  · rw [hs0, zero_mul]
  have hs1 : (tuningAt K O.dstar ch cb n).sideInd s d ≠ 0 := fun h => hs0 (by rw [h, zero_mul])
  have hk0 : coordKernel K (ch / cb) k ((d - O.dstar) / bwSeq ch n) ≠ 0 := fun h => hs0 (by rw [h, mul_zero])
  have hu : |(d - O.dstar) / bwSeq ch n| ≤ R := le_of_not_gt fun h => hk0 (hr _ h)
  have ht : |d - O.dstar| < min δ ε := by
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hu
    nlinarith [le_abs_self R, abs_nonneg (d - O.dstar)]
  have hhalf : d - O.dstar ∈ halfLine s := by
    cases s with
    | plus =>
      have : O.dstar ≤ d := by by_contra h; exact hs1 (if_neg h)
      exact lt_of_le_of_ne (sub_nonneg.mpr this) (sub_ne_zero.mpr hd).symm
    | minus =>
      have : d < O.dstar := by by_contra h; exact hs1 (if_neg h)
      exact sub_neg.mpr this
  have hGt : G (d - O.dstar) = g s (d - O.dstar) :=
    hG _ (Or.inr ⟨hhalf, ht.trans_le (min_le_left _ _)⟩)
  have htε : d - O.dstar ∈ sideInt s ε := by
    have h2 := ht.trans_le (min_le_right _ _)
    rw [abs_lt] at h2
    cases s with
    | plus => exact ⟨hhalf, h2.2⟩
    | minus => exact ⟨h2.1, hhalf⟩
  have hres : (fun y => scoreResidual O G (γ s) k (d - O.dstar) y) =
      (fun y => scoreResidual O (g s) (γ s) k (d - O.dstar) y) := by
    funext y; unfold scoreResidual; cases k.wRes <;> simp [Design.epsY, hGt]
  have hz := (residZero hc hs s k hv _ htε).2
  rw [add_sub_cancel] at hz
  rw [hres, hz, mul_zero]

end Means

section Main
variable {𝒰 Hy Hw Ha : Type*} [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw]
    [MeasurableSpace Ha] {M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha} {Zε : Set (Vec q)}
    {ch cb : ℝ} {g : Side → ℝ → ℝ} {γ : Side → Vec q}

private abbrev Idx (q : ℕ) := XIdxP q ⊕ XIdxM q

private def sideOf : Idx q → Side := Sum.elim (fun _ => Side.plus) (fun _ => Side.minus)
private def crdOf : Idx q → Coord q := Sum.elim coordP coordM

private theorem validOf (c : Idx q) : valid (crdOf c) := by
  rcases c with i | i
  · simp only [crdOf, Sum.elim_inl]; unfold coordP; split <;> simp [valid]
  · simp only [crdOf, Sum.elim_inr]; unfold coordM; split <;> simp [valid]

private theorem dotSplit (T : Tuning) (g' : Side → ℝ → ℝ) (ap : XIdxP q → ℝ) (am : XIdxM q → ℝ)
    (o : Obs q) :
    ap ⬝ᵥ O.XP T g' γ o + am ⬝ᵥ O.XM T g' γ o =
      ∑ c : Idx q, Sum.elim ap am c *
        T.scoreCoord (sideOf c) (crdOf c) (O.residY (g' (sideOf c)) (γ (sideOf c))) O.residW o := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sideOf, crdOf]
  rfl

private theorem varAlg (SP : Matrix (XIdxP q) (XIdxP q) ℝ) (SM : Matrix (XIdxM q) (XIdxM q) ℝ)
    (ap : XIdxP q → ℝ) (am : XIdxM q → ℝ) :
    ∑ c : Idx q, ∑ c' : Idx q, Sum.elim ap am c * Sum.elim ap am c' *
        Sum.elim (fun i => Sum.elim (SP i) (fun _ => 0)) (fun i => Sum.elim (fun _ => 0) (SM i)) c c' =
      ap ⬝ᵥ (SP *ᵥ ap) + am ⬝ᵥ (SM *ᵥ am) := by
  have hsplit (F : Idx q → ℝ) : ∑ c : Idx q, F c = ∑ i : XIdxP q, F (Sum.inl i) + ∑ i : XIdxM q, F (Sum.inr i) :=
    Fintype.sum_sum_type F
  simp only [hsplit, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add, dotProduct, mulVec, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem mainCLT (hc : Thm2Conditions M O P X ε Zε K ch cb g γ) (hs : M.IsSharp ε)
    {ζ Mb : ℝ} (hζ : 0 < ζ)
    (hM : ∀ s : Side, ∀ t ∈ sideInt s ε, ∀ k : Coord q, valid k →
      O.MomentLt (scoreResidual O (g s) (γ s) k t) ζ Mb (O.dstar+t))
    (ap : XIdxP q → ℝ) (am : XIdxM q → ℝ) :
    ConvInDistNormal P (fun n ω =>
        ap ⬝ᵥ ((Real.sqrt (n * (bwSeq ch n)))⁻¹ • ∑ i ∈ Finset.range n, O.XP (tuningAt K O.dstar ch cb n) g γ (X i ω)) +
          am ⬝ᵥ ((Real.sqrt (n * (bwSeq ch n)))⁻¹ • ∑ i ∈ Finset.range n, O.XM (tuningAt K O.dstar ch cb n) g γ (X i ω)))
      (ap ⬝ᵥ (O.SigmaXP K (ch / cb) g γ *ᵥ ap) + am ⬝ᵥ (O.SigmaXM K (ch / cb) g γ *ᵥ am)) := by
  obtain ⟨hPp, hXm, hlaw, hind⟩ := hc.sample
  have hch := hc.ch_pos
  have hcb := hc.cb_pos
  have hK : Measurable K := hc.a8.2.2.2.2.2
  have := lawD_prob O
  haveI : IsProbabilityMeasure O.law := by unfold Design.law; infer_instance
  choose G hGm δ hδ hG using fun s => gTilde hc s
  let a : Idx q → ℝ := Sum.elim ap am
  let T := fun n : ℕ => tuningAt K O.dstar ch cb n
  let φ := fun (n : ℕ) (c : Idx q) (o : Obs q) =>
    (T n).scoreCoord (sideOf c) (crdOf c) (O.residY (G (sideOf c)) (γ (sideOf c))) O.residW o
  let φg := fun (n : ℕ) (c : Idx q) (o : Obs q) =>
    (T n).scoreCoord (sideOf c) (crdOf c) (O.residY (g (sideOf c)) (γ (sideOf c))) O.residW o
  have hφm (n : ℕ) (c : Idx q) : Measurable (φ n c) := scMeas (T n) hK _ _ (hGm _) _
  let Y := fun (n : ℕ) (o : Obs q) => ∑ c, a c * φ n c o
  have hYm (n : ℕ) : Measurable (Y n) := Finset.measurable_sum _ fun c _ => (hφm n c).const_mul _
  let ζ' := min ζ 1
  have hζ'0 : 0 < ζ' := lt_min hζ one_pos
  let p := 2 + ζ'
  have hp2 : 2 < p := by simp only [p]; linarith
  have hpz : p ≤ 2 + ζ := by simp only [p]; linarith [min_le_left ζ 1]
  let sc := fun n : ℕ => (Real.sqrt (n * bwSeq ch n))⁻¹
  let f := fun (n : ℕ) (o : Obs q) => sc n * Y n o
  have hfm (n : ℕ) : Measurable (f n) := (hYm n).const_mul _
  -- (i) g and G versions agree eventually
  have heq : ∀ᶠ n in atTop, ∀ c o, φ n c o = φg n c o :=
    Filter.eventually_all.2 fun c => eqTilde hc.a8 hch hcb (sideOf c) (crdOf c) (G (sideOf c))
      (g (sideOf c)) (γ (sideOf c)) (hδ _) (hG _)
  -- (ii) moments of each coordinate
  have hGnear (s : Side) : ∀ᶠ t in sideFilter s, G s t = g s t := by
    rw [sideBase]
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (hδ s))]
      with t h1 h2
    exact hG s t (Or.inr ⟨h1, by simpa [Real.dist_eq] using h2⟩)
  have hmb (c : Idx q) := momentBound hc.a8 hch hcb hc.meanLimits (sideOf c) (crdOf c) (G (sideOf c))
    (hGm _) (γ (sideOf c)) hζ (p := p) (by
      filter_upwards [nearSide hc.eps_pos, hGnear (sideOf c)] with t ht hGt
      have hres : scoreResidual O (G (sideOf c)) (γ (sideOf c)) (crdOf c) t =
          scoreResidual O (g (sideOf c)) (γ (sideOf c)) (crdOf c) t := by
        funext y; unfold scoreResidual; cases (crdOf c).wRes <;> simp [Design.epsY, hGt]
      rw [hres]; exact hM _ t ht _ (validOf c)) (by linarith) hpz
  choose B hB using hmb
  have hall := Filter.eventually_all.2 hB
  -- (iii) moments of `Y` and `f`
  let Bt : ℝ := (Fintype.card (Idx q) : ℝ) ^ (p - 1) * ∑ c, |a c| ^ p * B c
  have hYmom : ∀ᶠ n in atTop, Integrable (fun o => |Y n o| ^ p) O.law ∧
      ∫ o, |Y n o| ^ p ∂O.law ≤ Bt * bwSeq ch n := by
    filter_upwards [hall] with n hn
    exact sumMoment O.law (φ n) (hφm n) a (by linarith) B (bwSeq ch n) (fun c => (hn c).1)
      (fun c => (hn c).2)
  have hsc0 (n : ℕ) : 0 ≤ sc n := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hfpow (n : ℕ) (o : Obs q) : |f n o| ^ p = sc n ^ p * |Y n o| ^ p := by
    simp only [f, abs_mul, abs_of_nonneg (hsc0 n), Real.mul_rpow (hsc0 n) (abs_nonneg _)]
  have hmom : ∀ᶠ n in atTop, Integrable (fun o => |f n o| ^ p) O.law := by
    filter_upwards [hYmom] with n hn
    simp only [hfpow]; exact hn.1.const_mul _
  have hint : ∀ᶠ n in atTop, Integrable (f n) O.law := by
    filter_upwards [hmom] with n hn using intOne (hfm n) (by linarith) hn
  have hsq : ∀ᶠ n in atTop, Integrable (fun o => f n o ^ 2) O.law := by
    filter_upwards [hmom] with n hn using intTwo (hfm n) hp2.le hn
  -- (iv) the Lyapunov ratio
  have hlyap : Tendsto (fun n : ℕ => (n : ℝ) * ∫ o, |f n o| ^ p ∂O.law) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (lyapRate hch Bt hp2) ?_ ?_
    · exact Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _)
        (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    · filter_upwards [hYmom, eventually_gt_atTop 0] with n hn hn0
      have hn' : (0:ℝ) < n := by exact_mod_cast hn0
      have hpos : 0 < (n:ℝ) * bwSeq ch n := by unfold bwSeq; positivity
      have hsp : 0 ≤ sc n ^ p := Real.rpow_nonneg (hsc0 n) _
      simp only [hfpow, integral_const_mul]
      calc (n:ℝ) * (sc n ^ p * ∫ o, |Y n o| ^ p ∂O.law)
          ≤ (n:ℝ) * (sc n ^ p * (Bt * bwSeq ch n)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn.2 hsp) hn'.le
        _ = Bt * (sc n ^ p * ((n:ℝ) * bwSeq ch n)) := by ring
        _ = Bt * (((n:ℝ) * bwSeq ch n) ^ (1 - p/2)) := by rw [scalePow hpos]
  -- (v) zero means
  have hmean : ∀ᶠ n in atTop, ∫ o, f n o ∂O.law = 0 := by
    have hz := Filter.eventually_all.2 fun c => scMeanZero (ch := ch) (cb := cb) hc hs (sideOf c)
      (crdOf c) (validOf c) (G (sideOf c)) (hδ _) (hG _)
    filter_upwards [hz, hall] with n hz hn
    have hi (c : Idx q) : Integrable (φ n c) O.law := intOne (hφm n c) (by linarith) (hn c).1
    simp only [f, Y]
    rw [integral_const_mul, integral_finsetSum _ fun c _ => (hi c).const_mul _]
    simp only [integral_const_mul]
    rw [Finset.sum_eq_zero fun c _ => by rw [hz c (hi c), mul_zero], mul_zero]
  -- (vi) the variance, from Lemma F.11
  let L : Idx q → Idx q → ℝ := Sum.elim (fun i => Sum.elim (O.SigmaXP K (ch/cb) g γ i) (fun _ => 0))
    (fun i => Sum.elim (fun _ => 0) (O.SigmaXM K (ch/cb) g γ i))
  have hF11 := PlaceboDiscontinuity.lemma_F_11 M O P X ε Zε K ch cb g γ hc
  have hpair (c c' : Idx q) : Tendsto (fun n : ℕ => (bwSeq ch n)⁻¹ * ∫ o, φg n c o * φg n c' o ∂O.law)
      atTop (𝓝 (L c c')) := by
    rcases c with i | i <;> rcases c' with j | j
    · exact hF11.1 i j
    · have h0 (n : ℕ) : ∫ o, φg n (Sum.inl i) o * φg n (Sum.inr j) o ∂O.law = 0 := by
        simp only [φg, sideOf, crdOf, Sum.elim_inl, Sum.elim_inr, crossZero, integral_zero]
      simp only [h0, mul_zero]; exact tendsto_const_nhds
    · have h0 (n : ℕ) : ∫ o, φg n (Sum.inr i) o * φg n (Sum.inl j) o ∂O.law = 0 := by
        simp only [φg, sideOf, crdOf, Sum.elim_inl, Sum.elim_inr]
        simp only [mul_comm ((T n).scoreCoord Side.minus _ _ _ _), crossZero, integral_zero]
      simp only [h0, mul_zero]; exact tendsto_const_nhds
    · exact hF11.2 i j
  have hsqY : ∀ᶠ n in atTop, (∑ c, ∑ c', a c * a c' * ((bwSeq ch n)⁻¹ * ∫ o, φg n c o * φg n c' o ∂O.law))
      = (n:ℝ) * ∫ o, f n o ^ 2 ∂O.law := by
    filter_upwards [heq, hall, eventually_gt_atTop 0] with n he hn hn0
    have hn' : (0:ℝ) < n := by exact_mod_cast hn0
    have hpos : 0 < bwSeq ch n := by unfold bwSeq; positivity
    have hi2 (c : Idx q) : Integrable (fun o => φ n c o ^ 2) O.law := intTwo (hφm n c) hp2.le (hn c).1
    have hφφ : φ n = φg n := by funext c o; exact he c o
    have hprod (c c' : Idx q) : Integrable (fun o => φg n c o * φg n c' o) O.law := by
      rw [← hφφ]; exact intProd (hφm n c) (hφm n c') (hi2 c) (hi2 c')
    have hf2 (o : Obs q) : f n o ^ 2 =
        ((n:ℝ) * bwSeq ch n)⁻¹ * ∑ c, ∑ c', a c * a c' * (φg n c o * φg n c' o) := by
      have hs2 : sc n ^ 2 = ((n:ℝ) * bwSeq ch n)⁻¹ := by
        simp only [sc, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ) * bwSeq ch n)]
      calc f n o ^ 2 = sc n ^ 2 * (Y n o * Y n o) := by simp only [f]; ring
        _ = _ := by
          rw [hs2]; simp only [Y, hφφ, Finset.sum_mul_sum]
          congr 1; refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by ring
    simp only [hf2]
    rw [integral_const_mul, ← mul_assoc, show (n:ℝ) * ((n:ℝ) * bwSeq ch n)⁻¹ = (bwSeq ch n)⁻¹ by
      field_simp]
    rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun c' _ => (hprod c c').const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_finsetSum _ fun c' _ => (hprod c c').const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [integral_const_mul]; ring
  let V := ap ⬝ᵥ (O.SigmaXP K (ch / cb) g γ *ᵥ ap) + am ⬝ᵥ (O.SigmaXM K (ch / cb) g γ *ᵥ am)
  have hvar : Tendsto (fun n : ℕ => (n : ℝ) * ∫ o, f n o ^ 2 ∂O.law) atTop (𝓝 V) := by
    have hV : V = ∑ c, ∑ c', a c * a c' * L c c' :=
      (varAlg (O.SigmaXP K (ch / cb) g γ) (O.SigmaXM K (ch / cb) g γ) ap am).symm
    rw [hV]
    exact Tendsto.congr' hsqY (tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun c' _ =>
      (hpair c c').const_mul _)
  have hV0 : 0 ≤ V := ge_of_tendsto' hvar fun n =>
    mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  -- (vii) the Lyapunov CLT and the transfer back to `g`
  have := hPp
  have hclt := TriangularCLT.lyapunov_clt_iid_rows P O.law X hXm hlaw hind f hfm ζ' hζ'0
    (min_le_right _ _) hmom hint hsq hmean V hvar hlyap
  have hconv := toConv P (fun n ω => ∑ i ∈ Finset.range n, f n (X i ω))
    (fun n => Finset.measurable_sum _ fun i _ => (hfm n).comp (hXm i)) V hV0 hclt
  refine convCongr P _ _ V ?_ hconv
  filter_upwards [heq] with n he ω
  rw [dotProduct_smul, dotProduct_smul, dotProduct_sum, dotProduct_sum, smul_eq_mul, smul_eq_mul,
    ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotSplit]
  simp only [f, Y, sc]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [he c]

end Main

section Final
variable {𝒰 Hy Hw Ha : Type*} [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw]
    [MeasurableSpace Ha] {M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha} {Zε : Set (Vec q)}
    {ch cb : ℝ} {g : Side → ℝ → ℝ} {γ : Side → Vec q}

/-- With at least one placebo coordinate, Assumption 7d bounds the `(2+ζ)`-moments of every valid
score residual. -/
private theorem resMoment (hc : Thm2Conditions M O P X ε Zε K ch cb g γ) (hq : 0 < q) :
    ∃ ζ > 0, ∃ Mb : ℝ, ∀ s : Side, ∀ t ∈ sideInt s ε, ∀ k : Coord q, valid k →
      O.MomentLt (scoreResidual O (g s) (γ s) k t) ζ Mb (O.dstar+t) := by
  obtain ⟨ζ, hζ, Mb, hM⟩ := hc.a7.2.2.2
  refine ⟨ζ, hζ, Mb, fun s t ht k hv => ?_⟩
  unfold scoreResidual
  cases hwr : k.wRes with
  | some j =>
    have hz : k.zIdx = none := hv.resolve_left (by simp [hwr])
    simp only [hz, mul_one]
    exact (hM s t ht j).2.1
  | none =>
    cases hzr : k.zIdx with
    | none =>
      simp only [mul_one]
      exact (hM s t ht ⟨0, hq⟩).1
    | some j =>
      have h : (fun y : Mark q => Design.epsY (g s) (γ s) t y * y.2.2.1 j) =
          (fun y : Mark q => y.2.2.1 j * Design.epsY (g s) (γ s) t y) := funext fun y => mul_comm _ _
      simp only
      rw [h]
      exact (hM s t ht j).2.2

end Final

theorem solution {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (ε : ℝ) (Zε : Set (Vec q)) (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q)
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ) (hsharp : M.IsSharp ε) (hq : 0 < q)
    (ap : XIdxP q → ℝ) (am : XIdxM q → ℝ) :
    ConvInDistNormal P (fun n ω =>
        ap ⬝ᵥ ((Real.sqrt (n * (bwSeq ch n)))⁻¹ • ∑ i ∈ Finset.range n, O.XP (tuningAt K O.dstar ch cb n) g γ (X i ω)) +
          am ⬝ᵥ ((Real.sqrt (n * (bwSeq ch n)))⁻¹ • ∑ i ∈ Finset.range n, O.XM (tuningAt K O.dstar ch cb n) g γ (X i ω)))
      (ap ⬝ᵥ (O.SigmaXP K (ch / cb) g γ *ᵥ ap) + am ⬝ᵥ (O.SigmaXM K (ch / cb) g γ *ᵥ am)) := by
  obtain ⟨ζ, hζ, Mb, hM⟩ := resMoment hc hq
  exact mainCLT hc hsharp hζ hM ap am
