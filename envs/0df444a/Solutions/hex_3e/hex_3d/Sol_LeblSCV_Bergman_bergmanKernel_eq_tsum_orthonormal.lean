-- Prove2me | solution 1 for LeblSCV.Bergman.bergmanKernel_eq_tsum_orthonormal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T09:32:42.571551+00:00
-- url     : https://prove2.me/submissions/8c050677-9a6c-4d94-bed0-c65d9939e25a

import Mathlib
import Definitions.hex_bb.hex_b4.Def_LeblSCV_Bergman_IsCompleteOrthonormalSystem
import Definitions.hex_8a.hex_7d.Def_LeblSCV_Bergman_bergmanKernel
import Theorems.hex_8c.hex_f5.Thm_LeblSCV_Bergman_sup_le_bergman_norm
import Theorems.hex_31.hex_d5.Thm_LeblSCV_Bergman_reproducing_property

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace LeblSCV.Bergman.Expansion

open LeblSCV.Bergman

/-- Cauchy estimate for the full derivative of a holomorphic function on `ℂⁿ` (sup norm),
obtained from the one-variable Cauchy estimate in each coordinate direction. -/
lemma norm_fderiv_le_of_closedBall {n : ℕ} {f : (Fin n → ℂ) → ℂ} {w : Fin n → ℂ} {r M : ℝ}
    (hr : 0 < r) (hf : ∀ ζ ∈ closedBall w r, DifferentiableAt ℂ f ζ)
    (hM : ∀ ζ ∈ closedBall w r, ‖f ζ‖ ≤ M) :
    ‖fderiv ℂ f w‖ ≤ n * (M / r) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM w (mem_closedBall_self hr.le))
  have hpart : ∀ i : Fin n, ‖fderiv ℂ f w (Pi.single i 1)‖ ≤ M / r := by
    intro i
    set e : Fin n → ℂ := Pi.single i 1 with he
    have hne : ‖e‖ = 1 := by
      rw [he, Pi.norm_single, norm_one]
    have hmem : ∀ t ∈ closedBall (0 : ℂ) r, w + t • e ∈ closedBall w r := by
      intro t ht
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hne, mul_one]
      simpa using ht
    set g : ℂ → ℂ := fun t => f (w + t • e) with hg
    have hgd : ∀ t ∈ closedBall (0 : ℂ) r, HasDerivAt g (fderiv ℂ f (w + t • e) e) t := by
      intro t ht
      have h1 : HasDerivAt (fun t : ℂ => w + t • e) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).const_add w
      exact (hf _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t h1
    have hdc : DiffContOnCl ℂ g (ball 0 r) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ hr.ne']
      exact fun t ht => (hgd t ht).differentiableAt.differentiableWithinAt
    have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdc
      (fun t ht => hM _ (hmem t (sphere_subset_closedBall ht)))
    have h0 := (hgd 0 (mem_closedBall_self hr.le)).deriv
    simp only [zero_smul, add_zero] at h0
    rwa [h0] at hb
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℂ) : Fin n → ℂ) := by
    ext j; simp [Pi.single_apply]
  calc ‖fderiv ℂ f w v‖ = ‖∑ i, v i • fderiv ℂ f w (Pi.single i 1)‖ := by
        conv_lhs => rw [hv]
        simp [map_sum, map_smul]
    _ ≤ ∑ i, ‖v i‖ * (M / r) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hpart i) (norm_nonneg _)
    _ ≤ ∑ _i : Fin n, ‖v‖ * (M / r) := by
        gcongr with i
        exact norm_le_pi_norm v i
    _ = n * (M / r) * ‖v‖ := by
        simp; ring

variable {n : ℕ} {U : Set (Fin n → ℂ)}

lemma holoRep_spec (F : bergmanSpace U) :
    DifferentiableOn ℂ (holoRep U F) U ∧
      ((F : Lp ℂ 2 (volume.restrict U)) : (Fin n → ℂ) → ℂ) =ᵐ[volume.restrict U] holoRep U F := by
  have h : ∃ g : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ g U ∧
      ((F : Lp ℂ 2 (volume.restrict U)) : (Fin n → ℂ) → ℂ) =ᵐ[volume.restrict U] g := F.2
  unfold holoRep
  rw [dif_pos h]
  exact h.choose_spec

/-- On an open set the holomorphic representative is unique. -/
lemma holoRep_eqOn_of_ae_eq (hU : IsOpen U) {F : bergmanSpace U} {g : (Fin n → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ g U)
    (hFg : ((F : Lp ℂ 2 (volume.restrict U)) : (Fin n → ℂ) → ℂ) =ᵐ[volume.restrict U] g) :
    EqOn (holoRep U F) g U :=
  Measure.eqOn_open_of_ae_eq ((holoRep_spec F).2.symm.trans hFg) hU
    (holoRep_spec F).1.continuousOn hg.continuousOn

lemma holoRep_add (hU : IsOpen U) (F G : bergmanSpace U) :
    EqOn (holoRep U (F + G)) (holoRep U F + holoRep U G) U := by
  refine holoRep_eqOn_of_ae_eq hU ((holoRep_spec F).1.add (holoRep_spec G).1) ?_
  rw [Submodule.coe_add]
  exact (Lp.coeFn_add _ _).trans ((holoRep_spec F).2.add (holoRep_spec G).2)

lemma holoRep_smul (hU : IsOpen U) (c : ℂ) (F : bergmanSpace U) :
    EqOn (holoRep U (c • F)) (c • holoRep U F) U := by
  refine holoRep_eqOn_of_ae_eq hU ((holoRep_spec F).1.const_smul c) ?_
  rw [Submodule.coe_smul]
  exact (Lp.coeFn_smul _ _).trans ((holoRep_spec F).2.const_smul c)

lemma holoRep_sub (hU : IsOpen U) (F G : bergmanSpace U) :
    EqOn (holoRep U (F - G)) (holoRep U F - holoRep U G) U := by
  refine holoRep_eqOn_of_ae_eq hU ((holoRep_spec F).1.sub (holoRep_spec G).1) ?_
  rw [Submodule.coe_sub]
  exact (Lp.coeFn_sub _ _).trans ((holoRep_spec F).2.sub (holoRep_spec G).2)

lemma holoRep_sum (hU : IsOpen U) {ι : Type*} (s : Finset ι) (F : ι → bergmanSpace U) :
    EqOn (holoRep U (∑ i ∈ s, F i)) (∑ i ∈ s, holoRep U (F i)) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro z hz
    have h0 : EqOn (holoRep U (0 : bergmanSpace U)) 0 U := by
      refine holoRep_eqOn_of_ae_eq hU (differentiableOn_const 0) ?_
      rw [Submodule.coe_zero]
      exact Lp.coeFn_zero _ _ _
    simpa using h0 hz
  | insert a s ha ih =>
    intro z hz
    rw [Finset.sum_insert ha, Finset.sum_insert ha, holoRep_add hU _ _ hz, Pi.add_apply,
      Pi.add_apply, ih hz]

/-- The inner product of `A²(U)` as an integral of holomorphic representatives. -/
lemma inner_eq_integral (F G : bergmanSpace U) :
    ⟪F, G⟫_ℂ = ∫ ζ in U, holoRep U G ζ * (starRingEnd ℂ) (holoRep U F ζ) := by
  rw [Submodule.coe_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(holoRep_spec F).2, (holoRep_spec G).2] with ζ h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

/-- The reproducing property (5.1) in inner-product form: `⟪k_z, f⟫ = f(z)`. -/
lemma inner_bergmanRepresenter (hU : IsOpen U) (hc : IsConnected U) {z : Fin n → ℂ}
    (hz : z ∈ U) (f : bergmanSpace U) : ⟪bergmanRepresenter U z, f⟫_ℂ = holoRep U f z := by
  rw [inner_eq_integral, (reproducing_property hU hc f hz).2]
  rfl


/-- Bessel's identity for a finite orthonormal family. -/
lemma norm_sub_sum_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*}
    {v : ι → E} (hv : Orthonormal ℂ v) (x : E) (s : Finset ι) :
    ‖x - ∑ i ∈ s, ⟪v i, x⟫_ℂ • v i‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 := by
  have h₂ :
    (∑ i ∈ s, ∑ j ∈ s, ⟪v i, x⟫_ℂ * ⟪x, v j⟫_ℂ * ⟪v j, v i⟫_ℂ) =
      (∑ k ∈ s, ⟪v k, x⟫_ℂ * ⟪x, v k⟫_ℂ : ℂ) := by
    exact hv.inner_left_right_finset
  have h₃ : ∀ z : ℂ, RCLike.re (z * (starRingEnd ℂ) z) = ‖z‖ ^ 2 := by
    intro z
    simp only [RCLike.mul_conj]
    norm_cast
  rw [@norm_sub_sq ℂ, sub_add]
  simp only [@InnerProductSpace.norm_sq_eq_re_inner ℂ E, inner_sum, sum_inner]
  simp only [inner_smul_right, two_mul, inner_smul_left, inner_conj_symm, ← mul_assoc, h₂,
    add_sub_cancel_right, sub_right_inj]
  simp only [map_sum, ← inner_conj_symm x, ← h₃]

lemma norm_sub_sum_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*}
    {v : ι → E} (hv : Orthonormal ℂ v) (x : E) (s : Finset ι) :
    ‖x - ∑ i ∈ s, ⟪v i, x⟫_ℂ • v i‖ ≤ ‖x‖ := by
  have h := norm_sub_sum_sq hv x s
  have h0 : 0 ≤ ∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  nlinarith [norm_nonneg x, norm_nonneg (x - ∑ i ∈ s, ⟪v i, x⟫_ℂ • v i)]

/-- Local Lipschitz bound for point differences: `|h(z) - h(w)| ≤ L ‖h‖ ‖z - w‖` near `z₀`. -/
lemma exists_lipschitz_eval (hU : IsOpen U) (hc : IsConnected U) {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ U) :
    ∃ r > 0, ∃ L : ℝ, 0 ≤ L ∧ ball z₀ r ⊆ U ∧ ∀ h : bergmanSpace U, ∀ z ∈ ball z₀ r,
      ∀ w ∈ ball z₀ r, ‖holoRep U h z - holoRep U h w‖ ≤ L * ‖h‖ * ‖z - w‖ := by
  obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀)
  obtain ⟨C, hC⟩ := (sup_le_bergman_norm hU hc (isCompact_closedBall z₀ R) hRU).1
  set C' := max C 0 with hC'
  set r := R / 3 with hr_def
  have hr : 0 < r := by positivity
  refine ⟨r, hr, n * (C' / r), by positivity, ?_, fun h z hz w hw => ?_⟩
  · exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (show r ≤ R by linarith))).trans hRU
  have hsub : ∀ y ∈ ball z₀ r, closedBall y r ⊆ closedBall z₀ R := by
    intro y hy ζ hζ
    rw [mem_closedBall] at hζ ⊢
    rw [mem_ball] at hy
    linarith [dist_triangle ζ y z₀]
  set g := holoRep U h
  have hgd : ∀ y ∈ U, DifferentiableAt ℂ g y := fun y hy =>
    ((holoRep_spec h).1 y hy).differentiableAt (hU.mem_nhds hy)
  have hbound : ∀ y ∈ ball z₀ r, ‖fderiv ℂ g y‖ ≤ n * (C' / r) * ‖h‖ := by
    intro y hy
    have hM : ∀ ζ ∈ closedBall y r, ‖g ζ‖ ≤ C' * ‖h‖ := fun ζ hζ =>
      (hC h ζ (hsub y hy hζ)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have := norm_fderiv_le_of_closedBall hr
      (fun ζ hζ => hgd ζ (hRU (hsub y hy hζ))) hM
    calc ‖fderiv ℂ g y‖ ≤ n * (C' * ‖h‖ / r) := this
      _ = n * (C' / r) * ‖h‖ := by ring
  exact (convex_ball z₀ r).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => hgd y (hRU (hsub y hy (mem_closedBall_self hr.le)))) hbound hw hz

/-- `z ↦ k_z` is continuous on `U` (in fact locally Lipschitz). -/
lemma continuousAt_bergmanRepresenter (hU : IsOpen U) (hc : IsConnected U) {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ U) :
    ContinuousAt (fun z => bergmanRepresenter U z) z₀ := by
  obtain ⟨r, hr, L, hL, hrU, hlip⟩ := exists_lipschitz_eval hU hc hz₀
  have key : ∀ z ∈ ball z₀ r, ‖bergmanRepresenter U z - bergmanRepresenter U z₀‖ ≤
      L * ‖z - z₀‖ := by
    intro z hz
    set h := bergmanRepresenter U z - bergmanRepresenter U z₀
    have h1 : ⟪h, h⟫_ℂ = holoRep U h z - holoRep U h z₀ := by
      show ⟪bergmanRepresenter U z - bergmanRepresenter U z₀, h⟫_ℂ = _
      rw [inner_sub_left, inner_bergmanRepresenter hU hc (hrU hz),
        inner_bergmanRepresenter hU hc hz₀]
    have h2 : ‖h‖ ^ 2 ≤ L * ‖h‖ * ‖z - z₀‖ := by
      rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, h1]
      exact (Complex.re_le_norm _).trans (hlip h z hz z₀ (mem_ball_self hr))
    rcases (norm_nonneg h).lt_or_eq with hpos | hzero
    · nlinarith
    · rw [← hzero]; positivity
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min r (ε / (L + 1)), by positivity, fun z hz => ?_⟩
  have hz1 : z ∈ ball z₀ r := lt_of_lt_of_le hz (min_le_left _ _)
  rw [dist_eq_norm]
  calc ‖bergmanRepresenter U z - bergmanRepresenter U z₀‖ ≤ L * ‖z - z₀‖ := key z hz1
    _ ≤ L * (ε / (L + 1)) := by
        gcongr
        rw [← dist_eq_norm]
        exact hz.le.trans (min_le_right _ _)
    _ < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith


theorem bergmanKernel_eq_tsum_orthonormal' {n : ℕ} {U : Set (Fin n → ℂ)} (hU_open : IsOpen U)
    (hU_conn : IsConnected U) {I : Type*} (φ : I → bergmanSpace U)
    (hφ : IsCompleteOrthonormalSystem U φ) (L : Set ((Fin n → ℂ) × (Fin n → ℂ)))
    (hL : IsCompact L) (hLU : L ⊆ U ×ˢ U) :
    TendstoUniformlyOn
      (fun (s : Finset I) (p : (Fin n → ℂ) × (Fin n → ℂ)) =>
        ∑ ℓ ∈ s, holoRep U (φ ℓ) p.1 * (starRingEnd ℂ) (holoRep U (φ ℓ) p.2))
      (fun p => bergmanKernel U p.1 p.2) atTop L := by
  classical
  have := (sup_le_bergman_norm hU_open hU_conn isCompact_empty (empty_subset U)).2
  set b := HilbertBasis.mk hφ.1 (hφ.2 ▸ le_rfl) with hb_def
  have hb : ⇑b = φ := HilbertBasis.coe_mk _ _
  set k : (Fin n → ℂ) → bergmanSpace U := fun z => bergmanRepresenter U z with hk
  set P : Finset I → bergmanSpace U → bergmanSpace U :=
    fun s x => ∑ ℓ ∈ s, ⟪φ ℓ, x⟫_ℂ • φ ℓ with hP
  have hconv : ∀ x, Tendsto (fun s => P s x) atTop (𝓝 x) := by
    intro x
    have h := b.hasSum_repr x
    simp only [b.repr_apply_apply, hb] at h
    exact h
  set K1 := Prod.fst '' L
  set K2 := Prod.snd '' L
  have hK1 : IsCompact K1 := hL.image continuous_fst
  have hK2 : IsCompact K2 := hL.image continuous_snd
  have hK1U : K1 ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩; exact (hLU hp).1
  have hK2U : K2 ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩; exact (hLU hp).2
  have hunif : ∀ ε > 0, ∃ s0 : Finset I, ∀ s ≥ s0, ∀ z ∈ K1, ‖k z - P s (k z)‖ < ε := by
    intro ε hε
    have hnhds : ∀ w ∈ K1, k ⁻¹' ball (k w) (ε / 2) ∈ 𝓝 w := fun w hw =>
      (continuousAt_bergmanRepresenter hU_open hU_conn (hK1U hw)).preimage_mem_nhds
        (ball_mem_nhds (k w) (half_pos hε))
    obtain ⟨t, -, hcover⟩ := hK1.elim_nhds_subcover (fun w => k ⁻¹' ball (k w) (ε / 2)) hnhds
    have hev : ∀ w, ∃ sw : Finset I, ∀ s ≥ sw, ‖k w - P s (k w)‖ < ε / 2 := by
      intro w
      obtain ⟨sw, hsw⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 (hconv (k w))) (ε / 2)
        (half_pos hε))
      exact ⟨sw, fun s hs => by rw [← dist_eq_norm, dist_comm]; exact hsw s hs⟩
    choose sw hsw using hev
    refine ⟨t.biUnion sw, fun s hs z hz => ?_⟩
    obtain ⟨w, hwt, hzw⟩ : ∃ w ∈ t, z ∈ k ⁻¹' ball (k w) (ε / 2) := by
      simpa using hcover hz
    have hs' : s ≥ sw w := le_trans (Finset.subset_biUnion_of_mem sw hwt) hs
    have hlin : k z - P s (k z) = (k w - P s (k w)) + ((k z - k w) - P s (k z - k w)) := by
      simp only [hP, inner_sub_right, sub_smul, Finset.sum_sub_distrib]
      abel
    rw [mem_preimage, mem_ball, dist_eq_norm] at hzw
    calc ‖k z - P s (k z)‖ ≤ ‖k w - P s (k w)‖ + ‖(k z - k w) - P s (k z - k w)‖ := by
          rw [hlin]; exact norm_add_le _ _
      _ < ε / 2 + ε / 2 :=
          add_lt_add_of_lt_of_le (hsw w s hs') ((norm_sub_sum_le hφ.1 _ s).trans hzw.le)
      _ = ε := add_halves ε
  have hident : ∀ z ∈ U, ∀ ζ ∈ U, ∀ s : Finset I,
      ‖bergmanKernel U z ζ - ∑ ℓ ∈ s, holoRep U (φ ℓ) z * (starRingEnd ℂ) (holoRep U (φ ℓ) ζ)‖
        = ‖holoRep U (k z - P s (k z)) ζ‖ := by
    intro z hz ζ hζ s
    rw [holoRep_sub hU_open _ _ hζ, Pi.sub_apply, holoRep_sum hU_open _ _ hζ, Finset.sum_apply]
    have h1 : ∀ ℓ, holoRep U (⟪φ ℓ, k z⟫_ℂ • φ ℓ) ζ =
        (starRingEnd ℂ) (holoRep U (φ ℓ) z) * holoRep U (φ ℓ) ζ := by
      intro ℓ
      have h2 : ⟪φ ℓ, k z⟫_ℂ = (starRingEnd ℂ) (holoRep U (φ ℓ) z) := by
        rw [← inner_conj_symm (𝕜 := ℂ) (φ ℓ) (k z)]
        exact congrArg _ (inner_bergmanRepresenter hU_open hU_conn hz (φ ℓ))
      rw [holoRep_smul hU_open _ _ hζ, Pi.smul_apply, smul_eq_mul, h2]
    simp_rw [h1]
    unfold bergmanKernel
    rw [← RCLike.norm_conj]
    congr 1
    simp [map_sum, map_mul, map_sub, hk]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨C₀, hC₀⟩ := (sup_le_bergman_norm hU_open hU_conn hK2 hK2U).1
  set C := max C₀ 0 with hC_def
  have hC0 : 0 ≤ C := le_max_right _ _
  obtain ⟨s0, hs0⟩ := hunif (ε / (C + 1)) (by positivity)
  rw [eventually_atTop]
  refine ⟨s0, fun s hs p hp => ?_⟩
  have hp1 : p.1 ∈ K1 := mem_image_of_mem _ hp
  have hp2 : p.2 ∈ K2 := mem_image_of_mem _ hp
  rw [dist_eq_norm, hident p.1 (hLU hp).1 p.2 (hLU hp).2 s]
  calc ‖holoRep U (k p.1 - P s (k p.1)) p.2‖ ≤ C * ‖k p.1 - P s (k p.1)‖ :=
        (hC₀ _ p.2 hp2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    _ ≤ C * (ε / (C + 1)) := by
        gcongr
        exact (hs0 s hs p.1 hp1).le
    _ < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith

end LeblSCV.Bergman.Expansion

open MeasureTheory Filter LeblSCV.Bergman

theorem solution {n : ℕ} {U : Set (Fin n → ℂ)} (hU_open : IsOpen U)
    (hU_conn : IsConnected U) {I : Type*} (φ : I → bergmanSpace U)
    (hφ : IsCompleteOrthonormalSystem U φ) (L : Set ((Fin n → ℂ) × (Fin n → ℂ)))
    (hL : IsCompact L) (hLU : L ⊆ U ×ˢ U) :
    TendstoUniformlyOn
      (fun (s : Finset I) (p : (Fin n → ℂ) × (Fin n → ℂ)) =>
        ∑ ℓ ∈ s, holoRep U (φ ℓ) p.1 * (starRingEnd ℂ) (holoRep U (φ ℓ) p.2))
      (fun p => bergmanKernel U p.1 p.2) atTop L :=
  LeblSCV.Bergman.Expansion.bergmanKernel_eq_tsum_orthonormal' hU_open hU_conn φ hφ L hL hLU
