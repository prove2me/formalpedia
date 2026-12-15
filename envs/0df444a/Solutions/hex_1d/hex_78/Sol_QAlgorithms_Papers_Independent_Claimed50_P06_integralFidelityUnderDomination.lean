-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Claimed50.P06.integralFidelityUnderDomination
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:59:26.668864+00:00
-- url     : https://prove2.me/submissions/0ddb5121-94f6-4259-9295-6e483b627883

import Definitions.hex_c5.hex_8e.Def_QAlgorithms_Papers_Independent_Claimed50_P06

noncomputable section

open MeasureTheory ComplexConjugate QAlgorithms.Papers.Independent.Claimed50.P06

namespace E374

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- the subspace `A v` -/
def Msub (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v : H) : Submodule ℂ H :=
  (Subalgebra.toSubmodule (A.toSubalgebra)).map ((ContinuousLinearMap.apply ℂ H v).toLinearMap)

lemma mem_Msub {A : StarSubalgebra ℂ (H →L[ℂ] H)} {v x : H} :
    x ∈ Msub A v ↔ ∃ a : A, (a : H →L[ℂ] H) v = x := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩

lemma Msub_apply_mem (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v : H) (a : A) :
    (a : H →L[ℂ] H) v ∈ Msub A v := mem_Msub.2 ⟨a, rfl⟩

lemma ext_unique {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v : H) (V V' : H →L[ℂ] Y)
    (h1 : ∀ a : A, V ((a : H →L[ℂ] H) v) = V' ((a : H →L[ℂ] H) v))
    (h2 : ∀ h, (∀ a : A, inner ℂ ((a : H →L[ℂ] H) v) h = 0) → V h = 0)
    (h3 : ∀ h, (∀ a : A, inner ℂ ((a : H →L[ℂ] H) v) h = 0) → V' h = 0) : V = V' := by
  set M := Msub A v
  set K := M.topologicalClosure
  have hK : ∀ k ∈ K, V k = V' k := by
    intro k hk
    have : K ≤ LinearMap.ker (V - V' : H →L[ℂ] Y).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_ (ContinuousLinearMap.isClosed_ker _)
      intro x hx
      obtain ⟨a, rfl⟩ := mem_Msub.1 hx
      simp [h1]
    have := this hk
    simpa [sub_eq_zero] using this
  ext h
  have hP : (K.starProjection h) ∈ K := K.starProjection_apply_mem h
  have hQ : h - K.starProjection h ∈ Kᗮ := K.sub_starProjection_mem_orthogonal h
  have hperp : ∀ a : A, inner ℂ ((a : H →L[ℂ] H) v) (h - K.starProjection h) = 0 := by
    intro a
    have : (a : H →L[ℂ] H) v ∈ K := Submodule.le_topologicalClosure _ (Msub_apply_mem A v a)
    have := (Submodule.mem_orthogonal K _).1 hQ _ this
    exact this
  have e := h2 _ hperp
  have e' := h3 _ hperp
  have : V h = V (K.starProjection h) + V (h - K.starProjection h) := by
    rw [← map_add]; simp
  have : V' h = V' (K.starProjection h) + V' (h - K.starProjection h) := by
    rw [← map_add]; simp
  simp_all


lemma ext_exists {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v : H) (g : A →ₗ[ℂ] Y) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ a : A, ‖g a‖ ≤ C * ‖(a : H →L[ℂ] H) v‖) :
    ∃ V : H →L[ℂ] Y, (∀ a : A, V ((a : H →L[ℂ] H) v) = g a) ∧
      (∀ h, (∀ a : A, inner ℂ ((a : H →L[ℂ] H) v) h = 0) → V h = 0) ∧ ‖V‖ ≤ C := by
  classical
  set M := Msub A v with hM
  have hgz : ∀ a b : A, (a : H →L[ℂ] H) v = (b : H →L[ℂ] H) v → g a = g b := by
    intro a b hab
    have := hg (a - b)
    have h0 : ((a - b : A) : H →L[ℂ] H) v = 0 := by simp [hab]
    rw [h0] at this
    simp at this
    exact sub_eq_zero.1 (by simpa using this)
  let pick : M → A := fun m => Classical.choose (mem_Msub.1 m.2)
  have hpick : ∀ m : M, (pick m : H →L[ℂ] H) v = m := fun m => Classical.choose_spec (mem_Msub.1 m.2)
  let T0 : M →ₗ[ℂ] Y :=
    { toFun := fun m => g (pick m)
      map_add' := by
        intro m m'
        rw [← map_add]
        apply hgz
        simp [hpick]
      map_smul' := by
        intro c m
        simp only [RingHom.id_apply]
        rw [← map_smul]
        apply hgz
        simp [hpick] }
  let T : M →L[ℂ] Y := LinearMap.mkContinuous T0 C (by
    intro m
    have := hg (pick m)
    rw [hpick] at this
    exact this)
  have hle : M ≤ M.topologicalClosure := Submodule.le_topologicalClosure M
  let e : M →L[ℂ] M.topologicalClosure :=
    LinearMap.mkContinuous (Submodule.inclusion hle) 1 (by intro x; simp)
  have he_iso : Isometry e := AddMonoidHomClass.isometry_of_norm e (fun x => rfl)
  have he_dense : DenseRange e := by
    have : DenseRange (Set.inclusion (show (M : Set H) ⊆ M.topologicalClosure from hle)) := by
      rw [denseRange_inclusion_iff]
      exact Submodule.topologicalClosure_coe M ▸ subset_rfl
    exact this
  let V' : M.topologicalClosure →L[ℂ] Y := T.extend e
  have hV'e : ∀ x : M, V' (e x) = T x := fun x =>
    ContinuousLinearMap.extend_eq T he_dense he_iso.isUniformInducing x
  refine ⟨V'.comp (M.topologicalClosure.orthogonalProjectionOnto), ?_, ?_, ?_⟩
  · intro a
    have hmem : (a : H →L[ℂ] H) v ∈ M := Msub_apply_mem A v a
    have : M.topologicalClosure.orthogonalProjectionOnto ((a : H →L[ℂ] H) v) = e ⟨_, hmem⟩ := by
      have h1 : (a : H →L[ℂ] H) v ∈ M.topologicalClosure := hle hmem
      have := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := M.topologicalClosure)
        ⟨_, h1⟩
      rw [this]; rfl
    simp only [ContinuousLinearMap.comp_apply, this, hV'e]
    show g (pick ⟨_, hmem⟩) = g a
    apply hgz
    simp [hpick]
  · intro h hh
    have : h ∈ M.topologicalClosureᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hcl : u ∈ closure (M : Set H) := by
        rw [← Submodule.topologicalClosure_coe]; exact hu
      have : closure (M : Set H) ⊆ {u | inner ℂ u h = 0} := by
        apply closure_minimal
        · intro x hx
          obtain ⟨a, rfl⟩ := mem_Msub.1 hx
          exact hh a
        · exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
      exact this hcl
    have h0 : M.topologicalClosure.orthogonalProjectionOnto h = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.2 this
    simp [h0]
  · have h1 : ‖V'‖ ≤ C := by
      have := ContinuousLinearMap.opNorm_extend_le (N := 1) T (e := e) he_dense
        (fun x => by simp [e]; rfl)
      have h2 : ‖T‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC _
      simp at this
      exact this.trans h2
    calc ‖V'.comp (M.topologicalClosure.orthogonalProjectionOnto)‖
        ≤ ‖V'‖ * ‖M.topologicalClosure.orthogonalProjectionOnto‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * 1 := by
        apply mul_le_mul h1 (Submodule.orthogonalProjectionOnto_norm_le _) (ContinuousLinearMap.opNorm_nonneg _) hC
      _ = C := mul_one C


lemma exists_intertwiner (A : StarSubalgebra ℂ (H →L[ℂ] H)) (s r : H) (β : A → A → ℂ)
    (hb_add : ∀ a b b', β a (b + b') = β a b + β a b')
    (hb_smul : ∀ a (c : ℂ) b, β a (c • b) = c * β a b)
    (ha_add : ∀ a a' b, β (a + a') b = β a b + β a' b)
    (ha_smul : ∀ (c : ℂ) a b, β (c • a) b = conj c * β a b)
    (hbd : ∀ a b, ‖β a b‖ ≤ ‖(a : H →L[ℂ] H) s‖ * ‖(b : H →L[ℂ] H) r‖)
    (hc : ∀ (c a b : A), β a (c * b) = β (star c * a) b) :
    ∃ S : H →L[ℂ] H, ‖S‖ ≤ 1 ∧ (∀ c : A, S * (c : H →L[ℂ] H) = (c : H →L[ℂ] H) * S) ∧
      inner ℂ s (S r) = β 1 1 := by
  classical
  -- functionals
  have hU : ∀ a : A, ∃ V : H →L[ℂ] ℂ, (∀ b : A, V ((b : H →L[ℂ] H) r) = β a b) ∧
      (∀ h, (∀ b : A, inner ℂ ((b : H →L[ℂ] H) r) h = 0) → V h = 0) ∧
      ‖V‖ ≤ ‖(a : H →L[ℂ] H) s‖ := by
    intro a
    let ga : A →ₗ[ℂ] ℂ :=
      { toFun := fun b => β a b
        map_add' := hb_add a
        map_smul' := fun c b => by simpa using hb_smul a c b }
    exact ext_exists A r ga _ (norm_nonneg _) (fun b => by
      exact hbd a b)
  choose U hU1 hU2 hU3 using hU
  let z : A → H := fun a => (InnerProductSpace.toDual ℂ H).symm (U a)
  have hz : ∀ a k, inner ℂ (z a) k = U a k := fun a k => by
    simp [z, InnerProductSpace.toDual_symm_apply]
  have hznorm : ∀ a, ‖z a‖ = ‖U a‖ := fun a => by simp [z]
  have hUadd : ∀ a a', U (a + a') = U a + U a' := by
    intro a a'
    refine ext_unique A r _ _ ?_ (hU2 _) ?_
    · intro b; simp [hU1, ha_add]
    · intro h hh; simp [hU2 _ h hh]
  have hUsmul : ∀ (c : ℂ) a, U (c • a) = (conj c) • U a := by
    intro c a
    refine ext_unique A r _ _ ?_ (hU2 _) ?_
    · intro b; simp [hU1, ha_smul]
    · intro h hh; simp [hU2 _ h hh]
  let gz : A →ₗ[ℂ] H :=
    { toFun := z
      map_add' := by
        intro a a'
        apply ext_inner_right ℂ
        intro k
        rw [inner_add_left, hz, hz, hz, hUadd]; rfl
      map_smul' := by
        intro c a
        apply ext_inner_right ℂ
        intro k
        rw [inner_smul_left, hz, hz, hUsmul]; simp }
  obtain ⟨R, hR1, hR2, hR3⟩ := ext_exists A s gz 1 zero_le_one (fun a => by
    show ‖z a‖ ≤ 1 * _
    rw [hznorm, one_mul]; exact hU3 a)
  have hcomm : ∀ c : A, R * (c : H →L[ℂ] H) = (c : H →L[ℂ] H) * R := by
    intro c
    have hUc : ∀ a : A, U (c * a) = (U a).comp (star (c : H →L[ℂ] H)) := by
      intro a
      refine ext_unique A r _ _ ?_ (hU2 _) ?_
      · intro b
        rw [hU1]
        simp only [ContinuousLinearMap.comp_apply]
        have h1 := hU1 a (star c * b)
        have h2 := hc (star c) a b
        rw [star_star] at h2
        have h3 : (((star c * b : A)) : H →L[ℂ] H) r = (star (c : H →L[ℂ] H)) ((b : H →L[ℂ] H) r) := rfl
        rw [h3] at h1
        rw [h1, h2]
      · intro h hh
        simp only [ContinuousLinearMap.comp_apply]
        apply hU2
        intro b
        have := hh (c * b)
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        exact this
    have hzc : ∀ a : A, z (c * a) = (c : H →L[ℂ] H) (z a) := by
      intro a
      apply ext_inner_right ℂ
      intro k
      rw [hz, hUc, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hz]
      rfl
    refine ext_unique A s _ _ ?_ ?_ ?_
    · intro a
      have h1 : (R * (c : H →L[ℂ] H)) ((a : H →L[ℂ] H) s) = R (((c * a : A) : H →L[ℂ] H) s) := rfl
      rw [h1, hR1]
      show z (c * a) = (c : H →L[ℂ] H) (R ((a : H →L[ℂ] H) s))
      rw [hR1]
      exact hzc a
    · intro h hh
      show R ((c : H →L[ℂ] H) h) = 0
      apply hR2
      intro a
      have := hh (star c * a)
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
      exact this
    · intro h hh
      show (c : H →L[ℂ] H) (R h) = 0
      rw [hR2 h hh]; simp
  refine ⟨star R, ?_, ?_, ?_⟩
  · rw [norm_star]; exact hR3
  · intro c
    have := hcomm (star c)
    have h2 := congrArg star this
    simpa [star_mul] using h2.symm
  · rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have : R s = z 1 := by
      exact hR1 1
    rw [this, hz]
    have := hU1 1 1
    simpa using this


section Key

variable {μ : Measure ℝ}

lemma l2_op (a : H →L[ℂ] H) {υ : ℝ → H} (hυ : Continuous υ)
    (h : Integrable (fun t => ‖υ t‖ ^ 2) μ) : Integrable (fun t => ‖a (υ t)‖ ^ 2) μ := by
  refine Integrable.mono' (h.const_mul (‖a‖ ^ 2))
    ((a.continuous.comp hυ).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have := a.le_opNorm (υ t)
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖a (υ t)‖ ^ 2 ≤ (‖a‖ * ‖υ t‖) ^ 2 := by gcongr
    _ = ‖a‖ ^ 2 * ‖υ t‖ ^ 2 := by ring

lemma integrable_inner' {p q : ℝ → H} (hp : Continuous p) (hq : Continuous q)
    (hp2 : Integrable (fun t => ‖p t‖ ^ 2) μ) (hq2 : Integrable (fun t => ‖q t‖ ^ 2) μ)
    (X : ℝ → H →L[ℂ] H) (hXn : ∀ t, ‖X t‖ ≤ 1)
    (hXm : ∀ p q : ℝ → H, Continuous p → Continuous q →
      Measurable (fun t => inner ℂ (p t) (X t (q t)))) :
    Integrable (fun t => inner ℂ (p t) (X t (q t))) μ := by
  refine Integrable.mono' ((hp2.add hq2).const_mul (1 / 2)) (hXm p q hp hq).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  have h1 : ‖inner ℂ (p t) (X t (q t))‖ ≤ ‖p t‖ * ‖q t‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    gcongr
    exact ((X t).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right (hXn t) (norm_nonneg (q t)))
  refine h1.trans ?_
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖p t‖ - ‖q t‖)]


lemma integrable_mul_norm {p q : ℝ → H} (hp : Continuous p) (hq : Continuous q)
    (hp2 : Integrable (fun t => ‖p t‖ ^ 2) μ) (hq2 : Integrable (fun t => ‖q t‖ ^ 2) μ) :
    Integrable (fun t => ‖p t‖ * ‖q t‖) μ := by
  refine Integrable.mono' ((hp2.add hq2).const_mul (1 / 2)) (hp.norm.mul hq.norm).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖p t‖ - ‖q t‖)]

lemma cs_bound {f g : ℝ → ℝ} (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t)
    (hfc : Continuous f) (hgc : Continuous g)
    (hf2 : Integrable (fun t => f t ^ 2) μ) (hg2 : Integrable (fun t => g t ^ 2) μ) :
    ∫ t, f t * g t ∂μ ≤ Real.sqrt (∫ t, f t ^ 2 ∂μ) * Real.sqrt (∫ t, g t ^ 2 ∂μ) := by
  have hpq : (2:ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have mf : MemLp f (ENNReal.ofReal 2) μ := by
    rw [h2]; exact (memLp_two_iff_integrable_sq hfc.aestronglyMeasurable).2 hf2
  have mg : MemLp g (ENNReal.ofReal 2) μ := by
    rw [h2]; exact (memLp_two_iff_integrable_sq hgc.aestronglyMeasurable).2 hg2
  have := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ hf0) (ae_of_all _ hg0) mf mg
  simp only [Real.rpow_two, one_div] at this
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simpa [one_div] using this

lemma vf_bdd (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v w : H) :
    BddAbove (Set.range fun x : {x : (H →L[ℂ] H) // (x ∈ Set.centralizer (A : Set (H →L[ℂ] H))) ∧ ‖x‖ ≤ 1} =>
      ‖inner ℂ v (x.val w)‖) := by
  refine ⟨‖v‖ * ‖w‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  refine (norm_inner_le_norm _ _).trans ?_
  gcongr
  exact (x.val.le_opNorm w).trans (by simpa using mul_le_mul_of_nonneg_right x.2.2 (norm_nonneg w))

lemma le_vf (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v w : H) (x : H →L[ℂ] H)
    (hx : x ∈ Set.centralizer (A : Set (H →L[ℂ] H))) (hn : ‖x‖ ≤ 1) :
    ‖inner ℂ v (x w)‖ ≤ vectorFidelity A v w :=
  le_ciSup (f := fun x : {x : (H →L[ℂ] H) // (x ∈ Set.centralizer (A : Set (H →L[ℂ] H))) ∧ ‖x‖ ≤ 1} =>
      ‖inner ℂ v (x.val w)‖) (vf_bdd A v w) ⟨x, hx, hn⟩


lemma key_bound (A : StarSubalgebra ℂ (H →L[ℂ] H)) (s r : H) {υ ψ : ℝ → H}
    (hυ : Continuous υ) (hψ : Continuous ψ)
    (hυ2 : Integrable (fun t => ‖υ t‖ ^ 2) μ) (hψ2 : Integrable (fun t => ‖ψ t‖ ^ 2) μ)
    (hdS : ∀ a : A, ∫ t, ‖(a : H →L[ℂ] H) (υ t)‖ ^ 2 ∂μ ≤ ‖(a : H →L[ℂ] H) s‖ ^ 2)
    (hdR : ∀ a : A, ∫ t, ‖(a : H →L[ℂ] H) (ψ t)‖ ^ 2 ∂μ ≤ ‖(a : H →L[ℂ] H) r‖ ^ 2)
    (X : ℝ → H →L[ℂ] H) (hX : ∀ t, X t ∈ Set.centralizer (A : Set (H →L[ℂ] H)))
    (hXn : ∀ t, ‖X t‖ ≤ 1)
    (hXm : ∀ p q : ℝ → H, Continuous p → Continuous q →
      Measurable (fun t => inner ℂ (p t) (X t (q t)))) :
    ‖∫ t, inner ℂ (υ t) (X t (ψ t)) ∂μ‖ ≤ vectorFidelity A s r := by
  have hcomm : ∀ t (c : A) y, (c : H →L[ℂ] H) (X t y) = X t ((c : H →L[ℂ] H) y) := by
    intro t c y
    have := (Set.mem_centralizer_iff.1 (hX t)) (c : H →L[ℂ] H) c.2
    exact congrArg (fun f => f y) this
  have hI : ∀ a b : A, Integrable (fun t => inner ℂ ((a : H →L[ℂ] H) (υ t))
      (X t ((b : H →L[ℂ] H) (ψ t)))) μ := fun a b =>
    integrable_inner' ((a : H →L[ℂ] H).continuous.comp hυ) ((b : H →L[ℂ] H).continuous.comp hψ)
      (l2_op _ hυ hυ2) (l2_op _ hψ hψ2) X hXn hXm
  let β : A → A → ℂ := fun a b => ∫ t, inner ℂ ((a : H →L[ℂ] H) (υ t))
      (X t ((b : H →L[ℂ] H) (ψ t))) ∂μ
  obtain ⟨S, hS1, hS2, hS3⟩ := exists_intertwiner A s r β
    (by
      intro a b b'
      simp only [β]
      rw [← integral_add (hI a b) (hI a b')]
      congr 1; ext t
      simp [← inner_add_right])
    (by
      intro a c b
      simp only [β]
      rw [← integral_const_mul]
      congr 1; ext t
      simp [inner_smul_right])
    (by
      intro a a' b
      simp only [β]
      rw [← integral_add (hI a b) (hI a' b)]
      congr 1; ext t
      simp [← inner_add_left])
    (by
      intro c a b
      simp only [β]
      rw [← integral_const_mul]
      congr 1; ext t
      simp [inner_smul_left, mul_comm])
    (by
      intro a b
      simp only [β]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle : ∫ t, ‖inner ℂ ((a : H →L[ℂ] H) (υ t)) (X t ((b : H →L[ℂ] H) (ψ t)))‖ ∂μ ≤
          ∫ t, ‖(a : H →L[ℂ] H) (υ t)‖ * ‖(b : H →L[ℂ] H) (ψ t)‖ ∂μ := by
        refine integral_mono (hI a b).norm ?_ (fun t => ?_)
        · exact integrable_mul_norm ((a : H →L[ℂ] H).continuous.comp hυ) ((b : H →L[ℂ] H).continuous.comp hψ)
            (l2_op _ hυ hυ2) (l2_op _ hψ hψ2)
        · refine (norm_inner_le_norm _ _).trans ?_
          gcongr
          exact ((X t).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right (hXn t) (norm_nonneg _))
      refine hle.trans ?_
      refine (cs_bound (fun t => norm_nonneg _) (fun t => norm_nonneg _)
        ((a : H →L[ℂ] H).continuous.comp hυ).norm ((b : H →L[ℂ] H).continuous.comp hψ).norm
        (l2_op _ hυ hυ2) (l2_op _ hψ hψ2)).trans ?_
      rw [← Real.sqrt_sq (norm_nonneg ((a : H →L[ℂ] H) s)), ← Real.sqrt_sq (norm_nonneg ((b : H →L[ℂ] H) r))]
      exact mul_le_mul (Real.sqrt_le_sqrt (hdS a)) (Real.sqrt_le_sqrt (hdR b)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (by
      intro c a b
      simp only [β]
      congr 1; ext t
      have : (((c * b : A)) : H →L[ℂ] H) (ψ t) = (c : H →L[ℂ] H) ((b : H →L[ℂ] H) (ψ t)) := rfl
      rw [this, ← hcomm]
      have h2 : ((star c * a : A) : H →L[ℂ] H) (υ t) = (star (c : H →L[ℂ] H)) ((a : H →L[ℂ] H) (υ t)) := rfl
      rw [h2, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left])
  have hSA : S ∈ Set.centralizer (A : Set (H →L[ℂ] H)) := by
    rw [Set.mem_centralizer_iff]
    intro m hm
    exact (hS2 ⟨m, hm⟩).symm
  have := le_vf A s r S hSA hS1
  rw [hS3] at this
  simpa [β] using this

end Key

section Fid

lemma cent_zero (A : StarSubalgebra ℂ (H →L[ℂ] H)) :
    (0 : H →L[ℂ] H) ∈ Set.centralizer (A : Set (H →L[ℂ] H)) := by
  intro a ha; simp

instance vf_nonempty (A : StarSubalgebra ℂ (H →L[ℂ] H)) :
    Nonempty {x : (H →L[ℂ] H) // (x ∈ Set.centralizer (A : Set (H →L[ℂ] H))) ∧ ‖x‖ ≤ 1} :=
  ⟨⟨0, cent_zero A, by simp⟩⟩

lemma vf_nonneg (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v w : H) : 0 ≤ vectorFidelity A v w :=
  (norm_nonneg _).trans (le_vf A v w 0 (cent_zero A) (by simp))

lemma vf_le (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v w : H) : vectorFidelity A v w ≤ ‖v‖ * ‖w‖ := by
  refine ciSup_le fun x => ?_
  refine (norm_inner_le_norm _ _).trans ?_
  gcongr
  exact (x.val.le_opNorm w).trans (by simpa using mul_le_mul_of_nonneg_right x.2.2 (norm_nonneg w))

lemma norm_diff_le (x : H →L[ℂ] H) (hn : ‖x‖ ≤ 1) (v w v' w' : H) :
    ‖inner ℂ v (x w)‖ ≤ ‖inner ℂ v' (x w')‖ + (‖v - v'‖ * ‖w‖ + ‖v'‖ * ‖w - w'‖) := by
  have hx : ∀ y : H, ‖x y‖ ≤ ‖y‖ := fun y =>
    (x.le_opNorm y).trans (by simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg y))
  have e : inner ℂ v (x w) = inner ℂ v' (x w') + inner ℂ (v - v') (x w) + inner ℂ v' (x (w - w')) := by
    rw [map_sub, inner_sub_left, inner_sub_right]; ring
  calc ‖inner ℂ v (x w)‖ ≤ ‖inner ℂ v' (x w')‖ + ‖inner ℂ (v - v') (x w)‖ + ‖inner ℂ v' (x (w - w'))‖ := by
        rw [e]; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ _ := by
        have h1 : ‖inner ℂ (v - v') (x w)‖ ≤ ‖v - v'‖ * ‖w‖ :=
          (norm_inner_le_norm _ _).trans (by gcongr; exact hx w)
        have h2 : ‖inner ℂ v' (x (w - w'))‖ ≤ ‖v'‖ * ‖w - w'‖ :=
          (norm_inner_le_norm _ _).trans (by gcongr; exact hx _)
        linarith

lemma vf_lip (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v w v' w' : H) :
    vectorFidelity A v w ≤ vectorFidelity A v' w' + (‖v - v'‖ * ‖w‖ + ‖v'‖ * ‖w - w'‖) := by
  refine ciSup_le fun x => ?_
  refine (norm_diff_le x.val x.2.2 v w v' w').trans ?_
  gcongr
  exact le_vf A v' w' x.val x.2.1 x.2.2


lemma vf_cont (A : StarSubalgebra ℂ (H →L[ℂ] H)) {υ ψ : ℝ → H} (hυ : Continuous υ)
    (hψ : Continuous ψ) : Continuous (fun t => vectorFidelity A (υ t) (ψ t)) := by
  rw [continuous_iff_continuousAt]
  intro t0
  have hδ : Continuous (fun t => ‖υ t - υ t0‖ * ‖ψ t‖ + ‖υ t0‖ * ‖ψ t - ψ t0‖) := by fun_prop
  have hδ' : Continuous (fun t => ‖υ t0 - υ t‖ * ‖ψ t0‖ + ‖υ t‖ * ‖ψ t0 - ψ t‖) := by fun_prop
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    have h0 : (fun t => ‖υ t0 - υ t‖ * ‖ψ t0‖ + ‖υ t‖ * ‖ψ t0 - ψ t‖) t0 <
        vectorFidelity A (υ t0) (ψ t0) - a := by simp; linarith
    have := (hδ'.tendsto t0).eventually (gt_mem_nhds h0)
    filter_upwards [this] with t ht
    have := vf_lip A (υ t0) (ψ t0) (υ t) (ψ t)
    linarith
  · intro a ha
    have h0 : (fun t => ‖υ t - υ t0‖ * ‖ψ t‖ + ‖υ t0‖ * ‖ψ t - ψ t0‖) t0 <
        a - vectorFidelity A (υ t0) (ψ t0) := by simp; linarith
    have := (hδ.tendsto t0).eventually (gt_mem_nhds h0)
    filter_upwards [this] with t ht
    have := vf_lip A (υ t) (ψ t) (υ t0) (ψ t0)
    linarith


lemma exists_seq (A : StarSubalgebra ℂ (H →L[ℂ] H)) {υ ψ : ℝ → H} (hυ : Continuous υ)
    (hψ : Continuous ψ) :
    ∃ x : ℕ → (H →L[ℂ] H), (∀ n, x n ∈ Set.centralizer (A : Set (H →L[ℂ] H))) ∧ (∀ n, ‖x n‖ ≤ 1) ∧
      ∀ t, ∀ ε > 0, ∃ n, vectorFidelity A (υ t) (ψ t) < ‖inner ℂ (υ t) (x n (ψ t))‖ + ε := by
  have hsel : ∀ (q : ℚ) (m : ℕ), ∃ x : H →L[ℂ] H, x ∈ Set.centralizer (A : Set (H →L[ℂ] H)) ∧ ‖x‖ ≤ 1 ∧
      vectorFidelity A (υ q) (ψ q) - 1 / ((m : ℝ) + 1) < ‖inner ℂ (υ q) (x (ψ q))‖ := by
    intro q m
    have hlt : vectorFidelity A (υ q) (ψ q) - 1 / ((m : ℝ) + 1) < vectorFidelity A (υ q) (ψ q) := by
      have : (0:ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup hlt
    exact ⟨x.val, x.2.1, x.2.2, hx⟩
  choose xs hx1 hx2 hx3 using hsel
  let e := Denumerable.eqv (ℚ × ℕ)
  refine ⟨fun n => xs (e.symm n).1 (e.symm n).2, fun n => hx1 _ _, fun n => hx2 _ _, ?_⟩
  intro t ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  have hD1 : Continuous (fun t' => ‖υ t - υ t'‖ * ‖ψ t‖ + ‖υ t'‖ * ‖ψ t - ψ t'‖) := by fun_prop
  have hD2 : Continuous (fun t' => ‖υ t' - υ t‖ * ‖ψ t'‖ + ‖υ t‖ * ‖ψ t' - ψ t‖) := by fun_prop
  have hU : IsOpen {t' | (‖υ t - υ t'‖ * ‖ψ t‖ + ‖υ t'‖ * ‖ψ t - ψ t'‖) < ε / 3 ∧
      (‖υ t' - υ t‖ * ‖ψ t'‖ + ‖υ t‖ * ‖ψ t' - ψ t‖) < ε / 3} :=
    (isOpen_lt hD1 continuous_const).inter (isOpen_lt hD2 continuous_const)
  obtain ⟨q, hq1, hq2⟩ := Rat.denseRange_cast.exists_mem_open hU ⟨t, by simp; positivity⟩
  refine ⟨e (q, m), ?_⟩
  simp only [Equiv.symm_apply_apply]
  have h1 := vf_lip A (υ t) (ψ t) (υ q) (ψ q)
  have h2 := norm_diff_le (xs q m) (hx2 q m) (υ q) (ψ q) (υ t) (ψ t)
  have h3 := hx3 q m
  have : (1:ℝ) / ((m : ℝ) + 1) < ε / 3 := hm
  linarith


lemma exists_X (A : StarSubalgebra ℂ (H →L[ℂ] H)) {υ ψ : ℝ → H} (hυ : Continuous υ)
    (hψ : Continuous ψ) (x : ℕ → (H →L[ℂ] H))
    (hx1 : ∀ n, x n ∈ Set.centralizer (A : Set (H →L[ℂ] H))) (hx2 : ∀ n, ‖x n‖ ≤ 1) (N : ℕ) :
    ∃ (X : ℝ → H →L[ℂ] H) (m : ℝ → ℝ), (∀ t, X t ∈ Set.centralizer (A : Set (H →L[ℂ] H))) ∧
      (∀ t, ‖X t‖ ≤ 1) ∧
      (∀ p q : ℝ → H, Continuous p → Continuous q →
        Measurable (fun t => inner ℂ (p t) (X t (q t)))) ∧
      (∀ t, inner ℂ (υ t) (X t (ψ t)) = (m t : ℂ)) ∧
      (∀ t, ∀ j < N, ‖inner ℂ (υ t) (x j (ψ t))‖ ≤ m t) ∧ (∀ t, 0 ≤ m t) ∧
      (∀ t, m t ≤ vectorFidelity A (υ t) (ψ t)) := by
  induction N with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 0, fun t => cent_zero A, fun t => by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro p q _ _; simp
    · intro t; simp
    · intro t j hj; omega
    · intro t; exact le_rfl
    · intro t; exact vf_nonneg A _ _
  | succ N ih =>
    obtain ⟨X, m, hX1, hX2, hX3, hX4, hX5, hX6, hX7⟩ := ih
    set z : ℝ → ℂ := fun t => inner ℂ (υ t) (x N (ψ t)) with hz
    have hzc : Continuous z := by
      have := (x N).continuous.comp hψ
      exact hυ.inner this
    let u : ℝ → ℂ := fun t => (z t)⁻¹ * ((‖z t‖ : ℝ) : ℂ)
    have hu : Measurable u :=
      (hzc.measurable.inv).mul (Complex.measurable_ofReal.comp hzc.norm.measurable)
    have hm : Measurable m := by
      have h1 := hX3 υ ψ hυ hψ
      have : m = fun t => (inner ℂ (υ t) (X t (ψ t))).re := by
        ext t; rw [hX4 t]; simp
      rw [this]; exact Complex.measurable_re.comp h1
    have hS : MeasurableSet {t | m t < ‖z t‖} := measurableSet_lt hm hzc.norm.measurable
    have hun : ∀ t, ‖u t‖ ≤ 1 := by
      intro t
      by_cases h : z t = 0
      · simp [u, h]
      · simp only [u, norm_mul, norm_inv, Complex.norm_real, norm_norm]
        rw [inv_mul_cancel₀ (by simpa using h)]
    have huz : ∀ t, u t * z t = ((‖z t‖ : ℝ) : ℂ) := by
      intro t
      by_cases h : z t = 0
      · simp [u, h]
      · simp only [u]; field_simp
    have hzG : ∀ t, ‖z t‖ ≤ vectorFidelity A (υ t) (ψ t) := fun t => le_vf A _ _ _ (hx1 N) (hx2 N)
    classical
    refine ⟨fun t => if m t < ‖z t‖ then u t • x N else X t,
      fun t => if m t < ‖z t‖ then ‖z t‖ else m t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      dsimp only
      split_ifs
      · rw [Set.mem_centralizer_iff]
        intro m' hm'
        rw [mul_smul_comm, smul_mul_assoc, (Set.mem_centralizer_iff.1 (hx1 N)) m' hm']
      · exact hX1 t
    · intro t
      dsimp only
      split_ifs
      · rw [norm_smul]
        calc ‖u t‖ * ‖x N‖ ≤ 1 * 1 := mul_le_mul (hun t) (hx2 N) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · exact hX2 t
    · intro p q hp hq
      have : (fun t => inner ℂ (p t) ((fun t => if m t < ‖z t‖ then u t • x N else X t) t (q t))) =
          fun t => if m t < ‖z t‖ then u t * inner ℂ (p t) (x N (q t)) else inner ℂ (p t) (X t (q t)) := by
        ext t; dsimp only; split_ifs <;> simp [inner_smul_right]
      rw [this]
      exact Measurable.ite hS (hu.mul ((hp.inner ((x N).continuous.comp hq)).measurable)) (hX3 p q hp hq)
    · intro t
      dsimp only
      split_ifs with h
      · simp only [ContinuousLinearMap.smul_apply, inner_smul_right]
        exact huz t
      · exact hX4 t
    · intro t j hj
      dsimp only
      by_cases h : m t < ‖z t‖
      · rw [if_pos h]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact (hX5 t j hj).trans h.le
        · exact le_rfl
      · rw [if_neg h]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact hX5 t j hj
        · exact not_lt.1 h
    · intro t
      dsimp only
      split_ifs
      · exact norm_nonneg _
      · exact hX6 t
    · intro t
      dsimp only
      split_ifs
      · exact hzG t
      · exact hX7 t


lemma vfun_re (a : H →L[ℂ] H) (v : H) : (vectorFunctional v (star a * a)).re = ‖a v‖ ^ 2 := by
  rw [vectorFunctional, ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

lemma main_ineq (A : StarSubalgebra ℂ (H →L[ℂ] H)) (μ : Measure ℝ) (s r : H) {υ ψ : ℝ → H}
    (hυ : Continuous υ) (hψ : Continuous ψ)
    (hυ2 : Integrable (fun t => ‖υ t‖ ^ 2) μ) (hψ2 : Integrable (fun t => ‖ψ t‖ ^ 2) μ)
    (hdS : ∀ a : A, ∫ t, ‖(a : H →L[ℂ] H) (υ t)‖ ^ 2 ∂μ ≤ ‖(a : H →L[ℂ] H) s‖ ^ 2)
    (hdR : ∀ a : A, ∫ t, ‖(a : H →L[ℂ] H) (ψ t)‖ ^ 2 ∂μ ≤ ‖(a : H →L[ℂ] H) r‖ ^ 2) :
    Integrable (fun t => vectorFidelity A (υ t) (ψ t)) μ ∧
    (∫ t, vectorFidelity A (υ t) (ψ t) ∂μ) ≤ vectorFidelity A s r := by
  have hGc := vf_cont A hυ hψ
  have hGi : Integrable (fun t => vectorFidelity A (υ t) (ψ t)) μ := by
    refine Integrable.mono' (integrable_mul_norm hυ hψ hυ2 hψ2) hGc.aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (vf_nonneg A _ _)]
    exact vf_le A _ _
  refine ⟨hGi, ?_⟩
  obtain ⟨x, hx1, hx2, hx3⟩ := exists_seq A hυ hψ
  choose X m h1 h2 h3 h4 h5 h6 h7 using fun N => exists_X A hυ hψ x hx1 hx2 N
  have hm : ∀ N, Measurable (m N) := by
    intro N
    have : m N = fun t => (inner ℂ (υ t) (X N t (ψ t))).re := by
      ext t; rw [h4 N t]; simp
    rw [this]; exact Complex.measurable_re.comp (h3 N υ ψ hυ hψ)
  have hbound : ∀ N, ∫ t, m N t ∂μ ≤ vectorFidelity A s r := by
    intro N
    have := key_bound A s r hυ hψ hυ2 hψ2 hdS hdR (X N) (h1 N) (h2 N) (h3 N)
    have e : ∫ t, inner ℂ (υ t) (X N t (ψ t)) ∂μ = ((∫ t, m N t ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      congr 1; ext t; exact h4 N t
    rw [e, Complex.norm_real] at this
    exact (le_abs_self _).trans this |> fun h => by simpa using h
  refine le_of_tendsto' (tendsto_integral_of_dominated_convergence
    (fun t => vectorFidelity A (υ t) (ψ t)) (fun N => (hm N).aestronglyMeasurable) hGi
    (fun N => ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (h6 N t)]; exact h7 N t)
    (ae_of_all _ fun t => ?_)) hbound
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n0, hn0⟩ := hx3 t ε hε
  refine ⟨n0 + 1, fun n hn => ?_⟩
  have a1 := h5 n t n0 (by omega)
  have a2 := h7 n t
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Fid

end E374

open E374 in
theorem solution
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) (_form : StandardForm A)
    (s r : H) (hs : ‖s‖ = 1) (hr : ‖r‖ = 1)
    (upsilon psi : ℝ → H) (hUpsilon : Continuous upsilon) (hPsi : Continuous psi)
    (hUpsilonL2 : Integrable (fun t => ‖upsilon t‖ ^ 2) recoveryMeasure)
    (hPsiL2 : Integrable (fun t => ‖psi t‖ ^ 2) recoveryMeasure)
    (hDomSigma : ∀ a : A,
      (∫ t, (vectorFunctional (upsilon t) (star (a : (H →L[ℂ] H)) * a)).re
        ∂recoveryMeasure) ≤ (vectorFunctional s (star (a : (H →L[ℂ] H)) * a)).re)
    (hDomRho : ∀ a : A,
      (∫ t, (vectorFunctional (psi t) (star (a : (H →L[ℂ] H)) * a)).re
        ∂recoveryMeasure) ≤ (vectorFunctional r (star (a : (H →L[ℂ] H)) * a)).re) :
    Continuous (fun t => vectorFidelity A (upsilon t) (psi t)) ∧
    Integrable (fun t => vectorFidelity A (upsilon t) (psi t)) recoveryMeasure ∧
    (∫ t, vectorFidelity A (upsilon t) (psi t) ∂recoveryMeasure) ≤
      vectorFidelity A s r := by
  have hdS : ∀ a : A, ∫ t, ‖(a : H →L[ℂ] H) (upsilon t)‖ ^ 2 ∂recoveryMeasure ≤ ‖(a : H →L[ℂ] H) s‖ ^ 2 := by
    intro a
    have := hDomSigma a
    simpa only [vfun_re] using this
  have hdR : ∀ a : A, ∫ t, ‖(a : H →L[ℂ] H) (psi t)‖ ^ 2 ∂recoveryMeasure ≤ ‖(a : H →L[ℂ] H) r‖ ^ 2 := by
    intro a
    have := hDomRho a
    simpa only [vfun_re] using this
  obtain ⟨hi, hle⟩ := main_ineq A recoveryMeasure s r hUpsilon hPsi hUpsilonL2 hPsiL2 hdS hdR
  exact ⟨vf_cont A hUpsilon hPsi, hi, hle⟩
