-- Prove2me | solution 1 for SteeringCondExp.lemma_17
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:54:52.064169+00:00
-- url     : https://prove2.me/submissions/9f3d1af1-3872-4057-b6f6-6edd2025d9b1

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators

open scoped InnerProductSpace ComplexOrder

open SteeringCondExp

namespace L17Aux

section RN

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `⟪a u, b v⟫ = ⟪u, (a⋆ b) v⟫`. -/
theorem inner_map_map (a b : E →L[ℂ] E) (u v : E) :
    ⟪a u, b v⟫_ℂ = ⟪u, (star a * b) v⟫_ℂ := by
  rw [show (star a * b) v = star a (b v) from rfl, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

/-- `⟪a⋆ u, v⟫ = ⟪u, a v⟫`. -/
theorem inner_star_left (a : E →L[ℂ] E) (u v : E) : ⟪star a u, v⟫_ℂ = ⟪u, a v⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

omit [CompleteSpace E] in
theorem re_inner_self (y : E) : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
  have := inner_self_eq_norm_sq (𝕜 := ℂ) y
  simpa using this

omit [CompleteSpace E] in
theorem re_inner_self' {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (y : F) :
    (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
  have := inner_self_eq_norm_sq (𝕜 := ℂ) y
  simpa using this

omit [CompleteSpace E] in
theorem memℓp_two_of_summable {G : Type*} [NormedAddCommGroup G] {α : Type*} (f : α → G)
    (hf : Summable fun i => ‖f i‖ ^ 2) : Memℓp f 2 := by
  apply memℓp_gen
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hf

/-- The commutant Radon–Nikodym theorem for an ensemble whose average is a vector functional, for
any unital `*`-subalgebra `S ⊆ B(E)`. -/
theorem commutant_RN (S : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    {ι : Type} [Countable ι] (φ : ι → (E →L[ℂ] E) → ℂ) (ξ : ι → ℕ → E)
    (hξ : ∀ x, ∀ a ∈ S, HasSum (fun n => ⟪ξ x n, a (ξ x n)⟫_ℂ) (φ x a))
    (hsum : ∀ a ∈ S, HasSum (fun x => φ x a) ⟪Ω, a Ω⟫_ℂ) :
    ∃ t : ι → (E →L[ℂ] E), (∀ x, (t x).IsPositive) ∧ (∀ x, ∀ c ∈ S, c * t x = t x * c) ∧
      (∀ v, HasSum (fun x => t x v)
        ((cyclicSubspace (S : Set (E →L[ℂ] E)) Ω).starProjection v)) ∧
      (∀ x, ∀ a ∈ S, φ x a = ⟪Ω, a (t x Ω)⟫_ℂ) ∧
      (∀ x v, t x v ∈ cyclicSubspace (S : Set (E →L[ℂ] E)) Ω) := by
  -- basic facts
  have hstar : ∀ a ∈ S, star a ∈ S := fun a ha => star_mem ha
  have hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := fun a ha b hb => mul_mem ha hb
  have hone : (1 : E →L[ℂ] E) ∈ S := one_mem _
  -- per-term formula: `Σ_n ⟪a ξ, b ξ⟫ = φ x (a⋆ b)`
  have hpair : ∀ a ∈ S, ∀ b ∈ S, ∀ x,
      HasSum (fun n => ⟪a (ξ x n), b (ξ x n)⟫_ℂ) (φ x (star a * b)) := by
    intro a ha b hb x
    have := hξ x (star a * b) (hmul _ (hstar a ha) b hb)
    simpa only [inner_map_map] using this
  have hpairsum : ∀ a ∈ S, ∀ b ∈ S,
      HasSum (fun x => φ x (star a * b)) ⟪a Ω, b Ω⟫_ℂ := by
    intro a ha b hb
    have := hsum (star a * b) (hmul _ (hstar a ha) b hb)
    simpa only [inner_map_map] using this
  -- squared norms
  have hsq : ∀ a ∈ S, ∀ x, HasSum (fun n => ‖a (ξ x n)‖ ^ 2) (φ x (star a * a)).re := by
    intro a ha x
    have h := ((Complex.hasSum_iff _ _).mp (hpair a ha a ha x)).1
    simpa only [re_inner_self] using h
  have hsqsum : ∀ a ∈ S, HasSum (fun x => (φ x (star a * a)).re) (‖a Ω‖ ^ 2) := by
    intro a ha
    have h := ((Complex.hasSum_iff _ _).mp (hpairsum a ha a ha)).1
    simpa only [re_inner_self] using h
  -- the inner ℓ²-vectors and the big vector
  have hmem1 : ∀ a ∈ S, ∀ x, Memℓp (fun n => a (ξ x n)) 2 := fun a ha x =>
    memℓp_two_of_summable _ (hsq a ha x).summable
  have hin1 : ∀ a (ha : a ∈ S) b (hb : b ∈ S) x,
      ⟪(⟨fun n => a (ξ x n), hmem1 a ha x⟩ : lp (fun _ : ℕ => E) 2),
        (⟨fun n => b (ξ x n), hmem1 b hb x⟩ : lp (fun _ : ℕ => E) 2)⟫_ℂ = φ x (star a * b) :=
    fun a ha b hb x => (lp.hasSum_inner _ _).unique (hpair a ha b hb x)
  have hmem2 : ∀ a (ha : a ∈ S), Memℓp (fun x =>
      (⟨fun n => a (ξ x n), hmem1 a ha x⟩ : lp (fun _ : ℕ => E) 2)) 2 := by
    intro a ha
    apply memℓp_two_of_summable
    refine (hsqsum a ha).summable.congr (fun x => ?_)
    rw [← re_inner_self, hin1 a ha a ha x]
  obtain ⟨W, hW⟩ : ∃ W : ↥S →ₗ[ℂ] lp (fun _ : ι => lp (fun _ : ℕ => E) 2) 2,
      ∀ a x n, ((W a : ∀ x, lp (fun _ : ℕ => E) 2) x : ℕ → E) n = (a : E →L[ℂ] E) (ξ x n) := by
    refine ⟨{ toFun := fun a => ⟨fun x => ⟨fun n => (a : E →L[ℂ] E) (ξ x n), hmem1 a a.2 x⟩,
                hmem2 a a.2⟩
              map_add' := ?_, map_smul' := ?_ }, fun a x n => rfl⟩
    · intro a b
      refine lp.ext (funext fun x => lp.ext (funext fun n => ?_))
      simp only [Pi.add_apply, lp.coeFn_add]
      simp
    · intro c a
      refine lp.ext (funext fun x => lp.ext (funext fun n => ?_))
      simp
  have hWx : ∀ (a b : ↥S) x,
      ⟪(W a) x, (W b) x⟫_ℂ = φ x (star (a : E →L[ℂ] E) * b) := by
    intro a b x
    have h := lp.hasSum_inner (𝕜 := ℂ) ((W a) x) ((W b) x)
    simp only [hW] at h
    exact h.unique (hpair _ a.2 _ b.2 x)
  have hW2 : ∀ a b : ↥S,
      ⟪W a, W b⟫_ℂ = ⟪(a : E →L[ℂ] E) Ω, (b : E →L[ℂ] E) Ω⟫_ℂ := by
    intro a b
    have h := lp.hasSum_inner (𝕜 := ℂ) (W a) (W b)
    simp only [hWx] at h
    exact h.unique (hpairsum _ a.2 _ b.2)
  -- the cyclic subspace `K = [AΩ]`
  set K : Submodule ℂ E := cyclicSubspace (S : Set (E →L[ℂ] E)) Ω with hK
  have hKdef : K = (Submodule.span ℂ ((fun a : E →L[ℂ] E => a Ω) '' (S : Set (E →L[ℂ] E)))).topologicalClosure := rfl
  have hAK : ∀ a ∈ S, a Ω ∈ K := fun a ha => by
    rw [hKdef]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  have hKclosed : IsClosed (K : Set E) := by
    rw [hKdef]; exact Submodule.isClosed_topologicalClosure _
  have hKinv : ∀ c ∈ S, ∀ k ∈ K, c k ∈ K := by
    intro c hc
    have : K ≤ K.comap (c : E →ₗ[ℂ] E) := by
      conv_lhs => rw [hKdef]
      apply Submodule.topologicalClosure_minimal
      · rw [Submodule.span_le]
        rintro _ ⟨a, ha, rfl⟩
        exact hAK (c * a) (hmul c hc a ha)
      · exact hKclosed.preimage c.continuous
    exact fun k hk => this hk
  have hKperp : ∀ c ∈ S, ∀ w ∈ Kᗮ, c w ∈ Kᗮ := by
    intro c hc w hw
    rw [Submodule.mem_orthogonal]
    intro k hk
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
    exact Submodule.inner_right_of_mem_orthogonal (hKinv _ (hstar c hc) k hk) hw
  -- the dense subspace `AΩ + K^⊥` and the map `e`
  obtain ⟨e, he⟩ : ∃ e : (↥S × ↥Kᗮ) →ₗ[ℂ] E,
      ∀ z, e z = (z.1 : E →L[ℂ] E) Ω + (z.2 : E) := by
    refine ⟨{ toFun := fun z => (z.1 : E →L[ℂ] E) Ω + (z.2 : E)
              map_add' := ?_, map_smul' := ?_ }, fun z => rfl⟩
    · intro z z'
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
      rw [show ((z.1 + z'.1 : ↥S) : E →L[ℂ] E) = (z.1 : E →L[ℂ] E) + z'.1 from rfl,
        ContinuousLinearMap.add_apply]
      abel
    · intro c z
      simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply]
      rw [show ((c • z.1 : ↥S) : E →L[ℂ] E) = c • (z.1 : E →L[ℂ] E) from rfl,
        ContinuousLinearMap.smul_apply, smul_add]
  have hdense : DenseRange e := by
    have hcl : (LinearMap.range e).topologicalClosure = ⊤ := by
      rw [eq_top_iff, ← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := K)]
      apply sup_le
      · conv_lhs => rw [hKdef]
        apply Submodule.topologicalClosure_mono
        rw [Submodule.span_le]
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨(⟨a, ha⟩, 0), by simp [he]⟩
      · intro w hw
        apply Submodule.le_topologicalClosure
        exact ⟨(0, ⟨w, hw⟩), by simp [he]⟩
    have := Submodule.dense_iff_topologicalClosure_eq_top.mpr hcl
    rwa [LinearMap.coe_range] at this
  have hbound : ∀ z, ‖W z.1‖ ≤ 1 * ‖e z‖ := by
    rintro ⟨a, w⟩
    rw [he, one_mul]
    have h1 : ‖W a‖ ^ 2 = ‖(a : E →L[ℂ] E) Ω‖ ^ 2 := by
      rw [← re_inner_self, hW2, re_inner_self]
    have horth : ⟪(a : E →L[ℂ] E) Ω, (w : E)⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (hAK _ a.2) w.2
    have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    have h3 := norm_nonneg (W a)
    have h4 := norm_nonneg ((a : E →L[ℂ] E) Ω + (w : E))
    have h5 := norm_nonneg (w : E)
    nlinarith
  obtain ⟨V, hV⟩ : ∃ V : E →L[ℂ] lp (fun _ : ι => lp (fun _ : ℕ => E) 2) 2,
      ∀ z, V (e z) = W z.1 :=
    ⟨LinearMap.extendOfNorm (W ∘ₗ LinearMap.fst ℂ _ _) e,
      fun z => LinearMap.extendOfNorm_eq hdense ⟨1, hbound⟩ z⟩
  have hVe : ∀ (a : ↥S) (w : ↥Kᗮ), V ((a : E →L[ℂ] E) Ω + (w : E)) = W a := by
    intro a w
    have := hV (a, w)
    rwa [he] at this
  have hVa : ∀ (a : E →L[ℂ] E) (ha : a ∈ S), V (a Ω) = W ⟨a, ha⟩ := by
    intro a ha
    have := hVe ⟨a, ha⟩ 0
    simpa using this
  -- `V⋆V = p`
  have hVV : ∀ u v : E, ⟪V u, V v⟫_ℂ = ⟪u, K.starProjection v⟫_ℂ := by
    intro u v
    refine hdense.induction_on₂ (p := fun u v => ⟪V u, V v⟫_ℂ = ⟪u, K.starProjection v⟫_ℂ) ?_ ?_ u v
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rintro ⟨a, w⟩ ⟨b, w'⟩
      rw [hV (a, w), hV (b, w'), he, he]
      dsimp only
      rw [hW2, map_add, Submodule.starProjection_eq_self_iff.mpr (hAK _ b.2),
        (Submodule.starProjection_apply_eq_zero_iff (K := K)).mpr w'.2, add_zero, inner_add_left,
        Submodule.inner_left_of_mem_orthogonal (hAK _ b.2) w.2, add_zero]
  -- the operators `t_x`
  classical
  set Sx : ι → E →L[ℂ] lp (fun _ : ℕ => E) 2 :=
    fun x => (lp.evalCLM ℂ (fun _ : ι => lp (fun _ : ℕ => E) 2) 2 x).comp V with hSxdef
  have hSapp : ∀ x u, Sx x u = (V u) x := fun x u => rfl
  set t : ι → E →L[ℂ] E := fun x => (ContinuousLinearMap.adjoint (Sx x)).comp (Sx x) with htdef
  have ht_inner : ∀ x u v, ⟪u, t x v⟫_ℂ = ⟪(V u) x, (V v) x⟫_ℂ := by
    intro x u v
    simp only [htdef, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      hSapp]
  have ht_pos : ∀ x, (t x).IsPositive := fun x =>
    ContinuousLinearMap.isPositive_adjoint_comp_self (Sx x)
  have hSadj : ∀ x z, ContinuousLinearMap.adjoint (Sx x) z = ContinuousLinearMap.adjoint V
      (lp.single 2 x z) := by
    intro x z
    refine ext_inner_left ℂ fun u => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      lp.inner_single_right, hSapp]
  have hsum_t : ∀ v, HasSum (fun x => t x v) (K.starProjection v) := by
    intro v
    have h1 := lp.hasSum_single (E := fun _ : ι => lp (fun _ : ℕ => E) 2) ENNReal.ofNat_ne_top (V v)
    have h2 := h1.mapL (ContinuousLinearMap.adjoint V)
    have h3 : ContinuousLinearMap.adjoint V (V v) = K.starProjection v := by
      refine ext_inner_left ℂ fun u => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, hVV]
    rw [h3] at h2
    convert h2 using 1
    funext x
    simp only [htdef, ContinuousLinearMap.comp_apply, hSadj, hSapp]
  -- `t_x ∈ S'`
  have hform : ∀ c ∈ S, ∀ x (u v : E),
      ⟪(V u) x, (V (c v)) x⟫_ℂ = ⟪(V (star c u)) x, (V v) x⟫_ℂ := by
    intro c hc x u v
    refine hdense.induction_on₂
      (p := fun u v => ⟪(V u) x, (V (c v)) x⟫_ℂ = ⟪(V (star c u)) x, (V v) x⟫_ℂ) ?_ ?_ u v
    · have hev : Continuous fun y : lp (fun _ : ι => lp (fun _ : ℕ => E) 2) 2 => y x :=
        (lp.evalCLM ℂ (fun _ : ι => lp (fun _ : ℕ => E) 2) 2 x).continuous
      refine isClosed_eq ?_ ?_
      · exact ((hev.comp V.continuous).comp continuous_fst).inner
          ((hev.comp V.continuous).comp (c.continuous.comp continuous_snd))
      · exact ((hev.comp V.continuous).comp ((star c).continuous.comp continuous_fst)).inner
          ((hev.comp V.continuous).comp continuous_snd)
    · rintro ⟨a, w⟩ ⟨b, w'⟩
      rw [he, he]
      dsimp only
      have e1 : c ((b : E →L[ℂ] E) Ω + (w' : E)) =
          ((⟨c * b, hmul c hc _ b.2⟩ : ↥S) : E →L[ℂ] E) Ω +
            ((⟨c w', hKperp c hc _ w'.2⟩ : ↥Kᗮ) : E) := by
        simp [map_add]
      have e2 : star c ((a : E →L[ℂ] E) Ω + (w : E)) =
          ((⟨star c * a, hmul _ (hstar c hc) _ a.2⟩ : ↥S) : E →L[ℂ] E) Ω +
            ((⟨star c w, hKperp _ (hstar c hc) _ w.2⟩ : ↥Kᗮ) : E) := by
        simp [map_add]
      rw [e1, e2, hVe, hVe, hVe, hVe, hWx, hWx]
      congr 1
      simp only [star_mul, star_star, mul_assoc]
  have hcomm_t : ∀ c ∈ S, ∀ x, c * t x = t x * c := by
    intro c hc x
    ext v
    refine ext_inner_left ℂ fun u => ?_
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ht_inner, ht_inner, hform c hc]
  have hV1 : V Ω = W ⟨1, hone⟩ := by simpa using hVa 1 hone
  have hVK : ∀ y, ContinuousLinearMap.adjoint V y ∈ K := by
    intro y
    rw [← Submodule.orthogonal_orthogonal K, Submodule.mem_orthogonal]
    intro u hu
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hu0 : V u = 0 := by
      have := hVe 0 ⟨u, hu⟩
      simpa using this
    rw [hu0, inner_zero_left]
  refine ⟨t, ht_pos, fun x c hc => hcomm_t c hc x, hsum_t, fun x a ha => ?_, fun x v => ?_⟩
  · symm
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ht_inner, hVa _ (hstar a ha), hV1, hWx]
    simp
  · show (ContinuousLinearMap.adjoint (Sx x)) (Sx x v) ∈ K
    rw [hSadj]
    exact hVK _

/-- square root of a positive operator supported under a projection and commuting with a set -/
theorem sqrt_lemma (t pt : E →L[ℂ] E) (ht : t.IsPositive) (hpt2 : pt * pt = pt)
    (hpts : star pt = pt) (hpt_t : pt * t = t) (ht_pt : t * pt = t) :
    ∃ s : E →L[ℂ] E, s * s = t ∧ star s = s ∧ pt * s = s ∧
      (∀ c : E →L[ℂ] E, c * t = t * c → s * c = c * s) := by
  have ht0 : 0 ≤ t := (ContinuousLinearMap.nonneg_iff_isPositive _).mpr ht
  set s := CFC.sqrt t with hsdef
  have hss : s * s = t := CFC.sqrt_mul_sqrt_self t ht0
  have hssa : star s = s := (CFC.sqrt_nonneg t).isSelfAdjoint.star_eq
  have hcomm : ∀ c : E →L[ℂ] E, c * t = t * c → s * c = c * s := fun c hc =>
    (Commute.cfcₙ_nnreal (show Commute t c from hc.symm) NNReal.sqrt).eq
  have hc : Commute t pt := by
    show t * pt = pt * t
    rw [ht_pt, hpt_t]
  have hsc : Commute s pt := hc.cfcₙ_nnreal NNReal.sqrt
  set D := s - pt * s with hD
  have hDs : star D = D := by
    rw [hD, star_sub, star_mul, hssa, hpts, hsc.eq]
  have hDD : star D * D = 0 := by
    rw [hDs, hD]
    have e1 : pt * s * (pt * s) = pt * pt * (s * s) := by
      calc pt * s * (pt * s) = pt * (s * pt) * s := by noncomm_ring
        _ = pt * (pt * s) * s := by rw [hsc.eq]
        _ = pt * pt * (s * s) := by noncomm_ring
    have e2 : s * (pt * s) = pt * (s * s) := by rw [← mul_assoc, hsc.eq, mul_assoc]
    calc (s - pt * s) * (s - pt * s)
        = s * s - s * (pt * s) - pt * (s * s) + pt * s * (pt * s) := by noncomm_ring
      _ = 0 := by
          rw [e2, e1, hpt2, hss, hpt_t]
          abel
  have h0 := (CStarRing.star_mul_self_eq_zero_iff D).mp hDD
  rw [hD, sub_eq_zero] at h0
  exact ⟨s, hss, hssa, h0.symm, hcomm⟩

end RN

section Amp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- squared norms of an `ℓ²` vector are summable with sum `‖v‖²` -/
theorem lp_hasSum_sq (v : lp (fun _ : ℕ => H) 2) : HasSum (fun k => ‖v k‖ ^ 2) (‖v‖ ^ 2) := by
  have h := ((Complex.hasSum_iff _ _).mp (lp.hasSum_inner (𝕜 := ℂ) v v)).1
  simpa only [re_inner_self'] using h

theorem amp_memℓp (a : H →L[ℂ] H) (v : lp (fun _ : ℕ => H) 2) :
    Memℓp (fun k => a (v k)) 2 := by
  apply memℓp_two_of_summable
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_)
    ((lp_hasSum_sq v).summable.mul_left (‖a‖ ^ 2))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (a.le_opNorm _) 2

/-- the amplification `a ↦ a ⊗ 1` on `ℓ²(ℕ, H)` -/
noncomputable def ampL (a : H →L[ℂ] H) : lp (fun _ : ℕ => H) 2 →L[ℂ] lp (fun _ : ℕ => H) 2 :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun k => a (v k), amp_memℓp a v⟩
      map_add' := fun v w => lp.ext (funext fun k => by simp; rfl)
      map_smul' := fun c v => lp.ext (funext fun k => by simp) }
    ‖a‖ (fun v => by
      have h1 := lp_hasSum_sq (⟨fun k => a (v k), amp_memℓp a v⟩ : lp (fun _ : ℕ => H) 2)
      have h2 := (lp_hasSum_sq v).mul_left (‖a‖ ^ 2)
      have hle : ‖(⟨fun k => a (v k), amp_memℓp a v⟩ : lp (fun _ : ℕ => H) 2)‖ ^ 2 ≤
          ‖a‖ ^ 2 * ‖v‖ ^ 2 := by
        refine hasSum_le (fun k => ?_) h1 h2
        show ‖a (v k)‖ ^ 2 ≤ ‖a‖ ^ 2 * ‖v k‖ ^ 2
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (a.le_opNorm _) 2
      have := mul_nonneg (norm_nonneg a) (norm_nonneg v)
      show ‖(⟨fun k => a (v k), amp_memℓp a v⟩ : lp (fun _ : ℕ => H) 2)‖ ≤ ‖a‖ * ‖v‖
      nlinarith [norm_nonneg (⟨fun k => a (v k), amp_memℓp a v⟩ : lp (fun _ : ℕ => H) 2)])

theorem ampL_apply (a : H →L[ℂ] H) (v : lp (fun _ : ℕ => H) 2) (k : ℕ) :
    (ampL a v) k = a (v k) := rfl

theorem ampL_star (a : H →L[ℂ] H) : ampL (star a) = star (ampL a) := by
  rw [show star (ampL a) = ContinuousLinearMap.adjoint (ampL a) from
    ContinuousLinearMap.star_eq_adjoint _, ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (ampL (star a) v) w
  have h2 := lp.hasSum_inner (𝕜 := ℂ) v (ampL a w)
  simp only [ampL_apply, inner_star_left] at h1 h2
  exact h1.unique h2

/-- the amplification as a `⋆`-algebra homomorphism -/
noncomputable def ampHom (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    (H →L[ℂ] H) →⋆ₐ[ℂ] (lp (fun _ : ℕ => H) 2 →L[ℂ] lp (fun _ : ℕ => H) 2) where
  toFun := ampL
  map_one' := ContinuousLinearMap.ext fun v => lp.ext (funext fun k => rfl)
  map_mul' a b := ContinuousLinearMap.ext fun v => lp.ext (funext fun k => rfl)
  map_zero' := ContinuousLinearMap.ext fun v => lp.ext (funext fun k => rfl)
  map_add' a b := ContinuousLinearMap.ext fun v => lp.ext (funext fun k => rfl)
  commutes' c := ContinuousLinearMap.ext fun v => lp.ext (funext fun k => by
    simp [ampL_apply, Algebra.algebraMap_eq_smul_one])
  map_star' a := ampL_star a

theorem ampHom_apply (a : H →L[ℂ] H) (v : lp (fun _ : ℕ => H) 2) (k : ℕ) :
    (ampHom H a v) k = a (v k) := rfl

theorem ampHom_single (a : H →L[ℂ] H) (u : H) :
    ampHom H a (lp.single 2 0 u) = lp.single 2 0 (a u) := by
  refine lp.ext (funext fun k => ?_)
  rw [ampHom_apply, lp.single_apply, lp.single_apply]
  by_cases h : k = 0
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem ampHom_injective : Function.Injective (ampHom H) := by
  intro a b h
  ext u
  have := congrArg (fun T => (T (lp.single 2 0 u)) 0) h
  simp only [ampHom_single, lp.single_apply_self] at this
  exact this

end Amp

section Supp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- A closed span is invariant under a continuous linear map that maps the generators into it. -/
theorem closure_span_invariant (G : Set H) (y : H →L[ℂ] H)
    (hG : ∀ g ∈ G, y g ∈ (Submodule.span ℂ G).topologicalClosure) :
    ∀ k ∈ (Submodule.span ℂ G).topologicalClosure, y k ∈ (Submodule.span ℂ G).topologicalClosure := by
  have : (Submodule.span ℂ G).topologicalClosure ≤
      ((Submodule.span ℂ G).topologicalClosure).comap (y : H →ₗ[ℂ] H) := by
    apply Submodule.topologicalClosure_minimal
    · rw [Submodule.span_le]
      intro g hg
      exact hG g hg
    · exact (Submodule.isClosed_topologicalClosure _).preimage y.continuous
  exact fun k hk => this hk

omit [CompleteSpace H] in
/-- A closed span is contained in a closed submodule containing the generators. -/
theorem closure_span_le (G : Set H) (T : Submodule ℂ H) (hT : IsClosed (T : Set H))
    (hG : G ⊆ T) : (Submodule.span ℂ G).topologicalClosure ≤ T :=
  Submodule.topologicalClosure_minimal _ ((Submodule.span_le).mpr hG) hT

/-- The projection onto a closed subspace invariant under the commutant lies in the algebra. -/
theorem starProjection_mem (S : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection]
    (hK : ∀ y ∈ S.commutant, ∀ k ∈ K, y k ∈ K) : K.starProjection ∈ S := by
  rw [VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection S]
  intro y hy
  rw [Submodule.range_starProjection, Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  exact hK y hy

/-- The projection onto a closed subspace invariant under the algebra lies in the commutant. -/
theorem starProjection_mem_commutant (S : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection]
    (hK : ∀ y ∈ S, ∀ k ∈ K, y k ∈ K) : K.starProjection ∈ S.commutant := by
  apply starProjection_mem
  rw [VonNeumannAlgebra.commutant_commutant]
  exact hK


/-- the null span is invariant under the commutant -/
theorem nullSpan_invariant (S : VonNeumannAlgebra H) (null : (H →L[ℂ] H) → Prop)
    (z : H →L[ℂ] H) (hz : z ∈ S.commutant) :
    ∀ m ∈ nullSpan (S : Set (H →L[ℂ] H)) null, z m ∈ nullSpan (S : Set (H →L[ℂ] H)) null := by
  have : nullSpan (S : Set (H →L[ℂ] H)) null ≤
      (nullSpan (S : Set (H →L[ℂ] H)) null).comap (z : H →ₗ[ℂ] H) := by
    unfold nullSpan
    apply iSup₂_le
    intro q hq
    rintro _ ⟨u, rfl⟩
    have hzq : q * z = z * q := VonNeumannAlgebra.mem_commutant_iff.mp hz q hq.1
    simp only [Submodule.mem_comap, ContinuousLinearMap.coe_coe]
    have : z (q u) = q (z u) := by
      show (z * q) u = (q * z) u
      rw [hzq]
    rw [this]
    exact (le_iSup₂ (f := fun (q : H →L[ℂ] H) (_ : q ∈ (S : Set (H →L[ℂ] H)) ∧ IsStarProjection q ∧ null q) =>
      LinearMap.range (q : H →ₗ[ℂ] H)) q hq) ⟨z u, rfl⟩
  exact fun m hm => this hm

/-- the support projection of a functional lies in the algebra -/
theorem supp_mem (S : VonNeumannAlgebra H) (φ : (H →L[ℂ] H) → ℂ) :
    supp (S : Set (H →L[ℂ] H)) φ ∈ S := by
  unfold supp suppSubspace
  apply starProjection_mem
  intro y hy k hk
  rw [Submodule.mem_orthogonal] at hk ⊢
  intro m hm
  rw [← inner_star_left]
  exact hk _ (nullSpan_invariant S _ (star y) (star_mem hy) m hm)

/-- the vectors of a normal representation of `φ` lie in the range of `supp φ` -/
theorem supp_vec (S : VonNeumannAlgebra H) (φ : (H →L[ℂ] H) → ℂ) (η : ℕ → H)
    (hη : ∀ a ∈ (S : Set (H →L[ℂ] H)), HasSum (fun n => ⟪η n, a (η n)⟫_ℂ) (φ a)) (n : ℕ) :
    supp (S : Set (H →L[ℂ] H)) φ (η n) = η n := by
  unfold supp
  rw [Submodule.starProjection_eq_self_iff]
  unfold suppSubspace
  rw [Submodule.mem_orthogonal]
  intro m hm
  have hle : nullSpan (S : Set (H →L[ℂ] H)) (fun q => φ q = 0) ≤
      LinearMap.ker ((innerSL ℂ (η n)) : H →ₗ[ℂ] ℂ) := by
    unfold nullSpan
    apply iSup₂_le
    rintro q ⟨hqS, hqP, hq0⟩
    rintro _ ⟨u, rfl⟩
    -- `q η_k = 0` for all `k`
    have hqs : star q = q := hqP.isSelfAdjoint.star_eq
    have hqq : q * q = q := hqP.isIdempotentElem.eq
    have hsum := hη q hqS
    rw [hq0] at hsum
    have hterm : ∀ k, ⟪η k, q (η k)⟫_ℂ = ((‖q (η k)‖ ^ 2 : ℝ) : ℂ) := by
      intro k
      calc ⟪η k, q (η k)⟫_ℂ = ⟪η k, q (q (η k))⟫_ℂ := by
            rw [← ContinuousLinearMap.mul_apply, hqq]
        _ = ⟪q (η k), q (η k)⟫_ℂ := by rw [← inner_star_left, hqs]
        _ = ((‖q (η k)‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    simp only [hterm] at hsum
    have hsumR : HasSum (fun k => ‖q (η k)‖ ^ 2) 0 := by
      have := (Complex.hasSum_iff _ _).mp hsum
      simpa only [Complex.ofReal_re, Complex.zero_re] using this.1
    have hn0 : ‖q (η n)‖ ^ 2 = 0 := by
      apply le_antisymm
      · exact le_hasSum hsumR n (fun j _ => sq_nonneg _)
      · exact sq_nonneg _
    have hqn : q (η n) = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hn0
      exact norm_eq_zero.mp this
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    rw [← inner_star_left, hqs, hqn, inner_zero_left]
  have := hle hm
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply] at this
  rw [← inner_conj_symm, this, map_zero]


end Supp

end L17Aux

open L17Aux in
/-- Lemma 17 (arXiv:2608.10783v1, p. 17): let `A, B` be commuting factors on `H`, `ω` a normal
state on `B(H)` and `p = supp(ω_B) ∈ B`. Then `B` can steer `A` relative to `ω` on `H` iff
`pBp` can steer `Ap` relative to `ω` on `pH`. (Algebras on `pH` are encoded as operators
`x = pxp` on `H`, with unit `p`.) -/
theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A B : VonNeumannAlgebra H) (hAB : A ≤ B.commutant) (hA : IsFactor A) (hB : IsFactor B)
    (ω : (H →L[ℂ] H) → ℂ) (hω : IsNormalStateOn Set.univ 1 ω) :
    CanSteer (B : Set (H →L[ℂ] H)) (A : Set (H →L[ℂ] H)) 1 ω ↔
      CanSteer (cornerSet (supp (B : Set (H →L[ℂ] H)) ω) B)
        (rightCut A (supp (B : Set (H →L[ℂ] H)) ω)) (supp (B : Set (H →L[ℂ] H)) ω) ω := by
  obtain ⟨⟨η, hηs, hη⟩, hω1⟩ := hω
  have hη' : ∀ a, HasSum (fun n => ⟪η n, a (η n)⟫_ℂ) (ω a) := fun a => hη a (Set.mem_univ a)
  have hω_eq : ∀ a b : H →L[ℂ] H, (∀ n, ⟪η n, a (η n)⟫_ℂ = ⟪η n, b (η n)⟫_ℂ) → ω a = ω b := by
    intro a b h
    have hb := hη' b
    rw [show (fun n => ⟪η n, b (η n)⟫_ℂ) = fun n => ⟪η n, a (η n)⟫_ℂ from
      funext fun n => (h n).symm] at hb
    exact (hη' a).unique hb
  set p := supp (B : Set (H →L[ℂ] H)) ω with hpdef
  have hpB : p ∈ B := supp_mem B ω
  have hp : IsStarProjection p := by
    rw [hpdef]; unfold supp; exact isStarProjection_starProjection
  have hps : star p = p := hp.isSelfAdjoint.star_eq
  have hp2 : p * p = p := hp.isIdempotentElem.eq
  have hpη : ∀ n, p (η n) = η n := supp_vec B ω η (fun a _ => hη' a)
  have hpA : p ∈ A.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro g hg
    exact (VonNeumannAlgebra.mem_commutant_iff.mp (hAB hg) p hpB).symm
  have hcommA : ∀ a ∈ A, a * p = p * a := fun a ha =>
    VonNeumannAlgebra.mem_commutant_iff.mp hpA a ha
  have hinner_p : ∀ n (u : H), ⟪η n, p u⟫_ℂ = ⟪η n, u⟫_ℂ := by
    intro n u
    rw [← inner_star_left, hps, hpη]
  have hωap : ∀ a ∈ A, ω (a * p) = ω a := by
    intro a ha
    apply hω_eq
    intro n
    show ⟪η n, a (p (η n))⟫_ℂ = ⟪η n, a (η n)⟫_ℂ
    rw [hpη]
  have hpnorm : ∀ u : H, ‖p u‖ ≤ ‖u‖ := by
    intro u; rw [hpdef]; unfold supp
    exact Submodule.norm_starProjection_apply_le _ _
  constructor
  · -- `B` steers `A` ⇒ `pBp` steers `Ap`
    intro hL ι _ ψ hens
    obtain ⟨hψn, hψs⟩ := hens
    have hφn : ∀ x, IsNormalPosOn (A : Set (H →L[ℂ] H)) (fun a => ψ x (a * p)) := by
      intro x
      obtain ⟨ξ, hξs, hξ⟩ := hψn x
      refine ⟨fun n => p (ξ n), ?_, fun a ha => ?_⟩
      · refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) hξs
        exact pow_le_pow_left₀ (norm_nonneg _) (hpnorm _) 2
      · have h := hξ (a * p) ⟨a, ha, rfl⟩
        show HasSum (fun n => ⟪p (ξ n), a (p (ξ n))⟫_ℂ) (ψ x (a * p))
        convert h using 1
        funext n
        show ⟪p (ξ n), a (p (ξ n))⟫_ℂ = ⟪ξ n, a (p (ξ n))⟫_ℂ
        have e : a (p (ξ n)) = p (a (p (ξ n))) := by
          show (a * p) (ξ n) = (p * (a * p)) (ξ n)
          rw [hcommA a ha, ← mul_assoc, hp2]
        calc ⟪p (ξ n), a (p (ξ n))⟫_ℂ = ⟪star p (ξ n), a (p (ξ n))⟫_ℂ := by rw [hps]
          _ = ⟪ξ n, p (a (p (ξ n)))⟫_ℂ := by rw [inner_star_left]
          _ = ⟪ξ n, a (p (ξ n))⟫_ℂ := by rw [← e]
    have hφs : ∀ a ∈ (A : Set (H →L[ℂ] H)), HasSum (fun x => ψ x (a * p)) (ω a) := by
      intro a ha
      rw [← hωap a ha]
      exact hψs _ ⟨a, ha, rfl⟩
    obtain ⟨b, ⟨hbB, hbs⟩, hsteer⟩ := hL ι (fun x a => ψ x (a * p)) ⟨hφn, hφs⟩
    refine ⟨fun x => p * b x * p, ⟨fun x => ⟨⟨b x, (hbB x).1, rfl⟩, ?_⟩, fun v => ?_⟩,
      fun x y hy => ?_⟩
    · show 0 ≤ p * b x * p
      have := star_left_conjugate_nonneg (hbB x).2 p
      rwa [hps] at this
    · show HasSum (fun x => (p * b x * p) v) (p v)
      have h := (hbs (p v)).mapL p
      simp only [ContinuousLinearMap.one_apply] at h
      convert h using 1
      · funext x; rfl
      · show p v = p (p v)
        rw [← ContinuousLinearMap.mul_apply, hp2]
    · obtain ⟨a, ha, rfl⟩ := hy
      have h : ψ x (a * p) = ω (a * b x) := hsteer x a ha
      show ψ x (a * p) = ω (a * p * (p * b x * p))
      rw [h]
      apply hω_eq
      intro n
      show ⟪η n, a (b x (η n))⟫_ℂ = ⟪η n, a (p (p (b x (p (η n)))))⟫_ℂ
      have e1 : p (p (b x (p (η n)))) = p (b x (η n)) := by
        rw [hpη, ← ContinuousLinearMap.mul_apply p p, hp2]
      have e2 : a (p (b x (η n))) = p (a (b x (η n))) := by
        show (a * p) (b x (η n)) = (p * a) (b x (η n))
        rw [hcommA a ha]
      rw [e1, e2, hinner_p]
  · -- `pBp` steers `Ap` ⇒ `B` steers `A`
    intro hR ι _ φ hens
    obtain ⟨hφn, hφs⟩ := hens
    choose ξ _hξs hξ using hφn
    -- the amplified space and vector
    have hηmem : Memℓp η 2 := memℓp_two_of_summable η hηs
    set ηt : (lp (fun _ : ℕ => H) 2) := ⟨η, hηmem⟩ with hηtdef
    set S : StarSubalgebra ℂ ((lp (fun _ : ℕ => H) 2) →L[ℂ] (lp (fun _ : ℕ => H) 2)) := A.toStarSubalgebra.map (ampHom H) with hSdef
    have hmemS : ∀ a ∈ A, ampHom H a ∈ S := fun a ha =>
      StarSubalgebra.mem_map.mpr ⟨a, ha, rfl⟩
    have hSmem : ∀ s ∈ S, ∃ a ∈ A, ampHom H a = s := fun s hs => by
      obtain ⟨a, ha, h⟩ := StarSubalgebra.mem_map.mp hs
      exact ⟨a, ha, h⟩
    set Φ : ι → ((lp (fun _ : ℕ => H) 2) →L[ℂ] (lp (fun _ : ℕ => H) 2)) → ℂ := fun x s => φ x (Function.invFun (ampHom H) s) with hΦdef
    have hΦ : ∀ x a, Φ x (ampHom H a) = φ x a := fun x a => by
      simp only [hΦdef, Function.leftInverse_invFun (ampHom_injective (H := H)) a]
    have hinner_amp : ∀ (a : H →L[ℂ] H) (v w : (lp (fun _ : ℕ => H) 2)),
        HasSum (fun k => ⟪v k, a (w k)⟫_ℂ) ⟪v, ampHom H a w⟫_ℂ := fun a v w =>
      lp.hasSum_inner (𝕜 := ℂ) v (ampHom H a w)
    have hξ' : ∀ x, ∀ s ∈ S, HasSum (fun n => ⟪lp.single 2 0 (ξ x n), s (lp.single 2 0 (ξ x n))⟫_ℂ)
        (Φ x s) := by
      intro x s hs
      obtain ⟨a, ha, rfl⟩ := hSmem s hs
      rw [hΦ]
      convert hξ x a ha using 1
      funext n
      rw [ampHom_single, lp.inner_single_left, lp.single_apply_self]
    have hsum' : ∀ s ∈ S, HasSum (fun x => Φ x s) ⟪ηt, s ηt⟫_ℂ := by
      intro s hs
      obtain ⟨a, ha, rfl⟩ := hSmem s hs
      simp only [hΦ]
      have h1 := hφs a ha
      have h2 : ω a = ⟪ηt, ampHom H a ηt⟫_ℂ := (hη' a).unique (hinner_amp a ηt ηt)
      rwa [h2] at h1
    obtain ⟨t, htpos, htcomm, htsum, htφ, htK⟩ := commutant_RN S ηt Φ (fun x n => lp.single 2 0 (ξ x n)) hξ' hsum'
    -- the amplified projection `p̃`
    set pt := ampHom H p with hptdef
    have hptη : pt ηt = ηt := lp.ext (funext fun k => by
      show p (η k) = η k
      exact hpη k)
    have hpt2 : pt * pt = pt := by rw [hptdef, ← map_mul, hp2]
    have hpts : star pt = pt := by rw [hptdef, ← map_star, hps]
    have hptc : ∀ a ∈ A, ampHom H a * pt = pt * ampHom H a := by
      intro a ha; rw [hptdef, ← map_mul, ← map_mul, hcommA a ha]
    -- `K ⊆ ran p̃`
    have hKp : ∀ v ∈ cyclicSubspace (S : Set ((lp (fun _ : ℕ => H) 2) →L[ℂ] (lp (fun _ : ℕ => H) 2))) ηt, pt v = v := by
      have hT : IsClosed ((LinearMap.ker ((pt - 1 : (lp (fun _ : ℕ => H) 2) →L[ℂ] (lp (fun _ : ℕ => H) 2)) : (lp (fun _ : ℕ => H) 2) →ₗ[ℂ] (lp (fun _ : ℕ => H) 2))) : Set (lp (fun _ : ℕ => H) 2)) :=
        ContinuousLinearMap.isClosed_ker _
      have hle := closure_span_le ((fun s : (lp (fun _ : ℕ => H) 2) →L[ℂ] (lp (fun _ : ℕ => H) 2) => s ηt) '' (S : Set ((lp (fun _ : ℕ => H) 2) →L[ℂ] (lp (fun _ : ℕ => H) 2)))) _ hT (by
        rintro _ ⟨s, hs, rfl⟩
        obtain ⟨a, ha, rfl⟩ := hSmem s hs
        simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, sub_eq_zero]
        show (pt * ampHom H a) ηt = ampHom H a ηt
        rw [← hptc a ha, ContinuousLinearMap.mul_apply, hptη])
      intro v hv
      have := hle hv
      simpa [sub_eq_zero] using this
    have hpt_t : ∀ x, pt * t x = t x := fun x =>
      ContinuousLinearMap.ext fun v => hKp _ (htK x v)
    have htsa : ∀ x, IsSelfAdjoint (t x) := fun x => (htpos x).isSelfAdjoint
    have ht_pt : ∀ x, t x * pt = t x := fun x => by
      have := congrArg star (hpt_t x)
      rwa [star_mul, hpts, (htsa x).star_eq] at this
    choose s hss hssa hspt hsc using fun x =>
      sqrt_lemma (t x) pt (htpos x) hpt2 hpts (hpt_t x) (ht_pt x)
    have hsa : ∀ x, ∀ a ∈ A, s x * ampHom H a = ampHom H a * s x := fun x a ha =>
      hsc x _ (htcomm x _ (hmemS a ha))
    -- the ensemble on `Ap`
    set ζ : ι → (lp (fun _ : ℕ => H) 2) := fun x => s x ηt with hζdef
    set ψ : ι → (H →L[ℂ] H) → ℂ := fun x y => ⟪ζ x, ampHom H y (ζ x)⟫_ℂ with hψdef
    have hψap : ∀ x, ∀ a ∈ A, ψ x (a * p) = φ x a := by
      intro x a ha
      have hsym : ∀ u w : lp (fun _ : ℕ => H) 2, ⟪s x u, w⟫_ℂ = ⟪u, s x w⟫_ℂ := fun u w => by
        rw [← inner_star_left, hssa]
      have hps' : pt (s x ηt) = s x ηt := by rw [← ContinuousLinearMap.mul_apply, hspt]
      calc ψ x (a * p) = ⟪s x ηt, ampHom H a (pt (s x ηt))⟫_ℂ := by
            show ⟪s x ηt, ampHom H (a * p) (s x ηt)⟫_ℂ = _
            rw [map_mul]; rfl
        _ = ⟪s x ηt, ampHom H a (s x ηt)⟫_ℂ := by rw [hps']
        _ = ⟪ηt, s x (ampHom H a (s x ηt))⟫_ℂ := by rw [hsym]
        _ = ⟪ηt, ampHom H a (t x ηt)⟫_ℂ := by
            rw [← ContinuousLinearMap.mul_apply (s x), hsa x a ha, ContinuousLinearMap.mul_apply,
              ← ContinuousLinearMap.mul_apply (s x) (s x), hss]
        _ = φ x a := by rw [← htφ x _ (hmemS a ha), hΦ]
    have hψn : ∀ x, IsNormalPosOn (rightCut A p) (ψ x) := by
      intro x
      refine ⟨fun k => (ζ x) k, (lp_hasSum_sq (ζ x)).summable, fun y _ => ?_⟩
      exact hinner_amp y (ζ x) (ζ x)
    have hψs : ∀ y ∈ rightCut A p, HasSum (fun x => ψ x y) (ω y) := by
      rintro _ ⟨a, ha, rfl⟩
      have e : (fun x => ψ x (a * p)) = fun x => φ x a := funext fun x => hψap x a ha
      show HasSum (fun x => ψ x (a * p)) (ω (a * p))
      rw [e, hωap a ha]
      exact hφs a ha
    obtain ⟨b', ⟨hb'mem, hb'sum⟩, hsteer⟩ := hR ι ψ ⟨hψn, hψs⟩
    -- the weights `r_x = φ_x(1)`
    have hr0 : ∀ x, 0 ≤ (φ x 1).re := by
      intro x
      have h := hξ x 1 (one_mem _)
      have h' : HasSum (fun n => ‖ξ x n‖ ^ 2) (φ x 1).re := by
        have := ((Complex.hasSum_iff _ _).mp h).1
        simpa only [ContinuousLinearMap.one_apply, re_inner_self'] using this
      exact h'.nonneg (fun n => sq_nonneg _)
    have hrsum : HasSum (fun x => (φ x 1).re) 1 := by
      have h := hφs 1 (one_mem _)
      rw [hω1] at h
      have := ((Complex.hasSum_iff _ _).mp h).1
      simpa using this
    have hqB : (1 - p) ∈ B := sub_mem (one_mem _) hpB
    have hqpos : (1 - p).IsPositive :=
      (ContinuousLinearMap.nonneg_iff_isPositive _).mp hp.one_sub.nonneg
    have hqη : ∀ n, (1 - p) (η n) = 0 := fun n => by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hpη, sub_self]
    have hb'B : ∀ x, b' x ∈ B := fun x => by
      obtain ⟨c, hc, hcx⟩ := (hb'mem x).1
      rw [← hcx]
      exact mul_mem (mul_mem hpB hc) hpB
    have hpb' : ∀ x, p * b' x = b' x := fun x => by
      obtain ⟨c, hc, hcx⟩ := (hb'mem x).1
      rw [← hcx]
      show p * (p * c * p) = p * c * p
      rw [← mul_assoc, ← mul_assoc, hp2]
    refine ⟨fun x => b' x + (((φ x 1).re : ℝ) : ℂ) • (1 - p),
      ⟨fun x => ⟨?_, ?_⟩, fun v => ?_⟩, fun x a ha => ?_⟩
    · exact add_mem (hb'B x) (B.toStarSubalgebra.smul_mem hqB _)
    · show 0 ≤ b' x + (((φ x 1).re : ℝ) : ℂ) • (1 - p)
      rw [ContinuousLinearMap.nonneg_iff_isPositive]
      exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hb'mem x).2).add
        (hqpos.smul_of_nonneg (Complex.zero_le_real.mpr (hr0 x)))
    · have h1 := hb'sum v
      have h2 : HasSum (fun x => (((φ x 1).re : ℝ) : ℂ) • (1 - p) v) (((1 : ℝ) : ℂ) • (1 - p) v) :=
        (Complex.hasSum_ofReal.mpr hrsum).smul_const _
      have h3 := h1.add h2
      rw [Complex.ofReal_one, one_smul, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.one_apply, add_sub_cancel] at h3
      convert h3 using 1
      · funext x
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
      · simp
    · show φ x a = ω (a * (b' x + (((φ x 1).re : ℝ) : ℂ) • (1 - p)))
      rw [← hψap x a ha, hsteer x (a * p) ⟨a, ha, rfl⟩]
      apply hω_eq
      intro n
      show ⟪η n, a (p (b' x (η n)))⟫_ℂ =
        ⟪η n, a ((b' x + (((φ x 1).re : ℝ) : ℂ) • (1 - p)) (η n))⟫_ℂ
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hqη, smul_zero, add_zero,
        ← ContinuousLinearMap.mul_apply p, hpb']
