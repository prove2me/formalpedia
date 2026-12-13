-- Prove2me | solution 1 for SP4Compression.sphereMap_nullhomotopic_of_genLoops_null_dim
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T11:37:52.843366+00:00
-- url     : https://prove2.me/submissions/a66add08-3368-420d-8491-b87350c7127f

import Mathlib
import Definitions.hex_60.hex_38.Def_OAIQWUFI001

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false

open scoped Topology unitInterval OnePoint
open Set Filter Metric Module Submodule

universe v

namespace Descent

-- ============ 1. 开立方体 ≃ ℝ^m ============

noncomputable def ioo01EquivIoo11 : Ioo (0 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 where
  toFun x := ⟨2 * (x : ℝ) - 1, by constructor <;> linarith [x.2.1, x.2.2]⟩
  invFun y := ⟨((y : ℝ) + 1) / 2, by constructor <;> linarith [y.2.1, y.2.2]⟩
  left_inv x := by ext; ring
  right_inv y := by ext; ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.mul continuous_subtype_val).sub continuous_const
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.add continuous_const).div_const 2

noncomputable def eIoo : Ioo (0 : ℝ) 1 ≃ₜ ℝ :=
  ioo01EquivIoo11.trans (orderIsoIooNegOneOne ℝ).symm.toHomeomorph

abbrev IntCube (m : ℕ) := {x : I^(Fin m) // ∀ i, (x i : ℝ) ∈ Ioo (0 : ℝ) 1}

abbrev IntCubeSet (m : ℕ) : Set (I^(Fin m)) := {x | ∀ i, (x i : ℝ) ∈ Ioo (0 : ℝ) 1}

lemma isOpen_intCubeSet (m : ℕ) : IsOpen (IntCubeSet m) := by
  rw [show IntCubeSet m = ⋂ i : Fin m, {x : I^(Fin m) | (x i : ℝ) ∈ Ioo (0 : ℝ) 1} by
    ext x; simp [IntCubeSet]]
  exact isOpen_iInter_of_finite (fun i =>
    isOpen_Ioo.preimage (continuous_subtype_val.comp (continuous_apply i)))

noncomputable def intCubeEquiv (m : ℕ) : IntCube m ≃ₜ (Fin m → ℝ) where
  toFun x i := eIoo ⟨(x.1 i : ℝ), x.2 i⟩
  invFun v := ⟨fun i => ⟨(eIoo.symm (v i) : ℝ), by
      have h := (eIoo.symm (v i)).2
      exact ⟨le_of_lt h.1, le_of_lt h.2⟩⟩, by
      intro i
      exact (eIoo.symm (v i)).2⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    change ((eIoo.symm (eIoo ⟨(x.1 i : ℝ), x.2 i⟩) : Ioo (0 : ℝ) 1) : ℝ) = (x.1 i : ℝ)
    simp
  right_inv v := by ext i; simp
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply eIoo.continuous.comp
    apply Continuous.subtype_mk
    have h1 : Continuous (fun x : IntCube m => (x : I^(Fin m))) := continuous_subtype_val
    have h2 : Continuous (fun y : I^(Fin m) => y i) := continuous_apply i
    have h3 : Continuous (fun t : I => (t : ℝ)) := continuous_subtype_val
    exact h3.comp (h2.comp h1)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    have hc : Continuous (fun v : (Fin m → ℝ) => v i) := continuous_apply i
    exact continuous_subtype_val.comp (eIoo.continuous_invFun.comp hc)

-- ============ 2. 商映射 I^m → OnePoint(ℝ^m) ============

noncomputable def cubeToPoint (m : ℕ) : (I^(Fin m)) → OnePoint (Fin m → ℝ) :=
  fun (x : (I^(Fin m))) => if hx : ∀ i : Fin m, (x i : ℝ) ∈ Ioo (0 : ℝ) 1 then
    ((intCubeEquiv m ⟨x, hx⟩ : Fin m → ℝ) : OnePoint (Fin m → ℝ))
  else (∞ : OnePoint (Fin m → ℝ))

lemma continuous_cubeToPoint (m : ℕ) : Continuous (cubeToPoint m) := by
  rw [continuous_def]
  intro s hs
  rw [OnePoint.isOpen_def] at hs
  rcases hs with ⟨hcomp, hopen⟩
  by_cases hinf : (∞ : OnePoint (Fin m → ℝ)) ∈ s
  · -- ∞ ∈ s: 原像 = Cᶜ，C 紧 ⇒ 闭
    let K : Set (Fin m → ℝ) := ((↑) ⁻¹' s : Set (Fin m → ℝ))ᶜ
    let g : (Fin m → ℝ) → I^(Fin m) :=
      fun v => (((intCubeEquiv m).symm v : IntCube m) : I^(Fin m))
    let C : Set (I^(Fin m)) := g '' K
    have hg : Continuous g := continuous_subtype_val.comp (intCubeEquiv m).continuous_invFun
    have hCcompact : IsCompact C := (hcomp hinf).image hg
    have hCclosed : IsClosed C := hCcompact.isClosed
    have hpre : (cubeToPoint m) ⁻¹' s = Cᶜ := by
      ext x
      simp only [cubeToPoint, mem_preimage]
      by_cases hx : ∀ i, (x i : ℝ) ∈ Ioo (0 : ℝ) 1
      · rw [dif_pos hx]
        constructor
        · intro hmem hxC
          rcases hxC with ⟨v, hvK, hgv⟩
          have hsub : ((intCubeEquiv m).symm v : IntCube m) = ⟨x, hx⟩ := by
            apply Subtype.ext
            exact hgv
          have hxv : intCubeEquiv m ⟨x, hx⟩ = v := by
            rw [← hsub]
            simp
          have : v ∈ ((↑) ⁻¹' s : Set (Fin m → ℝ)) := by simpa [hxv] using hmem
          exact hvK this
        · intro hnotC
          by_contra hnotmem
          apply hnotC
          refine ⟨intCubeEquiv m ⟨x, hx⟩, ?_, ?_⟩
          · change (intCubeEquiv m ⟨x, hx⟩ : Fin m → ℝ) ∈ ((↑) ⁻¹' s : Set (Fin m → ℝ))ᶜ
            simpa using hnotmem
          · simp [g]
      · rw [dif_neg hx]
        constructor
        · intro h
          rintro ⟨v, hvK, hgv⟩
          apply hx
          intro i
          have hi := ((intCubeEquiv m).symm v : IntCube m).2 i
          change (((intCubeEquiv m).symm v : IntCube m).1 i : ℝ) ∈ Ioo (0 : ℝ) 1 at hi
          rw [← congrFun hgv i]
          simpa [g] using hi
        · intro _
          exact hinf
    rw [hpre]
    exact hCclosed.isOpen_compl
  · -- ∞ ∉ s: 原像 = val '' W，W 在开子空间 IntCubeSet 中开
    let S : Set (I^(Fin m)) := IntCubeSet m
    let W : Set S := {x | (intCubeEquiv m x : Fin m → ℝ) ∈ ((↑) ⁻¹' s : Set (Fin m → ℝ))}
    have hWopen : IsOpen W := by
      exact hopen.preimage (intCubeEquiv m).continuous
    rcases isOpen_induced_iff.mp hWopen with ⟨V, hVopen, hVeq⟩
    have himage : ((↑) : S → I^(Fin m)) '' W = V ∩ S := by
      ext x
      constructor
      · rintro ⟨y, hyW, rfl⟩
        have hyV : (y : I^(Fin m)) ∈ V := by
          have hmem : y ∈ ((Subtype.val ⁻¹' V) : Set S) := by
            rw [hVeq]
            exact hyW
          exact hmem
        exact ⟨hyV, y.2⟩
      · rintro ⟨hxV, hxS⟩
        refine ⟨⟨x, hxS⟩, ?_, rfl⟩
        rw [← hVeq]
        exact hxV
    have hpre : (cubeToPoint m) ⁻¹' s = ((↑) : S → I^(Fin m)) '' W := by
      ext x
      simp only [cubeToPoint, mem_preimage]
      by_cases hx : ∀ i, (x i : ℝ) ∈ Ioo (0 : ℝ) 1
      · rw [dif_pos hx]
        constructor
        · intro hmem
          refine ⟨⟨x, by simpa [S, IntCubeSet] using hx⟩, ?_, rfl⟩
          change (intCubeEquiv m ⟨x, by simpa [S, IntCubeSet] using hx⟩ : Fin m → ℝ) ∈ ((↑) ⁻¹' s)
          simpa using hmem
        · rintro ⟨y, hyW, hyval⟩
          have hyEq : y = ⟨x, by simpa [S, IntCubeSet] using hx⟩ := Subtype.ext hyval
          rw [hyEq] at hyW
          exact hyW
      · rw [dif_neg hx]
        constructor
        · intro h
          exact (hinf h).elim
        · rintro ⟨y, hyW, hyval⟩
          exfalso
          apply hx
          intro i
          have hi := y.2 i
          rw [← hyval]
          exact hi
    rw [hpre, himage]
    exact hVopen.inter (isOpen_intCubeSet m)


-- ============ 3. 商映射与纤维性质 ============

lemma cubeToPoint_surjective (m : ℕ) [Nonempty (Fin m)] :
    Function.Surjective (cubeToPoint m) := by
  intro z
  induction z using OnePoint.rec with
  | coe v =>
      let x : IntCube m := (intCubeEquiv m).symm v
      refine ⟨(x : (I^(Fin m))), ?_⟩
      have hx : ∀ i : Fin m, ((x : (I^(Fin m))) i : ℝ) ∈ Ioo (0 : ℝ) 1 := x.2
      unfold cubeToPoint
      rw [dif_pos hx]
      change ((intCubeEquiv m ⟨(x : (I^(Fin m))), hx⟩ : Fin m → ℝ) : OnePoint (Fin m → ℝ)) =
        (v : OnePoint (Fin m → ℝ))
      congr 1
      exact (intCubeEquiv m).apply_symm_apply v
  | infty =>
      let i0 : Fin m := Classical.choice inferInstance
      let x : (I^(Fin m)) := fun i =>
        if i = i0 then (0 : I) else (⟨(1 / 2 : ℝ), by norm_num⟩ : I)
      refine ⟨x, ?_⟩
      have hxnot : ¬ ∀ i : Fin m, (x i : ℝ) ∈ Ioo (0 : ℝ) 1 := by
        intro h
        have hi := h i0
        simp [x] at hi
      unfold cubeToPoint
      rw [dif_neg hxnot]

lemma isQuotientMap_cubeToPoint (m : ℕ) [Nonempty (Fin m)] :
    Topology.IsQuotientMap (cubeToPoint m) :=
  Topology.IsQuotientMap.of_surjective_continuous
    (cubeToPoint_surjective m) (continuous_cubeToPoint m)

lemma cubeToPoint_eq_of_mem {m : ℕ} {x y : (I^(Fin m))}
    (hx : x ∈ IntCubeSet m) (hxy : cubeToPoint m x = cubeToPoint m y) : x = y := by
  have hx' : ∀ i : Fin m, (x i : ℝ) ∈ Ioo (0 : ℝ) 1 := hx
  have hy : y ∈ IntCubeSet m := by
    by_contra hynot
    have hynot' : ¬ ∀ i : Fin m, (y i : ℝ) ∈ Ioo (0 : ℝ) 1 := hynot
    have hqy : cubeToPoint m y = (∞ : OnePoint (Fin m → ℝ)) := by
      unfold cubeToPoint
      rw [dif_neg hynot']
    have hqx : cubeToPoint m x = (∞ : OnePoint (Fin m → ℝ)) := hxy.trans hqy
    unfold cubeToPoint at hqx
    rw [dif_pos hx'] at hqx
    exact OnePoint.coe_ne_infty _ hqx
  have hy' : ∀ i : Fin m, (y i : ℝ) ∈ Ioo (0 : ℝ) 1 := hy
  have h' := hxy
  unfold cubeToPoint at h'
  rw [dif_pos hx', dif_pos hy'] at h'
  have hv : intCubeEquiv m ⟨x, hx'⟩ = intCubeEquiv m ⟨y, hy'⟩ := OnePoint.coe_injective h'
  exact congrArg Subtype.val ((intCubeEquiv m).injective hv)

lemma cubeToPoint_not_mem_of_eq {m : ℕ} {x y : (I^(Fin m))}
    (hx : x ∉ IntCubeSet m) (hxy : cubeToPoint m x = cubeToPoint m y) :
    y ∉ IntCubeSet m := by
  intro hy
  have hx' : ¬ ∀ i : Fin m, (x i : ℝ) ∈ Ioo (0 : ℝ) 1 := hx
  have hqx : cubeToPoint m x = (∞ : OnePoint (Fin m → ℝ)) := by
    unfold cubeToPoint
    rw [dif_neg hx']
  have hqy : cubeToPoint m y = (∞ : OnePoint (Fin m → ℝ)) := hxy.symm.trans hqx
  have hy' : ∀ i : Fin m, (y i : ℝ) ∈ Ioo (0 : ℝ) 1 := hy
  have hy'' : ∀ i : Fin m, (y i : ℝ) ∈ Ioo (0 : ℝ) 1 := hy
  unfold cubeToPoint at hqy
  rw [dif_pos hy'] at hqy
  exact OnePoint.coe_ne_infty _ hqy


-- ============ 4. L2 球面 ≃ₜ L∞ 球面（径向归一化） ============

abbrev L2Sphere (n : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
abbrev LInfSphere (n : ℕ) := sphere (0 : Fin n → ℝ) 1

noncomputable def l2ToLinf (n : ℕ) (z : L2Sphere n) : LInfSphere n := by
  let v : Fin n → ℝ := z.1.ofLp
  have hv0 : v ≠ 0 := by
    intro hv
    have hz0 : z.1 = 0 := by
      ext i
      have hi := congrFun hv i
      simpa [v] using hi
    have hz := z.2
    rw [mem_sphere_zero_iff_norm] at hz
    simp [hz0] at hz
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hvn]
  field_simp

noncomputable def linfToL2 (n : ℕ) (y : LInfSphere n) : L2Sphere n := by
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y.1
  have hw0 : w ≠ 0 := by
    intro hw
    have hy0 : y.1 = 0 := by
      ext i
      have hi := congrFun (congrArg WithLp.ofLp hw) i
      simpa [w] using hi
    have hy := y.2
    rw [mem_sphere_zero_iff_norm] at hy
    simp [hy0] at hy
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  refine ⟨‖w‖⁻¹ • w, ?_⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwn]
  field_simp

lemma l2_apply_ofLp_norm (n : ℕ) (z : L2Sphere n) :
    ‖WithLp.toLp 2 (z.1.ofLp)‖ = (1 : ℝ) := by
  have hzEq : WithLp.toLp 2 (z.1.ofLp) = z.1 := by
    ext i; simp
  have hz : ‖z.1‖ = (1 : ℝ) := by simpa [mem_sphere_zero_iff_norm] using z.2
  rw [hzEq, hz]

lemma l2ToLinf_linfToL2 (n : ℕ) (z : L2Sphere n) :
    linfToL2 n (l2ToLinf n z) = z := by
  apply Subtype.ext
  let v : Fin n → ℝ := z.1.ofLp
  have hv0 : v ≠ 0 := by
    intro hv
    have hz0 : z.1 = 0 := by
      ext j
      have hj := congrFun hv j
      simpa [v] using hj
    have hz : ‖z.1‖ = (1 : ℝ) := by simpa [mem_sphere_zero_iff_norm] using z.2
    simp [hz0] at hz
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (‖v‖⁻¹ • v)
  have hw_eq : w = ‖v‖⁻¹ • z.1 := by
    ext i; simp [w, v]
  have hwnorm : ‖w‖ = ‖v‖⁻¹ := by
    rw [hw_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hvn]
    have hzL2 : ‖z.1‖ = (1 : ℝ) := by simpa [mem_sphere_zero_iff_norm] using z.2
    rw [hzL2, mul_one]
  change (‖w‖⁻¹ • w) = z.1
  rw [hwnorm, hw_eq]
  simp only [smul_smul]
  have hmul : ‖v‖ * ‖v‖⁻¹ = (1 : ℝ) := by field_simp
  rw [inv_inv, hmul, one_smul]

lemma linfToL2_l2ToLinf (n : ℕ) (y : LInfSphere n) :
    l2ToLinf n (linfToL2 n y) = y := by
  apply Subtype.ext
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y.1
  have hw0 : w ≠ 0 := by
    intro hw
    have hy0 : y.1 = 0 := by
      ext i
      have hi := congrFun (congrArg WithLp.ofLp hw) i
      simpa [w] using hi
    have hy : ‖y.1‖ = (1 : ℝ) := by simpa [mem_sphere_zero_iff_norm] using y.2
    simp [hy0] at hy
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let v : Fin n → ℝ := (‖w‖⁻¹ • w).ofLp
  have hv_eq : v = ‖w‖⁻¹ • y.1 := by
    ext i; simp [v, w]
  have hvnorm : ‖v‖ = ‖w‖⁻¹ := by
    rw [hv_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwn]
    have hyInf : ‖y.1‖ = (1 : ℝ) := by simpa [mem_sphere_zero_iff_norm] using y.2
    rw [hyInf, mul_one]
  change (‖v‖⁻¹ • v) = y.1
  rw [hvnorm, hv_eq]
  simp only [smul_smul]
  have hmul : ‖w‖ * ‖w‖⁻¹ = (1 : ℝ) := by field_simp
  rw [inv_inv, hmul, one_smul]

lemma continuous_l2ToLinf (n : ℕ) : Continuous (l2ToLinf n) := by
  unfold l2ToLinf
  apply Continuous.subtype_mk
  change Continuous ((fun z : L2Sphere n => ‖z.1.ofLp‖⁻¹) •
    (fun z : L2Sphere n => z.1.ofLp))
  apply Continuous.smul
  · apply Continuous.inv₀
    · fun_prop
    · intro z
      have hv0 : z.1.ofLp ≠ 0 := by
        intro h
        have hz0 : z.1 = 0 := by ext i; have hi := congrFun h i; simpa using hi
        have hz : ‖z.1‖ = (1 : ℝ) := by simpa [mem_sphere_zero_iff_norm] using z.2
        simp [hz0] at hz
      exact norm_ne_zero_iff.mpr hv0
  · fun_prop

lemma continuous_linfToL2 (n : ℕ) : Continuous (linfToL2 n) := by
  unfold linfToL2
  apply Continuous.subtype_mk
  change Continuous ((fun y : LInfSphere n => ‖WithLp.toLp 2 y.1‖⁻¹) •
    (fun y : LInfSphere n => WithLp.toLp 2 y.1))
  apply Continuous.smul
  · apply Continuous.inv₀
    · fun_prop
    · intro y
      have hw0 : WithLp.toLp 2 y.1 ≠ (0 : EuclideanSpace ℝ (Fin n)) := by
        intro hw
        have hy0 : y.1 = 0 := by
          ext i
          have hi := congrFun (congrArg WithLp.ofLp hw) i
          simpa using hi
        have hy : ‖y.1‖ = (1 : ℝ) := by simpa [mem_sphere_zero_iff_norm] using y.2
        simp [hy0] at hy
      exact norm_ne_zero_iff.mpr hw0
  · fun_prop

noncomputable def l2LinfHomeomorph (n : ℕ) : L2Sphere n ≃ₜ LInfSphere n where
  toFun := l2ToLinf n
  invFun := linfToL2 n
  left_inv := l2ToLinf_linfToL2 n
  right_inv := linfToL2_l2ToLinf n
  continuous_toFun := continuous_l2ToLinf n
  continuous_invFun := continuous_linfToL2 n


-- ============ 5. OnePoint(ℝ^m) ≃ₜ Sphere(m+1)，∞ 送到给定基点 ============

noncomputable def sphereBaseHomeomorph (m : ℕ) (p : LInfSphere (m + 1)) :
    OnePoint (Fin m → ℝ) ≃ₜ LInfSphere (m + 1) := by
  let p2 : L2Sphere (m + 1) := linfToL2 (m + 1) p
  have hp2norm : ‖p2.1‖ = (1 : ℝ) := by
    simpa [mem_sphere_zero_iff_norm] using p2.2
  have hp2ne : p2.1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp2norm
    norm_num at hp2norm
  letI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨by simpa using (@finrank_euclideanSpace_fin ℝ _ (m + 1))⟩
  have hfin : finrank ℝ (Fin m → ℝ) = finrank ℝ ((ℝ ∙ p2.1)ᗮ) := by
    rw [finrank_orthogonal_span_singleton (n := m) hp2ne]
    simp
  let e : (Fin m → ℝ) ≃L[ℝ] ((ℝ ∙ p2.1)ᗮ) :=
    Classical.choice (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hfin)
  exact e.toHomeomorph.onePointCongr.trans
    ((onePointHyperplaneHomeoUnitSphere (v := p2.1) hp2norm).trans
      (l2LinfHomeomorph (m + 1)))

lemma sphereBaseHomeomorph_infty (m : ℕ) (p : LInfSphere (m + 1)) :
    sphereBaseHomeomorph m p (∞ : OnePoint (Fin m → ℝ)) = p := by
  unfold sphereBaseHomeomorph
  simp only [Homeomorph.trans_apply, OnePoint.map_infty,
    OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty]
  exact linfToL2_l2ToLinf (m + 1) p


-- ============ 6. 下降同伦：GenLoop null ⇒ sphere map null (m ≥ 1) ============

lemma not_mem_intCubeSet_iff_boundary {m : ℕ} (x : (I^(Fin m))) :
    x ∉ IntCubeSet m ↔ x ∈ Cube.boundary (Fin m) := by
  constructor
  · intro h
    by_contra hb
    apply h
    intro i
    have hxi0 : (x i : ℝ) ≠ 0 := by
      intro heq
      apply hb
      exact ⟨i, Or.inl (Subtype.ext heq)⟩
    have hxi1 : (x i : ℝ) ≠ 1 := by
      intro heq
      apply hb
      exact ⟨i, Or.inr (Subtype.ext heq)⟩
    exact ⟨lt_of_le_of_ne (x i).2.1 hxi0.symm,
      lt_of_le_of_ne (x i).2.2 hxi1⟩
  · rintro ⟨i, hi | hi⟩ h
    · exact (ne_of_gt (h i).1) (congrArg Subtype.val hi)
    · exact (ne_of_lt (h i).2) (congrArg Subtype.val hi)

theorem sphereMap_null_of_genLoops_ge1 (Y : Type v) [TopologicalSpace Y]
    (m : ℕ) [Nonempty (Fin m)]
    (a : C(LInfSphere (m + 1), Y)) (p : LInfSphere (m + 1))
    (hloop : ∀ g : GenLoop (Fin m) Y (a p),
        Nonempty (GenLoop.Homotopic g (GenLoop.const : GenLoop (Fin m) Y (a p)))) :
    Nonempty (a.Homotopic (ContinuousMap.const _ (a p))) := by
  let e := sphereBaseHomeomorph m p
  let q0 : (I^(Fin m)) → LInfSphere (m + 1) :=
    fun x => e (cubeToPoint m x)
  have hq0cont : Continuous q0 := e.continuous.comp (continuous_cubeToPoint m)
  let qcont : C((I^(Fin m)), LInfSphere (m + 1)) := ⟨q0, hq0cont⟩
  have hqquot : Topology.IsQuotientMap (qcont : (I^(Fin m)) → LInfSphere (m + 1)) := by
    change Topology.IsQuotientMap q0
    dsimp [q0]
    exact e.isQuotientMap.comp (isQuotientMap_cubeToPoint m)
  have hqbd : ∀ x ∈ Cube.boundary (Fin m), qcont x = p := by
    intro x hx
    have hxnot : x ∉ IntCubeSet m := (not_mem_intCubeSet_iff_boundary x).mpr hx
    have hxnot' : ¬ ∀ i : Fin m, (x i : ℝ) ∈ Ioo (0 : ℝ) 1 := hxnot
    have hcx : cubeToPoint m x = (∞ : OnePoint (Fin m → ℝ)) := by
      unfold cubeToPoint
      rw [dif_neg hxnot']
    change e (cubeToPoint m x) = p
    rw [hcx, sphereBaseHomeomorph_infty]
  let g : GenLoop (Fin m) Y (a p) :=
    ⟨a.comp qcont, by intro x hx; exact congrArg a (hqbd x hx)⟩
  rcases hloop g with ⟨⟨Hrel⟩⟩
  let H : C(I × (I^(Fin m)), Y) := Hrel.toContinuousMap
  let Hswap : C((I^(Fin m)) × I, Y) :=
    ⟨fun sx => H (sx.2, sx.1), H.continuous.comp continuous_swap⟩
  let H' : C((I^(Fin m)), C(I, Y)) := ContinuousMap.curry Hswap
  have hfac : Function.FactorsThrough H' (qcont : (I^(Fin m)) → LInfSphere (m + 1)) := by
    intro x x' hqeq
    apply ContinuousMap.ext
    intro t
    have hcp : cubeToPoint m x = cubeToPoint m x' := by
      change e (cubeToPoint m x) = e (cubeToPoint m x') at hqeq
      exact e.injective hqeq
    by_cases hx : x ∈ IntCubeSet m
    · have hxx : x = x' := cubeToPoint_eq_of_mem hx hcp
      subst x'
      rfl
    · have hx' : x' ∉ IntCubeSet m := by
        intro hx'mem
        exact (cubeToPoint_not_mem_of_eq hx hcp) hx'mem
      have hxbd : x ∈ Cube.boundary (Fin m) := (not_mem_intCubeSet_iff_boundary x).mp hx
      have hx'bd : x' ∈ Cube.boundary (Fin m) := (not_mem_intCubeSet_iff_boundary x').mp hx'
      have h1 := Hrel.prop t x hxbd
      have h2 := Hrel.prop t x' hx'bd
      change (Hrel.curry t) x = (Hrel.curry t) x'
      have hxnot' : ¬ ∀ i : Fin m, (x i : ℝ) ∈ Ioo (0 : ℝ) 1 := hx
      have hx'not' : ¬ ∀ i : Fin m, (x' i : ℝ) ∈ Ioo (0 : ℝ) 1 := hx'
      have hcx : cubeToPoint m x = (∞ : OnePoint (Fin m → ℝ)) := by
        unfold cubeToPoint; rw [dif_neg hxnot']
      have hcx' : cubeToPoint m x' = (∞ : OnePoint (Fin m → ℝ)) := by
        unfold cubeToPoint; rw [dif_neg hx'not']
      have hqx : qcont x = p := by
        change e (cubeToPoint m x) = p
        rw [hcx, sphereBaseHomeomorph_infty]
      have hqx' : qcont x' = p := by
        change e (cubeToPoint m x') = p
        rw [hcx', sphereBaseHomeomorph_infty]
      have hg1 : (g : C((I^(Fin m)), Y)) x = a (qcont x) := rfl
      have hg2 : (g : C((I^(Fin m)), Y)) x' = a (qcont x') := rfl
      rw [h1, h2, hg1, hg2, hqx, hqx']
  let G' : C(LInfSphere (m + 1), C(I, Y)) := hqquot.lift H' hfac
  have hGcomp : G'.comp qcont = H' := hqquot.lift_comp H' hfac
  let Gpair : C(LInfSphere (m + 1) × I, Y) := ContinuousMap.uncurry G'
  let G : C(I × LInfSphere (m + 1), Y) :=
    ⟨fun sz => Gpair (sz.2, sz.1), Gpair.continuous.comp continuous_swap⟩
  refine ⟨⟨G, ?_, ?_⟩⟩
  · intro z
    rcases hqquot.surjective z with ⟨x, rfl⟩
    change Gpair (qcont x, (0 : I)) = a (qcont x)
    change G' (qcont x) (0 : I) = a (qcont x)
    have h0 := congrArg (fun F : C((I^(Fin m)), C(I, Y)) => F x (0 : I)) hGcomp
    change G' (qcont x) (0 : I) = H' x (0 : I) at h0
    rw [h0]
    change H (0, x) = a (qcont x)
    exact Hrel.map_zero_left x
  · intro z
    rcases hqquot.surjective z with ⟨x, rfl⟩
    change Gpair (qcont x, (1 : I)) = (ContinuousMap.const _ (a p)) (qcont x)
    change G' (qcont x) (1 : I) = a p
    have h1 := congrArg (fun F : C((I^(Fin m)), C(I, Y)) => F x (1 : I)) hGcomp
    change G' (qcont x) (1 : I) = H' x (1 : I) at h1
    rw [h1]
    change H (1, x) = a p
    exact Hrel.map_one_left x


-- ============ 7. m = 0 特例 ============

theorem sphereMap_null_of_genLoops_zero (Y : Type v) [TopologicalSpace Y]
    (a : C(LInfSphere 1, Y)) (p : LInfSphere 1)
    (hloop : ∀ g : GenLoop (Fin 0) Y (a p),
        Nonempty (GenLoop.Homotopic g (GenLoop.const : GenLoop (Fin 0) Y (a p)))) :
    Nonempty (a.Homotopic (ContinuousMap.const _ (a p))) := by
  let dv : Fin 0 → ℝ := fun i => Fin.elim0 i
  let e := sphereBaseHomeomorph 0 p
  let p' : LInfSphere 1 := e (OnePoint.some dv)
  let unit : (I^(Fin 0)) := fun i => Fin.elim0 i
  let gmap : C((I^(Fin 0)), Y) := ContinuousMap.const _ (a p')
  have hgmem : gmap ∈ GenLoop (Fin 0) Y (a p) := by
    intro y hy
    rcases hy with ⟨i, hi⟩
    exact Fin.elim0 i
  let g : GenLoop (Fin 0) Y (a p) := ⟨gmap, hgmem⟩
  rcases hloop g with ⟨⟨Hrel⟩⟩
  let path : Path (a p') (a p) :=
    ⟨⟨fun t => Hrel (t, unit), Hrel.continuous.comp
        (continuous_id.prodMk continuous_const)⟩,
      by change Hrel (0, unit) = (g : C((I^(Fin 0)), Y)) unit
         exact Hrel.map_zero_left unit,
      by change Hrel (1, unit) = (GenLoop.const : GenLoop (Fin 0) Y (a p)).1 unit
         exact Hrel.map_one_left unit⟩
  let cpath : C(I, Y) := ContinuousMap.const _ (a p)
  let f : C((Fin 0 → ℝ), C(I, Y)) := ContinuousMap.const _ path
  have htend : Filter.Tendsto f (coclosedCompact (Fin 0 → ℝ)) (𝓝 cpath) := by
    simp
  let F : C(OnePoint (Fin 0 → ℝ), C(I, Y)) := OnePoint.continuousMapMk f cpath htend
  let Fpair : C(OnePoint (Fin 0 → ℝ) × I, Y) := ContinuousMap.uncurry F
  let S : C(LInfSphere 1 × I, Y) := Fpair.comp
    ⟨fun sz => (e.symm sz.1, sz.2),
      (e.continuous_invFun.comp continuous_fst).prodMk continuous_snd⟩
  let G : C(I × LInfSphere 1, Y) :=
    ⟨fun sz => S (sz.2, sz.1), S.continuous.comp continuous_swap⟩
  refine ⟨⟨G, ?_, ?_⟩⟩
  · intro z
    by_cases hz : z = p
    · subst z
      change F (e.symm p) (0 : I) = a p
      have hes : e.symm p = (∞ : OnePoint (Fin 0 → ℝ)) := by
        apply e.injective
        rw [e.apply_symm_apply]
        exact (sphereBaseHomeomorph_infty 0 p).symm
      rw [hes]
      rfl
    · have hzp' : z = p' := by
        have hesne : e.symm z ≠ (∞ : OnePoint (Fin 0 → ℝ)) := by
          intro h
          apply hz
          calc z = e (e.symm z) := (e.apply_symm_apply z).symm
               _ = e ∞ := by rw [h]
               _ = p := sphereBaseHomeomorph_infty 0 p
        have heq : e.symm z = (OnePoint.some dv : OnePoint (Fin 0 → ℝ)) := by
          cases hzval : e.symm z using OnePoint.rec with
          | infty => exact (hesne hzval).elim
          | coe v =>
              have hv : v = dv := by ext i; exact Fin.elim0 i
              simpa [hv] using hzval
        calc z = e (e.symm z) := (e.apply_symm_apply z).symm
             _ = e (OnePoint.some dv) := by rw [heq]
             _ = p' := rfl
      subst z
      change F (e.symm p') (0 : I) = a p'
      have hes : e.symm p' = (OnePoint.some dv : OnePoint (Fin 0 → ℝ)) := by
        simp [p']
      rw [hes]
      change path (0 : I) = a p'
      exact path.source'
  · intro z
    change F (e.symm z) (1 : I) = a p
    cases hzval : e.symm z using OnePoint.rec with
    | infty => rfl
    | coe v =>
        change path (1 : I) = a p
        exact path.target'

-- ============ 8. 主定理 ============

theorem sphereMap_nullhomotopic_of_genLoops_null_dim (Y : Type v) [TopologicalSpace Y]
    (m : ℕ) (a : C(LInfSphere (m + 1), Y)) (p : LInfSphere (m + 1))
    (hloop : ∀ g : GenLoop (Fin m) Y (a p),
        Nonempty (GenLoop.Homotopic g (GenLoop.const : GenLoop (Fin m) Y (a p)))) :
    Nonempty (a.Homotopic (ContinuousMap.const _ (a p))) := by
  by_cases hm : m = 0
  · subst m
    exact sphereMap_null_of_genLoops_zero Y a p hloop
  · haveI : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    exact sphereMap_null_of_genLoops_ge1 Y m a p hloop

end Descent


/-- Full constructive proof of the dimension-corrected cube/sphere descent.
The L-infinity sphere is identified with the one-point compactification of
R^m; the cubical generator q : I^m/∂I^m -> S^m is a quotient map, so a
rel-boundary null-homotopy of the pulled-back generalized m-loop descends to a
free null-homotopy of the sphere map.  The case m = 0 uses that S^0 has two
points and the 0-loop hypothesis supplies the connecting path. -/
theorem solution (Y : Type v) [TopologicalSpace Y]
    (m : ℕ) (a : C(OAI.UniversalFInfinity.Cellular.Sphere (m + 1), Y))
    (p : OAI.UniversalFInfinity.Cellular.Sphere (m + 1))
    (hloop : ∀ g : GenLoop (Fin m) Y (a p),
        Nonempty (GenLoop.Homotopic g (GenLoop.const : GenLoop (Fin m) Y (a p)))) :
    Nonempty (a.Homotopic (ContinuousMap.const _ (a p))) := by
  exact Descent.sphereMap_nullhomotopic_of_genLoops_null_dim Y m a p hloop
