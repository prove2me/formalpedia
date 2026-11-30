-- Prove2me | solution 2 for GlobalTheory.FinTranslate.isTheta_heisO_fin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T03:26:57.348133+00:00
-- url     : https://prove2.me/submissions/ac6d9aad-3a7f-4a5a-b96a-342fe83d4d32

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinTranslate
open GlobalTheory.WeilVacMove
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
open Filter Topology
theorem no_small_aux (z : ℂ) (hz : ‖z‖ = 1) (h : ∀ n : ℕ, ‖z ^ n - 1‖ < 1) : z = 1 := by
  set θ := Complex.arg z with hθ
  have hz' : z = Complex.exp (θ * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at this; simpa using this.symm
  have hcos : ∀ n : ℕ, 0 < Real.cos (n * θ) := by
    intro n
    have h1 := h n
    have h2 : (z ^ n).re = Real.cos (n * θ) := by
      rw [hz', ← Complex.exp_nat_mul, ← mul_assoc]
      rw [show (n : ℂ) * (θ : ℂ) * Complex.I = ((n * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      rw [Complex.exp_ofReal_mul_I_re]
    have h3 : |(z ^ n - 1).re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm _) h1
    rw [Complex.sub_re, Complex.one_re, h2] at h3
    have := (abs_lt.1 h3).1
    linarith
  by_contra hne
  have hθ0 : θ ≠ 0 := by
    intro h0; apply hne; rw [hz', h0]; simp
  have hpos : 0 < |θ| := abs_pos.2 hθ0
  have hle : |θ| ≤ Real.pi := by
    rw [abs_le]; exact ⟨by linarith [Complex.neg_pi_lt_arg z], Complex.arg_le_pi z⟩
  set n : ℕ := ⌈(Real.pi / 2) / |θ|⌉₊ with hn
  have hn1 : Real.pi / 2 ≤ n * |θ| := by
    have := Nat.le_ceil ((Real.pi / 2) / |θ|)
    rw [div_le_iff₀ hpos] at this; exact this
  have hn2 : (n : ℝ) * |θ| < Real.pi / 2 + |θ| := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (Real.pi / 2) / |θ| by positivity)
    have h' : (n : ℝ) * |θ| < ((Real.pi / 2) / |θ| + 1) * |θ| := mul_lt_mul_of_pos_right this hpos
    rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at h'; exact h'
  have hc := hcos n
  rw [← Real.cos_abs, abs_mul, Nat.abs_cast] at hc
  have := Real.cos_nonpos_of_pi_div_two_le_of_le hn1 (by linarith)
  linarith

theorem nsmul_nhds_aux (K : Type) [Field K] [NumberField K] (W : Set (FiniteAdeleRing (𝓞 K) K))
    (hW : W ∈ 𝓝 0) : ∃ U ∈ 𝓝 (0 : FiniteAdeleRing (𝓞 K) K), U ⊆ W ∧ ∀ x ∈ U, ∀ n : ℕ, n • x ∈ U := by
  have hopen : ∀ v : HeightOneSpectrum (𝓞 K),
      IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := fun _ => Valued.isOpen_valuationSubring _
  let f := RestrictedProduct.structureMap (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
    (fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) cofinite
  have e := RestrictedProduct.nhds_zero_eq_map_structureMap
    (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
    (B := fun v => v.adicCompletionIntegers K) hopen
  have hW' : f ⁻¹' W ∈ 𝓝 (0 : Π v : HeightOneSpectrum (𝓞 K), v.adicCompletionIntegers K) := by
    have : W ∈ 𝓝 (f 0) := hW
    rw [e] at this; exact this
  have hb : ∀ v : HeightOneSpectrum (𝓞 K), (𝓝 (0 : v.adicCompletionIntegers K)).HasBasis (fun _ => True)
      (fun γ : (MonoidWithZeroHom.ValueGroup₀ (MonoidWithZeroHom.ofClass (Valued.v (R := v.adicCompletion K))))ˣ =>
        Subtype.val ⁻¹' {x : v.adicCompletion K | Valued.v.restrict x < γ.1}) := by
    intro v
    have h := (Valued.hasBasis_nhds_zero (v.adicCompletion K) _).comap
      (Subtype.val : v.adicCompletionIntegers K → v.adicCompletion K)
    have e0 : 𝓝 (0 : v.adicCompletionIntegers K) =
        Filter.comap Subtype.val (𝓝 (0 : v.adicCompletion K)) := by
      rw [nhds_subtype_eq_comap]; rfl
    rw [e0]; exact h
  have hpi := Filter.hasBasis_pi hb
  rw [nhds_pi] at hW'
  obtain ⟨⟨I, γ⟩, ⟨hI, -⟩, hsub⟩ := hpi.mem_iff.1 hW'
  set P := I.pi fun i => Subtype.val ⁻¹' {x : i.adicCompletion K | Valued.v.restrict x < (γ i).1} with hP
  have hPn : P ∈ 𝓝 (0 : Π v : HeightOneSpectrum (𝓞 K), v.adicCompletionIntegers K) := by
    rw [nhds_pi]; exact hpi.mem_of_mem ⟨hI, fun _ _ => trivial⟩
  have hPs : ∀ x ∈ P, ∀ n : ℕ, n • x ∈ P := by
    intro x hx n i hi
    have hxi := hx i hi
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hxi ⊢
    induction n with
    | zero =>
      simp only [zero_smul, Pi.zero_apply, ZeroMemClass.coe_zero, map_zero]
      exact zero_lt_iff.2 (γ i).ne_zero
    | succ n ih =>
      rw [succ_nsmul, Pi.add_apply, AddMemClass.coe_add]
      exact Valuation.map_add_lt _ ih hxi
  refine ⟨f '' P, ?_, ?_, ?_⟩
  · have key : f '' P ∈ Filter.map f (𝓝 0) :=
      Filter.mem_map.2 (Filter.mem_of_superset hPn (Set.subset_preimage_image f P))
    rw [← e] at key; exact key
  · rintro _ ⟨x, hx, rfl⟩; exact hsub hx
  · rintro _ ⟨x, hx, rfl⟩ n
    exact ⟨n • x, hPs x hx n, rfl⟩

theorem efo_aux {F : Type} [Field F] [NumberField F] {ψ : AddChar (AF F) ℂ} (hψ : IsCharAF F ψ) :
    ∀ᶠ c : Af F in 𝓝 0, ψ (pairA F 0 c) = 1 := by
  have hc : Continuous fun c : Af F => ψ (pairA F 0 c) :=
    hψ.1.comp (continuous_const.prodMk continuous_id)
  have hW : {c : Af F | ‖ψ (pairA F 0 c) - 1‖ < 1} ∈ 𝓝 (0 : Af F) := by
    apply IsOpen.mem_nhds (isOpen_lt (continuous_norm.comp (hc.sub continuous_const)) continuous_const)
    show ‖ψ (pairA F 0 0) - 1‖ < 1
    rw [show pairA F 0 0 = 0 from rfl, AddChar.map_zero_eq_one, sub_self, norm_zero]
    exact one_pos
  obtain ⟨U, hU, hUW, hUn⟩ := nsmul_nhds_aux F _ hW
  filter_upwards [hU] with c hc'
  apply no_small_aux _ (hψ.2.1 _)
  intro n
  have h1 := hUW (hUn c hc' n)
  have h2 : pairA F 0 (n • c) = n • pairA F 0 c := by
    show ((0 : Ainf F), n • c) = n • ((0 : Ainf F), c)
    rw [Prod.smul_mk, smul_zero]
  simp only [Set.mem_setOf_eq] at h1
  rw [h2, AddChar.map_nsmul_eq_pow] at h1
  exact h1

/-- `cA D` as an `AF`-algebra equivalence. -/
noncomputable def cAeq_aux (D : D7) : AE D ≃ₐ[AF D.host.F] AE D :=
  AlgEquiv.ofAlgHom (Algebra.TensorProduct.map (AlgHom.id (AF D.host.F) (AF D.host.F)) D.sp.cm.sig)
    (Algebra.TensorProduct.map (AlgHom.id (AF D.host.F) (AF D.host.F)) D.sp.cm.sig)
    (by ext; simp [show ∀ e : D.host.E, D.sp.cm.sig e = star e from fun e => rfl])
    (by ext; simp [show ∀ e : D.host.E, D.sp.cm.sig e = star e from fun e => rfl])

theorem cAeq_apply_aux (D : D7) (z : AE D) : cAeq_aux D z = cA D z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r e => simp [cAeq_aux, cA, sigR]
  | add x y hx hy => simp only [map_add, hx, hy]


theorem trace_one_tmul_aux {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (R : Type) [CommRing R] [Algebra F R] (e : E) :
    Algebra.trace R (R ⊗[F] E) (1 ⊗ₜ e) = algebraMap F R (Algebra.trace F E e) := by
  classical
  let b := Module.Free.chooseBasis F E
  rw [Algebra.trace_eq_matrix_trace (Algebra.TensorProduct.basis R b), Algebra.trace_eq_matrix_trace b,
    Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Algebra.leftMulMatrix_eq_repr_mul, Algebra.TensorProduct.tmul_mul_tmul]

theorem trace_tmul_aux {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (R : Type) [CommRing R] [Algebra F R] (r : R) (e : E) :
    Algebra.trace R (R ⊗[F] E) (r ⊗ₜ e) = r * algebraMap F R (Algebra.trace F E e) := by
  have : (r ⊗ₜ e : R ⊗[F] E) = r • (1 ⊗ₜ e) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [this, map_smul, trace_one_tmul_aux, smul_eq_mul]

theorem trace_map_baseChange_aux {F E R R' : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R']
    (f : R →ₐ[F] R') (z : R ⊗[F] E) :
    f (Algebra.trace R (R ⊗[F] E) z) =
      Algebra.trace R' (R' ⊗[F] E) (Algebra.TensorProduct.map f (AlgHom.id F E) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r e => simp [trace_tmul_aux]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem part_cA_aux (D : D7) {R : Type} [CommRing R] [Algebra D.host.F R]
    (f : AF D.host.F →ₐ[D.host.F] R) (z : AE D) :
    Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E) (cA D z) =
      Algebra.TensorProduct.map (AlgHom.id D.host.F R) D.sp.cm.sig
        (Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r e => simp [cA, sigR]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem part_hO_zero_aux (D : D7) {R : Type} [CommRing R] [Algebra D.host.F R]
    (f : AF D.host.F →ₐ[D.host.F] R) (S T : HSp D) (x y : WO S T)
    (h : x.map (Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E)) = 0 ∨
      y.map (Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E)) = 0) :
    Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E) (hO S T x y) = 0 := by
  unfold hO
  simp only [map_sum, map_mul]
  rcases h with h | h
  · have hx : ∀ d a, Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E) (x d a) = 0 :=
      fun d a => by simpa using congrFun (congrFun h d) a
    simp [hx]
  · have hy : ∀ c b, Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E) (y c b) = 0 :=
      fun c b => by simpa using congrFun (congrFun h c) b
    simp [part_cA_aux, hy]

theorem part_symplO_aux (D : D7) {R : Type} [CommRing R] [Algebra D.host.F R]
    [FiniteDimensional D.host.F D.host.E]
    (f : AF D.host.F →ₐ[D.host.F] R) (S T : HSp D) (x y : WO S T)
    (h : x.map (Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E)) = 0 ∨
      y.map (Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E)) = 0) :
    f (symplO S T x y) = 0 := by
  unfold symplO
  rw [trace_map_baseChange_aux, map_mul, part_hO_zero_aux D f S T x y h, mul_zero, map_zero]

theorem fst_symplO_aux (D : D7) (S T : HSp D) (x y : WO S T)
    (h : x.map (infPart D) = 0 ∨ y.map (infPart D) = 0) : fstA D.host.F (symplO S T x y) = 0 := by
  haveI : FiniteDimensional D.host.F D.host.E := Module.Finite.of_restrictScalars_finite ℚ D.host.F D.host.E
  exact part_symplO_aux D (fstA D.host.F) S T x y h

theorem snd_symplO_aux (D : D7) (S T : HSp D) (x y : WO S T)
    (h : x.map (finPart D) = 0 ∨ y.map (finPart D) = 0) : sndA D.host.F (symplO S T x y) = 0 := by
  haveI : FiniteDimensional D.host.F D.host.E := Module.Finite.of_restrictScalars_finite ℚ D.host.F D.host.E
  exact part_symplO_aux D (sndA D.host.F) S T x y h



theorem symplO_eq_zero_aux (D : D7) (S T : HSp D) (x y : WO S T)
    (h1 : x.map (infPart D) = 0 ∨ y.map (infPart D) = 0)
    (h2 : x.map (finPart D) = 0 ∨ y.map (finPart D) = 0) : symplO S T x y = 0 := by
  have a := fst_symplO_aux D S T x y h1
  have b := snd_symplO_aux D S T x y h2
  exact Prod.ext a b

theorem symplOH_eq_zero_aux (D : D7) (S T : HSp D) (x y : WO S T)
    (h1 : x.map (infPart D) = 0 ∨ y.map (infPart D) = 0)
    (h2 : x.map (finPart D) = 0 ∨ y.map (finPart D) = 0) : symplOH S T x y = 0 := by
  unfold symplOH; rw [symplO_eq_zero_aux D S T x y h1 h2, mul_zero]


theorem isOpen_annSub_aux (hψ : IsCharAF D.host.F ψ) {a : WO S T} (ha : a.map (infPart D) = 0) :
    IsOpen (annSub ψ S T a : Set (WO S T)) := by
  haveI : IsModuleTopology (AF D.host.F) (AE D) := ⟨rfl⟩
  have hlin : ∀ c : AE D, Continuous fun z : AE D =>
      sndA D.host.F (Algebra.trace (AF D.host.F) (AE D) (c * z)) := by
    intro c
    have h1 : Continuous fun z : AE D => Algebra.trace (AF D.host.F) (AE D) (c * z) :=
      IsModuleTopology.continuous_of_linearMap
        ((Algebra.trace (AF D.host.F) (AE D)).comp (LinearMap.mulLeft (AF D.host.F) c))
    exact (@continuous_snd (Ainf D.host.F) (Af D.host.F) _ _).comp h1
  have hcA : Continuous (cA D) := by
    have := IsModuleTopology.continuous_of_linearMap (cAeq_aux D).toLinearMap
    exact this.congr fun z => cAeq_apply_aux D z
  have hc1 : Continuous fun u : WO S T => sndA D.host.F (symplOH S T u a) := by
    simp only [symplOH, symplO, hO, map_mul, Finset.mul_sum, map_sum]
    refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun l _ => ?_
    refine continuous_const.mul ?_
    have := (hlin (incA D D.host.xi0 * (incA D (S.gram⁻¹ i j) * cA D (a k j) * incA D (T.gram k l)))).comp
      ((continuous_apply i).comp (continuous_apply l) : Continuous fun u : WO S T => u l i)
    refine this.congr fun u => ?_
    simp only [Function.comp, mul_assoc]
  have hc2 : Continuous fun u : WO S T => sndA D.host.F (symplOH S T a u) := by
    simp only [symplOH, symplO, hO, map_mul, Finset.mul_sum, map_sum]
    refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun l _ => ?_
    refine continuous_const.mul ?_
    have := (hlin (incA D D.host.xi0 * incA D (S.gram⁻¹ i j) * incA D (T.gram k l) * a l i)).comp
      (hcA.comp ((continuous_apply j).comp (continuous_apply k) : Continuous fun u : WO S T => u k j))
    refine this.congr fun u => ?_
    simp only [Function.comp]
    congr 2; ring
  have hhalf : ∀ u v : WO S T, (u.map (infPart D) = 0 ∨ v.map (infPart D) = 0) →
      symplOH S T u v = pairA D.host.F 0 (sndA D.host.F (symplOH S T u v)) := by
    intro u v h
    refine Prod.ext ?_ rfl
    show fstA D.host.F (symplOH S T u v) = 0
    rw [symplOH, map_mul, fst_symplO_aux D S T u v h, mul_zero]
  have hE := efo_aux hψ
  have t1 : Filter.Tendsto (fun u : WO S T => sndA D.host.F (symplOH S T u a)) (𝓝 0) (𝓝 0) := by
    have := hc1.tendsto 0
    simp only [symplOH_zero_left, map_zero] at this
    exact this
  have t2 : Filter.Tendsto (fun u : WO S T => sndA D.host.F (symplOH S T a u)) (𝓝 0) (𝓝 0) := by
    have := hc2.tendsto 0
    simp only [symplOH_zero_right, map_zero] at this
    exact this
  apply AddSubgroup.isOpen_of_mem_nhds _ (g := 0)
  filter_upwards [t1.eventually hE, t2.eventually hE] with u h1 h2
  exact ⟨by rw [hhalf u a (Or.inr ha)]; exact h1, by rw [hhalf a u (Or.inl ha)]; exact h2⟩

theorem solution (hψ : IsCharAF D.host.F ψ) {a : WO S T} (ha : a.map (infPart D) = 0) {f : WO S T → ℂ}
    (hf : IsThetaFunO ψ S T f) : IsThetaFunO ψ S T (heisO ψ S T a f) := by
  obtain ⟨hq, ⟨U, hU, hUl⟩, hc, hs⟩ := hf
  have hneg : ∀ x, ψ x * ψ (-x) = 1 := fun x => by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  haveI : IsModuleTopology (AF D.host.F) (AE D) := ⟨rfl⟩
  have hcont : Continuous fun u : WO S T => symplOH S T u a := by
    simp only [symplOH, symplO, hO, Finset.mul_sum, map_sum]
    refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun l _ => ?_
    refine continuous_const.mul ?_
    have h1 : Continuous fun z : AE D => Algebra.trace (AF D.host.F) (AE D)
        (incA D D.host.xi0 * (incA D (S.gram⁻¹ i j) * cA D (a k j) * incA D (T.gram k l)) * z) :=
      IsModuleTopology.continuous_of_linearMap
        ((Algebra.trace (AF D.host.F) (AE D)).comp (LinearMap.mulLeft (AF D.host.F)
          (incA D D.host.xi0 * (incA D (S.gram⁻¹ i j) * cA D (a k j) * incA D (T.gram k l)))))
    have := h1.comp ((continuous_apply i).comp (continuous_apply l) : Continuous fun u : WO S T => u l i)
    refine this.congr fun u => ?_
    simp only [Function.comp, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro γ w
    simp only [heisO]
    rw [add_assoc, hq, symplOH_add_left, symplOH_add_right, neg_add, AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul]
    have := hneg (symplOH S T (ratW T S γ) a)
    linear_combination (ψ (symplOH S T w a) * ψ (-symplOH S T (ratW T S γ) w) * f (w + a)) * this
  · refine ⟨U ⊓ annSub ψ S T a, hU.inter (isOpen_annSub_aux hψ ha), ?_⟩
    rintro u ⟨huU, hua⟩ hu
    have hua' : ψ (symplOH S T u a) = 1 ∧ ψ (symplOH S T a u) = 1 := hua
    have hfu := hUl u huU hu
    funext w
    have e1 := congrFun hfu (w + a)
    simp only [heisO] at e1 ⊢
    rw [← e1, symplOH_add_left, symplOH_add_left, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
      hua'.1, hua'.2, add_right_comm w u a]
    ring
  · exact (hψ.1.comp hcont).mul (hc.comp (continuous_id.add continuous_const))
  · intro k L hL hLf w
    have e : (fun t => heisO ψ S T a f (w + L t)) = fun t => ψ (symplOH S T w a) * f ((w + a) + L t) := by
      funext t
      simp only [heisO]
      rw [symplOH_add_left, symplOH_eq_zero_aux D S T (L t) a (Or.inr ha) (Or.inl (hLf t)), add_zero,
        add_right_comm]
    rw [e]
    exact contDiff_const.mul (hs k L hL hLf (w + a))

