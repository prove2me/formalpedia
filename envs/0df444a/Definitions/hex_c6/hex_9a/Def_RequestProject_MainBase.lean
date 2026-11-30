-- Prove2me | Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
-- name    : RequestProject_MainBase
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T13:54:08.98917+00:00
-- url     : https://prove2.me/theorems/c69a2146-9c57-5ac1-a814-f5d360d25f47
-- title:
--   Main Base
-- statement:
--   Definitions and structural lemmas for Main Base, from Quanyu Tang and Zuoqin Wang (QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version; see pinned Apache-2.0 LICENSE and README.md)'s pinned Strict Dirichlet Pólya inequality for bounded simply connected planar domains development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
section
open scoped InnerProductSpace ENNReal
abbrev L2N := lp (fun _ : ℕ => ℂ) 2
def shiftFun (x : ℕ → ℂ) : ℕ → ℂ := fun n => Nat.casesOn n 0 x
def shiftAdjFun (x : ℕ → ℂ) : ℕ → ℂ := fun n => x (n + 1)
lemma two_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
lemma memℓp_two_iff (f : ℕ → ℂ) : Memℓp f 2 ↔ Summable fun n => ‖f n‖ ^ (2 : ℝ) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), two_toReal]
lemma memℓp_shiftFun {x : ℕ → ℂ} (hx : Memℓp x 2) : Memℓp (shiftFun x) 2 := by
  rw [memℓp_two_iff] at hx ⊢
  rw [← summable_nat_add_iff 1]
  simpa [shiftFun] using hx
lemma memℓp_shiftAdjFun {x : ℕ → ℂ} (hx : Memℓp x 2) : Memℓp (shiftAdjFun x) 2 := by
  rw [memℓp_two_iff] at hx ⊢
  exact (summable_nat_add_iff 1).2 hx
lemma norm_sq_eq_tsum (x : L2N) : ‖x‖ ^ (2 : ℝ) = ∑' n, ‖x n‖ ^ (2 : ℝ) := by
  have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  simpa [two_toReal] using this
def shiftLM : L2N →ₗ[ℂ] L2N where
  toFun x := ⟨shiftFun x, memℓp_shiftFun x.2⟩
  map_add' x y := by
    ext n
    change shiftFun (↑(x + y)) n = (shiftFun (↑x) + shiftFun (↑y)) n
    rw [lp.coeFn_add]
    cases n <;> simp [shiftFun]
  map_smul' c x := by
    ext n
    change shiftFun (↑(c • x)) n = (c • shiftFun (↑x)) n
    rw [lp.coeFn_smul]
    cases n <;> simp [shiftFun]
def shiftAdjLM : L2N →ₗ[ℂ] L2N where
  toFun x := ⟨shiftAdjFun x, memℓp_shiftAdjFun x.2⟩
  map_add' x y := by
    ext n
    change shiftAdjFun (↑(x + y)) n = (shiftAdjFun (↑x) + shiftAdjFun (↑y)) n
    rw [lp.coeFn_add]
    simp [shiftAdjFun]
  map_smul' c x := by
    ext n
    change shiftAdjFun (↑(c • x)) n = (c • shiftAdjFun (↑x)) n
    rw [lp.coeFn_smul]
    simp [shiftAdjFun]
lemma norm_shiftLM (x : L2N) : ‖shiftLM x‖ = ‖x‖ := by
  have h1 := norm_sq_eq_tsum (shiftLM x)
  have hs : Summable fun n => ‖(shiftLM x) n‖ ^ (2 : ℝ) := (memℓp_two_iff _).1 (shiftLM x).2
  rw [hs.tsum_eq_zero_add] at h1
  simp only [show shiftLM x 0 = 0 from rfl,
    show ∀ n : ℕ, shiftLM x (n + 1) = x n from fun _ => rfl, norm_zero] at h1
  rw [Real.zero_rpow (by norm_num), zero_add, ← norm_sq_eq_tsum x] at h1
  have := (Real.rpow_left_injOn (by norm_num : (2 : ℝ) ≠ 0)) (norm_nonneg _) (norm_nonneg _) h1
  exact this
lemma norm_shiftAdjLM_le (x : L2N) : ‖shiftAdjLM x‖ ≤ ‖x‖ := by
  have h1 := norm_sq_eq_tsum (shiftAdjLM x)
  have h2 := norm_sq_eq_tsum x
  have hs : Summable fun n => ‖x n‖ ^ (2 : ℝ) := (memℓp_two_iff _).1 x.2
  rw [hs.tsum_eq_zero_add] at h2
  simp only [show ∀ n : ℕ, shiftAdjLM x n = x (n + 1) from fun _ => rfl] at h1
  have : ‖shiftAdjLM x‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (2 : ℝ) := by
    rw [h1, h2]; linarith [Real.rpow_nonneg (norm_nonneg (x 0)) (2 : ℝ)]
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 this
def shift : L2N →L[ℂ] L2N :=
  shiftLM.mkContinuous 1 fun x => by rw [one_mul, norm_shiftLM]
def shiftAdj : L2N →L[ℂ] L2N :=
  shiftAdjLM.mkContinuous 1 fun x => by rw [one_mul]; exact norm_shiftAdjLM_le x
@[simp] lemma shiftAdj_apply (x : L2N) (n : ℕ) : shiftAdj x n = x (n + 1) := rfl
def e0 : L2N := lp.single 2 0 (1 : ℂ)
def projE0 : L2N →L[ℂ] L2N := (innerSL ℂ e0).smulRight e0
def opX (k : ℝ) : L2N →L[ℂ] L2N := (-(Complex.I * k / 2)) • (shift + shiftAdj)
def opY (k : ℝ) : L2N →L[ℂ] L2N := ((k : ℂ) / 2) • (shiftAdj - shift)
end
section
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
def diagSum (A : E →L[ℂ] E) {n : ℕ} (v : Fin n → E) : ENNReal :=
  ∑ i, ENNReal.ofReal (RCLike.re ⟪v i, A (v i)⟫_ℂ)
def posTrace (A : E →L[ℂ] E) : ENNReal :=
  ⨆ (n : ℕ) (v : Fin n → E) (_ : Orthonormal ℂ v), diagSum A v
def kyFan (m : ℕ) (A : E →L[ℂ] E) : ENNReal :=
  ⨆ (n : ℕ) (_ : n ≤ m) (v : Fin n → E) (_ : Orthonormal ℂ v), diagSum A v
def spectralTail (m : ℕ) (A : E →L[ℂ] E) : ENNReal :=
  posTrace A - kyFan m A
def traceNorm (T : E →L[ℂ] E) : ENNReal :=
  ⨆ (n : ℕ) (u : Fin n → E) (v : Fin n → E) (_ : Orthonormal ℂ u) (_ : Orthonormal ℂ v),
    ∑ i, ‖⟪u i, T (v i)⟫_ℂ‖ₑ
def IsPosTraceClass (A : E →L[ℂ] E) : Prop :=
  A.IsPositive ∧ posTrace A < ⊤
end
section
open scoped InnerProductSpace
open MeasureTheory Set Filter Topology Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
def generator (U : ℝ → E →L[ℂ] E) (b t : ℝ) : E →L[ℂ] E :=
  (-Complex.I) • (star (U t) * derivWithin U (Icc 0 b) t)
structure IsAdmissiblePath (b : ℝ) (U : ℝ → E →L[ℂ] E) : Prop where
  pos : 0 < b
  unitary : ∀ t ∈ Icc 0 b, U t ∈ unitary (E →L[ℂ] E)
  start : U 0 = 1
  contDiff : ContDiffOn ℝ 1 U (Icc 0 b)
  /-- the generator is positive and trace class -/
  posTraceClass : ∀ t ∈ Icc 0 b, IsPosTraceClass (generator U b t)
  /-- the generator is continuous in trace norm -/
  traceNorm_continuous : ∀ t ∈ Icc 0 b,
    Tendsto (fun s => traceNorm (generator U b s - generator U b t)) (𝓝[Icc 0 b] t) (𝓝 0)
  /-- strict positivity of the generator for positive times -/
  strictPos : ∀ t ∈ Ioc 0 b, ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, generator U b t v⟫_ℂ
def crossingMult (U : ℝ → E →L[ℂ] E) (α t : ℝ) : ℕ∞ :=
  (Module.rank ℂ (LinearMap.ker
    ((U t - Complex.exp (α * Complex.I) • (1 : E →L[ℂ] E)) : E →ₗ[ℂ] E))).toENat
def crossingCount (U : ℝ → E →L[ℂ] E) (α : ℝ) (I : Set ℝ) : ℕ∞ :=
  ⨆ (s : Finset ℝ) (_ : ↑s ⊆ I), ∑ t ∈ s, crossingMult U α t
end
section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
open Classical in
/-- A solution of the linear operator equation `W' = C W`, `W(0) = I` on the set `T`
(chosen when one exists; `fun _ => I` otherwise). -/
def opODESol (C : ℝ → L2N →L[ℂ] L2N) (T : Set ℝ) : ℝ → L2N →L[ℂ] L2N :=
  if h : ∃ W : ℝ → L2N →L[ℂ] L2N, W 0 = 1 ∧ ∀ t ∈ T, HasDerivWithinAt W (C t * W t) T t
  then h.choose else fun _ => 1
variable (F : ℂ → ℂ) (k : ℝ)
def dAng (r θ : ℝ) : ℂ := I * r * exp (θ * I) * deriv F (r * exp (θ * I))
def jac (r θ : ℝ) : ℝ := r * ‖deriv F (r * exp (θ * I))‖ ^ 2
def coefAng (r θ : ℝ) : L2N →L[ℂ] L2N :=
  ((dAng F r θ).re : ℂ) • opX k + ((dAng F r θ).im : ℂ) • opY k
def coefRad (r : ℝ) : L2N →L[ℂ] L2N :=
  ((deriv F r).re : ℂ) • opX k + ((deriv F r).im : ℂ) • opY k
def holW (r : ℝ) : ℝ → L2N →L[ℂ] L2N := opODESol (coefAng F k r) (Icc 0 (2 * π))
def holR : ℝ → L2N →L[ℂ] L2N := opODESol (coefRad F k) (Ico 0 1)
def holV (r : ℝ) : L2N →L[ℂ] L2N := holW F k r (2 * π)
def holH (r : ℝ) : L2N →L[ℂ] L2N := star (holR F k r) * holV F k r * holR F k r
def holU (r : ℝ) : L2N →L[ℂ] L2N := star (holH F k r)
def holQ (r : ℝ) : L2N →L[ℂ] L2N :=
  ((k ^ 2 / 2 : ℝ) : ℂ) • (star (holR F k r) *
    (∫ θ in (0 : ℝ)..(2 * π), ((jac F r θ : ℝ) : ℂ) •
      (star (holW F k r θ) * projE0 * holW F k r θ)) * holR F k r)
def holL (r : ℝ) : L2N →L[ℂ] L2N := holH F k r * holQ F k r * star (holH F k r)
end
section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
def picardTerm (C : ℝ → 𝔸) : ℕ → ℝ → 𝔸
  | 0 => fun _ => 1
  | n + 1 => fun t => ∫ s in (0 : ℝ)..t, C s * picardTerm C n s
variable [CompleteSpace 𝔸]
def picardSol (C : ℝ → 𝔸) (t : ℝ) : 𝔸 := ∑' n, picardTerm C n t
section Unitary
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
end Unitary
end
section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (F : ℂ → ℂ) (k : ℝ)
variable {F}
end
section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
end
section
open Complex Metric Filter Topology Set
end
section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
def holA (F : ℂ → ℂ) (k r : ℝ) : L2N →L[ℂ] L2N :=
  ∫ θ in (0 : ℝ)..(2 * π), ((jac F r θ : ℝ) : ℂ) •
    (star (holW F k r θ) * projE0 * holW F k r θ)
variable {G : ℂ → ℂ} (k : ℝ)
def coordCLM (n : ℕ) : L2N →L[ℂ] ℂ := innerSL ℂ (lp.single 2 n (1 : ℂ))
@[simp] lemma coordCLM_apply (n : ℕ) (x : L2N) : coordCLM n x = x n := by
  simp [coordCLM, lp.inner_single_left]
end
section
open MeasureTheory
def testFunctions (Ω : Set ℂ) : Submodule ℝ (ℂ → ℝ) where
  carrier := {u | ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := by
    rintro u v ⟨hu, hu', hu''⟩ ⟨hv, hv', hv''⟩
    exact ⟨hu.add hv, hu'.add hv', (tsupport_add u v).trans (Set.union_subset hu'' hv'')⟩
  smul_mem' := by
    rintro c u ⟨hu, hu', hu''⟩
    refine ⟨hu.const_smul c, HasCompactSupport.smul_left (f := fun _ => c) hu', ?_⟩
    exact (tsupport_smul_subset_right (fun _ => c) u).trans hu''
def dirichletEnergy (u : ℂ → ℝ) : ENNReal :=
  ∫⁻ z, ‖fderiv ℝ u z‖ₑ ^ 2
def l2NormSq (u : ℂ → ℝ) : ENNReal :=
  ∫⁻ z, ‖u z‖ₑ ^ 2
def rayleigh (u : ℂ → ℝ) : ENNReal :=
  dirichletEnergy u / l2NormSq u
def dirichletEigenvalue (Ω : Set ℂ) (j : ℕ) : ENNReal :=
  ⨅ (V : Submodule ℝ (ℂ → ℝ)) (_ : V ≤ testFunctions Ω) (_ : Module.finrank ℝ V = j),
    ⨆ (u : ℂ → ℝ) (_ : u ∈ V) (_ : u ≠ 0), rayleigh u
end
section
open MeasureTheory
@[simp] lemma dirichletEigenvalue_zero (Ω : Set ℂ) : dirichletEigenvalue Ω 0 = 0 := by
  refine le_antisymm ?_ bot_le
  unfold dirichletEigenvalue
  refine iInf_le_of_le ⊥ (iInf_le_of_le bot_le (iInf_le_of_le (finrank_bot ℝ _) ?_))
  refine iSup_le fun u => iSup_le fun hu => iSup_le fun hne => ?_
  exact absurd ((Submodule.mem_bot ℝ).1 hu) hne
end
section
open MeasureTheory Metric
end
section
open Complex Metric
def mob (a z : ℂ) : ℂ := (z - a) / (1 - (starRingEnd ℂ) a * z)
@[simp] lemma mob_self (a : ℂ) : mob a a = 0 := by simp [mob]
@[simp] lemma mob_zero (a : ℂ) : mob a 0 = -a := by simp [mob]
end
section
open Complex Metric Filter Topology Set
end
section
open Complex Metric Filter Topology Set
end
section
open Complex Metric Filter Topology Set
end
section
open Complex Metric Filter Topology Set
def Admissible (Ω : Set ℂ) (z₀ : ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f Ω ∧ InjOn f Ω ∧ MapsTo f Ω (ball 0 1) ∧ f z₀ = 0
end
section
open scoped InnerProductSpace NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
end
section
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
end
section
open scoped InnerProductSpace
open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
end
section
open scoped InnerProductSpace
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E] in
/-- Shortcut instance: real scalar multiplication on operators on a submodule is continuous
(instance search does not find it on its own, due to two `ℝ`-module structures on `K`). -/
instance continuousSMul_real_submodule_clm (K : Submodule ℂ E) :
    ContinuousSMul ℝ (K →L[ℂ] K) := ⟨by
  have : (fun p : ℝ × (K →L[ℂ] K) => p.1 • p.2) = fun p => ((p.1 : ℂ)) • p.2 := by
    ext p x; simp [Complex.coe_smul]
  rw [this]; fun_prop⟩
section Compress
variable (K : Submodule ℂ E) [FiniteDimensional ℂ K]
def compress (A : E →L[ℂ] E) : K →L[ℂ] K :=
  K.orthogonalProjection ∘L A ∘L K.subtypeL
end Compress
end
section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
end
section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
end
section
open scoped InnerProductSpace
open Module
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ} {T : F →ₗ[ℂ] F}
def obSpan {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℂ F) (s : Finset ι) :
    Submodule ℂ F :=
  Submodule.span ℂ (u '' (s : Set ι))
def topSpan (hT : T.IsSymmetric) (hn : finrank ℂ F = n) (k : Fin n) : Submodule ℂ F :=
  Submodule.span ℂ (Set.range fun j : {j : Fin n // j ≤ k} => hT.eigenvectorBasis hn j)
end
section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
section Adapted
variable {n : ℕ} {T₀ : F →ₗ[ℂ] F} (hT : T₀.IsSymmetric) (hn : finrank ℂ F = n)
def blockProj (v : ℝ) : F →ₗ[ℂ] F where
  toFun x := ∑ i ∈ Finset.univ.filter (fun i => hT.eigenvalues hn i = v),
    ⟪hT.eigenvectorBasis hn i, x⟫_ℂ • hT.eigenvectorBasis hn i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, smul_smul]
def pinch (D : F →ₗ[ℂ] F) : F →ₗ[ℂ] F :=
  ∑ v ∈ Finset.univ.image (hT.eigenvalues hn), blockProj hT hn v ∘ₗ D ∘ₗ blockProj hT hn v
end Adapted
section Perturbation
variable {n : ℕ}
end Perturbation
end
section
open scoped InnerProductSpace
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
def cayley (W : E →L[ℂ] E) : E →L[ℂ] E :=
  I • ((1 + W) * Ring.inverse (1 - W))
section
variable {W : E →L[ℂ] E}
end
end
section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
section RealAnalysis
end RealAnalysis
section Window
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
end Window
end
section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}
def IsPhaseLift (V A : ℝ → F →L[ℂ] F) (s : ℝ) (lam : Fin n → ℝ → ℝ) : Prop :=
  (∀ k, lam k 0 = 0) ∧ (∀ k, ContinuousOn (lam k) (Icc 0 s)) ∧
  (∀ t ∈ Icc 0 s, ∃ e : OrthonormalBasis (Fin n) ℂ F,
    ∀ k, V t (e k) = exp (lam k t * I) • e k) ∧
  (∀ t ∈ Ico 0 s, ∃ u : OrthonormalBasis (Fin n) ℂ F,
    ∀ k, HasDerivWithinAt (lam k) (RCLike.re ⟪u k, A t (u k)⟫_ℂ) (Ici t) t)
end
section
open scoped InnerProductSpace
open Module Filter Topology Set Complex MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}
end
section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
end
section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
end
section
open scoped InnerProductSpace
open MeasureTheory Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
namespace IsAdmissiblePath
variable {b : ℝ} {U : ℝ → E →L[ℂ] E}
end IsAdmissiblePath
end
section
open scoped InnerProductSpace
open Set Metric Filter Topology Complex
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
end
section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
end
section
open scoped InnerProductSpace
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
end
section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
section FiniteDim
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
end FiniteDim
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
end
section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
section Chord
end Chord
section General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
end General
section FiniteDim
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
end FiniteDim
end
section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
end
section
open MeasureTheory Set Metric Filter Topology Complex
end
section
open MeasureTheory Set Metric Filter Topology Complex
end
section
open MeasureTheory Set Metric Filter Topology Complex
end
section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
def arcForm (U : E →L[ℂ] E) (c : ℝ) : E →L[ℂ] E :=
  (c : ℂ) • ((2 : ℂ) • 1 - U - star U) + I • (U - star U)
end
section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
instance fact_two_pi_pos : Fact (0 < 2 * π) := ⟨by positivity⟩
abbrev CircFun := C(AddCircle (2 * π), ℂ)
def lpEvalZ (j : ℤ) : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] ℂ :=
    LinearMap.mkContinuous
    { toFun := fun x => x j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun x => by
      change ‖x j‖ ≤ 1 * ‖x‖
      simpa using lp.norm_apply_le_norm (by norm_num) x j)
lemma memℓp_shiftZ (x : lp (fun _ : ℤ => ℂ) 2) :
    Memℓp (fun n : ℕ => x ((n : ℤ) + 1)) 2 := by
  have hx := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)] at hx ⊢
  exact hx.comp_injective (fun a b h => by simpa using h)
def shiftZ : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] L2N :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n : ℕ => x ((n : ℤ) + 1), memℓp_shiftZ x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun x => by
      rw [one_mul]
      have h1 := norm_sq_eq_tsum (⟨fun n : ℕ => x ((n : ℤ) + 1), memℓp_shiftZ x⟩ : L2N)
      have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ENNReal).toReal) x
      have hs : Summable fun n : ℤ => ‖x n‖ ^ (2 : ℝ) := by
        have := (lp.memℓp x)
        rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)] at this
        simpa using this
      have hle : ‖(⟨fun n : ℕ => x ((n : ℤ) + 1), memℓp_shiftZ x⟩ : L2N)‖ ^ (2 : ℝ) ≤
          ‖x‖ ^ (2 : ℝ) := by
        rw [h1]
        simp only [ENNReal.toReal_ofNat] at h2
        rw [h2]
        exact (hs.comp_injective (fun a b h => by simpa using h)).tsum_le_tsum_of_inj _
          (fun a b h => by simpa using h) (fun _ _ => by positivity) (fun _ => le_rfl) hs
      exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 hle)
def circCoeff (j : ℤ) : CircFun →L[ℂ] ℂ :=
  lpEvalZ j ∘L (fourierBasis (T := 2 * π)).repr.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    ContinuousMap.toLp (E := ℂ) 2 (@AddCircle.haarAddCircle (2 * π) _) ℂ
def circPos : CircFun →L[ℂ] L2N :=
  shiftZ ∘L (fourierBasis (T := 2 * π)).repr.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    ContinuousMap.toLp (E := ℂ) 2 (@AddCircle.haarAddCircle (2 * π) _) ℂ
def herglotzPhase (k : ℝ) : ℂ →L[ℝ] CircFun :=
  (-(I * k / 2)) • ((ContinuousLinearMap.id ℝ ℂ).smulRight (fourier (-1) : CircFun) +
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).smulRight (fourier 1 : CircFun))
def herglotzDir (k : ℝ) (a : CircFun) (z : ℂ) : CircFun :=
  a * NormedSpace.exp (herglotzPhase k z)
def herglotzWave (k : ℝ) (a : CircFun) (z : ℂ) : ℂ := circCoeff 0 (herglotzDir k a z)
def herglotzVec (k : ℝ) (a : CircFun) (z : ℂ) : L2N := circPos (herglotzDir k a z)
end
section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
variable (F : ℂ → ℂ) (k : ℝ)
end
end
end


