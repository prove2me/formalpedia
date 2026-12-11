-- Prove2me | Definitions.hex_c5.hex_31.Def_EulerChunk3641_018db
-- name    : EulerChunk3641_018db
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:44:27.315997+00:00
-- url     : https://prove2.me/theorems/c531e3c3-4d76-5ce4-a07e-3be6c6c0dbc5
-- title:
--   EulerChunk3641_018db
-- statement:
--   EulerChunk3641_018db is the next chunk of the Euler equation development (POST-SEQUENCE row112, order idx128, pred 018da row111), importing only the published server module Def_EulerChunk3641_018da (sole L1 SERVER; PUBLISHED run495 3rd poll, job c4ea3476, tid fde1f32a, server sha e74175f8). It carries the EulerChunkUnit sections verbatim from the canonical chunk_018db modulo imports (127 canonical imports stripped, body byte-identical from first section EulerChunkUnit; metadata FULL64==disk). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_018da; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent); gate495 own olean-deleted rebuild EXIT0 Built Definitions.Def_EulerChunk3641_018db (7.1s) WALL 8.52s <=120s pinned v4.33.1 shared-cache euler-chunk sandbox (sandbox file byte-identical to staged successor, sha asserted), FULL64 recomputed fresh == keeper metadata handoffs/euler/018db-successor/metadata.json.

import Definitions.hex_fd.hex_e1.Def_EulerChunk3641_018da

section EulerChunkUnit

/-! Genuine linear restriction of smooth coefficient fields, including
the exact spatial tensors and preservation of actual time derivatives. -/

noncomputable section


open scoped ContDiff BoundedContinuousFunction BigOperators

universe u

namespace SmoothTimeField

variable {K E F V : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (F [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (F [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (F →ᵇ (F [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (F →ᵇ (F [×n]→L[ℝ] V)) := inferInstance

def precompLinear (A : SmoothTimeField K E V) (L : F →L[ℝ] E) :
    SmoothTimeField K F V where
  field := (BoundedContinuousFunction.compContinuousCLM V ℝ ⟨L,L.continuous⟩).compLeftContinuous ℝ K A.field
  smooth t := (A.smooth t).comp_continuousLinearMap
  jet n := ((BoundedContinuousFunction.compContinuousCLM (F [×n]→L[ℝ] V) ℝ ⟨L,L.continuous⟩).compLeftContinuous ℝ K)
    (mapPath (ContinuousMultilinearMap.compContinuousLinearMapL (F := V) (fun _ : Fin n => L)) (A.jet n))
  jet_eq n t x := by
    change (A.jet n t (L x)).compContinuousLinearMap (fun _ : Fin n => L) =
      iteratedFDeriv ℝ n ((A.field t : E → V) ∘ L) x
    rw [A.jet_eq]
    exact (L.iteratedFDeriv_comp_right (A.smooth t) x ENat.LEInfty.out).symm

@[simp] theorem precompLinear_apply (A : SmoothTimeField K E V) (L : F →L[ℝ] E)
    (t : K) (x : F) : (A.precompLinear L).field t x = A.field t (L x) := rfl

@[simp] theorem precompLinear_jet_apply (A : SmoothTimeField K E V) (L : F →L[ℝ] E)
    (n : ℕ) (t : K) (x : F) :
    (A.precompLinear L).jet n t x = (A.jet n t (L x)).compContinuousLinearMap (fun _ : Fin n => L) := rfl

theorem precompLinear_jet_norm_le (A : SmoothTimeField K E V) (L : F →L[ℝ] E) (n : ℕ) :
    ‖(A.precompLinear L).jet n‖ ≤ ‖A.jet n‖ * ‖L‖^n := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))).2
  intro t
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))).2
  intro x
  rw [precompLinear_jet_apply]
  have hh := (A.jet n t (L x)).norm_compContinuousLinearMap_le (fun _ : Fin n => L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (((A.jet n t).norm_coe_le_norm (L x)).trans ((A.jet n).norm_coe_le_norm t))
    (pow_nonneg (norm_nonneg _) _))

end SmoothTimeField

namespace SmoothTimeField

open Set

variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T : ℝ} {hT : 0 ≤ T}

theorem TimeDerivative.precompLinear (L : F →L[ℝ] E)
    {A A₁ : SmoothTimeField (Icc (0 : ℝ) T) E V}
    (h : TimeDerivative T hT A A₁) :
    TimeDerivative T hT (A.precompLinear L) (A₁.precompLinear L) := by
  intro t x
  exact h t (L x)

end SmoothTimeField
end
end EulerChunkUnit

section EulerChunkUnit

/-! A continuous multilinear map with continuous-path values gives a
genuine continuous path of tensors. Finite spatial coordinates establish
continuity; the actual operator norm is preserved without a coordinate
count in the bound. -/

noncomputable section


open scoped ContDiff

namespace EulerFinitePathTensor

variable {K E V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private def coordinates (n : ℕ) :
    (E [×n]→L[ℝ] V) →L[ℝ] ((Fin n → Fin (Module.finrank ℝ E)) → V) :=
  ContinuousLinearMap.pi (fun w =>
    (ContinuousLinearMap.id ℝ (E [×n]→L[ℝ] V)).flipMultilinear
      (fun i => Module.finBasis ℝ E (w i)))

omit [FiniteDimensional ℝ V] in
private theorem coordinates_injective (n : ℕ) :
    Function.Injective (coordinates (E := E) (V := V) n) := by
  intro A B h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin n => Module.finBasis ℝ E)
  intro w
  exact congrFun h w

private def reassembly (n : ℕ) :
    ((Fin n → Fin (Module.finrank ℝ E)) → V) →L[ℝ] (E [×n]→L[ℝ] V) :=
  ((coordinates (E := E) (V := V) n).toLinearMap.leftInverse).toContinuousLinearMap

private theorem reassembly_coordinates (n : ℕ) (A : E [×n]→L[ℝ] V) :
    reassembly n (coordinates n A) = A :=
  LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (coordinates_injective n)) A

def tensorPath (n : ℕ) (A : E [×n]→L[ℝ] C(K,V)) : C(K, E [×n]→L[ℝ] V) where
  toFun t := reassembly n (fun w => A (fun i => Module.finBasis ℝ E (w i)) t)
  continuous_toFun := (reassembly (E := E) (V := V) n).continuous.comp
    (continuous_pi (fun w => (A (fun i => Module.finBasis ℝ E (w i))).continuous))

omit [CompactSpace K] in
theorem tensorPath_eq (n : ℕ) (A : E [×n]→L[ℝ] C(K,V)) (t : K) :
    tensorPath n A t = (ContinuousMap.evalCLM ℝ t).compContinuousMultilinearMap A := by
  change reassembly n
    (coordinates n ((ContinuousMap.evalCLM ℝ t).compContinuousMultilinearMap A)) = _
  exact reassembly_coordinates n _

omit [CompactSpace K] in
@[simp] theorem tensorPath_apply (n : ℕ) (A : E [×n]→L[ℝ] C(K,V))
    (t : K) (v : Fin n → E) : tensorPath n A t v = A v t := by
  rw [tensorPath_eq]
  rfl

theorem tensorPath_norm_le (n : ℕ) (A : E [×n]→L[ℝ] C(K,V)) :
    ‖tensorPath n A‖ ≤ ‖A‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).2
  intro t
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg A)
  intro v
  rw [tensorPath_apply]
  exact ((A v).norm_coe_le_norm t).trans (A.le_opNorm v)

def tensorPathLinear (n : ℕ) :
    (E [×n]→L[ℝ] C(K,V)) →ₗ[ℝ] C(K, E [×n]→L[ℝ] V) where
  toFun := tensorPath n
  map_add' A B := by
    apply ContinuousMap.ext
    intro t
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [tensorPath_apply, add_apply, ContinuousMap.add_apply]
  map_smul' c A := by
    apply ContinuousMap.ext
    intro t
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [tensorPath_apply, smul_apply,
      ContinuousMap.smul_apply, RingHom.id_apply]

def tensorPathMap (n : ℕ) :
    (E [×n]→L[ℝ] C(K,V)) →L[ℝ] C(K, E [×n]→L[ℝ] V) where
  toLinearMap := tensorPathLinear n
  cont := AddMonoidHomClass.continuous_of_bound (tensorPathLinear (K := K) (E := E) (V := V) n)
    1 (fun A => by
      change ‖tensorPath n A‖ ≤ 1 * ‖A‖
      simpa only [one_mul] using tensorPath_norm_le n A)

@[simp] theorem tensorPathMap_apply (n : ℕ) (A : E [×n]→L[ℝ] C(K,V))
    (t : K) (v : Fin n → E) : tensorPathMap n A t v = A v t := tensorPath_apply n A t v

theorem tensorPath_iteratedFDeriv (f : E → C(K,V)) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x : E) (t : K) :
    tensorPathMap n (iteratedFDeriv ℝ n f x) t =
      iteratedFDeriv ℝ n (fun y => f y t) x := by
  change tensorPath n (iteratedFDeriv ℝ n f x) t = _
  rw [tensorPath_eq]
  exact ((ContinuousMap.evalCLM ℝ t).iteratedFDeriv_comp_left hf.contDiffAt
    ENat.LEInfty.out).symm

end EulerFinitePathTensor
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual tensor-path map commutes with the initial value and the
Bochner time integral. These identities permit differentiation of a
path-space integral equation at every spatial order. -/

noncomputable section


namespace EulerFinitePathTensor

open Set EulerContinuousTimeIntegral EulerVolterraConvolution

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem tensorPath_const {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (n : ℕ) (A : E [×n]→L[ℝ] V) :
    tensorPathMap n ((ContinuousLinearMap.const ℝ K).compContinuousMultilinearMap A) =
      (ContinuousLinearMap.const ℝ K) A := by
  apply ContinuousMap.ext
  intro t
  apply ContinuousMultilinearMap.ext
  intro v
  rw [tensorPathMap_apply]
  rfl

theorem tensorPath_integral (T : ℝ) (hT : 0 ≤ T) (n : ℕ)
    (A : E [×n]→L[ℝ] C(Icc (0 : ℝ) T,V)) :
    tensorPathMap n ((integral T hT).compContinuousMultilinearMap A) =
      integral T hT (tensorPathMap n A) := by
  apply ContinuousMap.ext
  intro t
  apply ContinuousMultilinearMap.ext
  intro v
  rw [tensorPathMap_apply]
  let ev : (E [×n]→L[ℝ] V) →L[ℝ] V :=
    (ContinuousLinearMap.id ℝ (E [×n]→L[ℝ] V)).flipMultilinear v
  change (∫ s in (0 : ℝ)..(t : ℝ), extendPath T hT (A v) s) =
    ev (∫ s in (0 : ℝ)..(t : ℝ), extendPath T hT (tensorPathMap n A) s)
  have he : extendPath T hT (A v) =
      fun s => ev (extendPath T hT (tensorPathMap n A) s) := by
    funext s
    change A v (projIcc 0 T hT s) = tensorPathMap n A (projIcc 0 T hT s) v
    rw [tensorPathMap_apply]
  rw [he]
  exact ev.intervalIntegral_comp_comm
    ((extendPath_continuous T hT (tensorPathMap n A)).intervalIntegrable 0 t)

end EulerFinitePathTensor
end
end EulerChunkUnit

section EulerChunkUnit

/-! An actual smooth family of time paths carries the differentiated time
equation at every spatial order. This is proved by the bounded Bochner
integral identity, rather than assumed commutation of derivatives. -/

noncomputable section


open scoped ContDiff

namespace EulerSmoothPathTimeJets

open Set EulerContinuousTimeIntegral EulerVolterraConvolution EulerFinitePathTensor

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (T : ℝ) (hT : 0 ≤ T) (f q : E → C(Icc (0 : ℝ) T,V))
  (hf : ContDiff ℝ ∞ f) (hq : ContDiff ℝ ∞ q)

def jetFamily (n : ℕ) (x : E) : C(Icc (0 : ℝ) T,E [×n]→L[ℝ] V) :=
  tensorPathMap n (iteratedFDeriv ℝ n f x)

include hf in
theorem jetFamily_contDiff (n : ℕ) : ContDiff ℝ ∞ (jetFamily T f n) := by
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := E [×n]→L[ℝ] C(Icc (0 : ℝ) T,V))
    (F := C(Icc (0 : ℝ) T,E [×n]→L[ℝ] V)) (tensorPathMap n)).comp
    (hf.iteratedFDeriv_right (m := ∞) le_rfl)

include hf in
theorem jetFamily_apply (n : ℕ) (x : E) (t : Icc (0 : ℝ) T) :
    jetFamily T f n x t = iteratedFDeriv ℝ n (fun y => f y t) x :=
  tensorPath_iteratedFDeriv f hf n x t

variable (hd : ∀ x (t : Icc (0 : ℝ) T),
  HasDerivWithinAt (extendPath T hT (f x)) (q x t) (Icc (0 : ℝ) T) t)

include hf hq hd in
theorem jetFamily_integral (n : ℕ) (x : E) :
    jetFamily T f n x =
      (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T))
        ((ContinuousMap.evalCLM ℝ (⟨0,le_rfl,hT⟩ : Icc (0 : ℝ) T)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ n f x)) + integral T hT (jetFamily T q n x) := by
  let K : C(Icc (0 : ℝ) T,V) →L[ℝ] C(Icc (0 : ℝ) T,V) :=
    (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)).comp
      (ContinuousMap.evalCLM ℝ ⟨0,le_rfl,hT⟩)
  let J : C(Icc (0 : ℝ) T,V) →L[ℝ] C(Icc (0 : ℝ) T,V) := integral T hT
  have hfun : f = (K ∘ f) + (J ∘ q) := by
    funext y
    apply ContinuousMap.ext
    intro t
    have h := eq_initial_add_integral T hT (q y) (extendPath T hT (f y)) (hd y) t
    change f y t = f y ⟨0,le_rfl,hT⟩ + integral T hT (q y) t
    simpa only [extendPath, projIcc_of_mem hT t.property,
      projIcc_of_mem hT ⟨le_rfl,hT⟩] using h
  have hKf : ContDiff ℝ ∞ (K ∘ f) := K.contDiff.comp hf
  have hJq : ContDiff ℝ ∞ (J ∘ q) := J.contDiff.comp hq
  have hD := congrArg (fun g : E → C(Icc (0 : ℝ) T,V) => iteratedFDeriv ℝ n g x) hfun
  have hs := iteratedFDeriv_add_apply (i := n) (x := x)
    (hKf.contDiffAt.of_le ENat.LEInfty.out) (hJq.contDiffAt.of_le ENat.LEInfty.out)
  have hK := K.iteratedFDeriv_comp_left (x := x) hf.contDiffAt (ENat.LEInfty.out : (n : ℕ∞) ≤ (∞ : ℕ∞ω))
  have hJ := J.iteratedFDeriv_comp_left (x := x) hq.contDiffAt (ENat.LEInfty.out : (n : ℕ∞) ≤ (∞ : ℕ∞ω))
  have hjets := hD.trans (hs.trans (congrArg₂ (fun A B : E [×n]→L[ℝ] C(Icc (0 : ℝ) T,V) => A+B) hK hJ))
  have hp := congrArg (tensorPathMap n) hjets
  rw [map_add] at hp
  have hKi : tensorPathMap n (K.compContinuousMultilinearMap (iteratedFDeriv ℝ n f x)) =
      (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T))
        ((ContinuousMap.evalCLM ℝ (⟨0,le_rfl,hT⟩ : Icc (0 : ℝ) T)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ n f x)) :=
    tensorPath_const (E := E) (V := V) (K := Icc (0 : ℝ) T) n
      ((ContinuousMap.evalCLM ℝ (⟨0,le_rfl,hT⟩ : Icc (0 : ℝ) T)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ n f x))
  exact hp.trans (congrArg₂ (fun a b : C(Icc (0 : ℝ) T,E [×n]→L[ℝ] V) => a+b)
    hKi (tensorPath_integral T hT n _))

include hf hq hd in
theorem jetFamily_hasDerivWithinAt (n : ℕ) (x : E) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (jetFamily T f n x))
      (jetFamily T q n x t) (Icc (0 : ℝ) T) t := by
  have he := jetFamily_integral T hT f q hf hq hd n x
  have hfun := congrArg (fun p : C(Icc (0 : ℝ) T,E [×n]→L[ℝ] V) => extendPath T hT p) he
  rw [hfun]
  exact (integral_hasDerivWithinAt T hT (jetFamily T q n x) t).const_add _

end EulerSmoothPathTimeJets
end
end EulerChunkUnit

section EulerChunkUnit

/-! A literal time derivative of smooth bounded fields differentiates
every actual spatial jet, both pointwise and in the uniform field norm. -/

noncomputable section


open scoped ContDiff BoundedContinuousFunction

namespace SmoothTimeField

open Set EulerVolterraConvolution EulerSmoothPathTimeJets

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (T : ℝ) (hT : 0 ≤ T) (A A₁ : SmoothTimeField (Icc (0 : ℝ) T) E V)

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance

def sliceFamily (x : E) : C(Icc (0 : ℝ) T,V) :=
  A.superposition ((ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)) x)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
@[simp] theorem sliceFamily_apply (x : E) (t : Icc (0 : ℝ) T) :
    sliceFamily T A x t = A.field t x := rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem sliceFamily_contDiff : ContDiff ℝ ∞ (sliceFamily T A) :=
  A.superposition_contDiff.comp
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := E)
      (F := C(Icc (0 : ℝ) T,E)) (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)))

theorem sliceFamily_jet (n : ℕ) (x : E) (t : Icc (0 : ℝ) T) :
    jetFamily T (sliceFamily T A) n x t = A.jet n t x := by
  rw [jetFamily_apply T _ (sliceFamily_contDiff T A)]
  exact (A.jet_eq n t x).symm

theorem TimeDerivative.jet_pointwise (htime : TimeDerivative T hT A A₁)
    (n : ℕ) (x : E) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s => extendPath T hT (A.jet n) s x)
      (A₁.jet n t x) (Icc (0 : ℝ) T) t := by
  have hd : ∀ y (s : Icc (0 : ℝ) T),
      HasDerivWithinAt (extendPath T hT (sliceFamily T A y))
        (sliceFamily T A₁ y s) (Icc (0 : ℝ) T) s := fun y s => htime s y
  have h := jetFamily_hasDerivWithinAt T hT (sliceFamily T A) (sliceFamily T A₁)
    (sliceFamily_contDiff T A) (sliceFamily_contDiff T A₁) hd n x t
  have he : extendPath T hT (jetFamily T (sliceFamily T A) n x) =
      fun s => extendPath T hT (A.jet n) s x := by
    funext s
    exact sliceFamily_jet T A n x (projIcc 0 T hT s)
  rw [he, sliceFamily_jet] at h
  exact h

theorem TimeDerivative.derivative (htime : TimeDerivative T hT A A₁) :
    TimeDerivative T hT A.derivative A₁.derivative := by
  intro t x
  let L := (continuousMultilinearCurryFin1 ℝ E V).toContinuousLinearEquiv.toContinuousLinearMap
  have h := L.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ)
    (TimeDerivative.jet_pointwise T hT A A₁ htime 1 x t)
  exact h

theorem TimeDerivative.jet_uniform (htime : TimeDerivative T hT A A₁)
    (n : ℕ) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (A.jet n))
      (A₁.jet n t) (Icc (0 : ℝ) T) t := by
  have h := EulerBoundedFieldTimeDerivative.hasDerivWithinAt T hT (A.jet n) (A₁.jet n)
    (fun s hs x => by
      simpa only [extendPath, projIcc_of_mem hT hs] using
        TimeDerivative.jet_pointwise T hT A A₁ htime n x ⟨s,hs⟩) t t.property
  simpa only [extendPath, projIcc_of_mem hT t.property] using h

end SmoothTimeField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Fixed bounded linear maps preserve the actual spatial and time jets of
smooth bounded coefficient paths. -/

noncomputable section


open scoped ContDiff BoundedContinuousFunction

universe u

namespace SmoothTimeField

variable {K E V W : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] W) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] W) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] W)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] W)) := inferInstance

def map (L : V →L[ℝ] W) (A : SmoothTimeField K E V) : SmoothTimeField K E W where
  field := mapPath L A.field
  smooth t := L.contDiff.comp (A.smooth t)
  jet n := mapPath
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => E) V W L) (A.jet n)
  jet_eq n t x := by
    change L.compContinuousMultilinearMap (A.jet n t x) =
      iteratedFDeriv ℝ n (L ∘ (A.field t : E → V)) x
    rw [A.jet_eq]
    exact (L.iteratedFDeriv_comp_left (A.smooth t).contDiffAt ENat.LEInfty.out).symm

@[simp] theorem map_apply (L : V →L[ℝ] W) (A : SmoothTimeField K E V) (t : K) (x : E) :
    (A.map L).field t x = L (A.field t x) := rfl

@[simp] theorem map_jet_apply (L : V →L[ℝ] W) (A : SmoothTimeField K E V)
    (n : ℕ) (t : K) (x : E) :
    (A.map L).jet n t x = L.compContinuousMultilinearMap (A.jet n t x) := rfl

theorem map_jet_norm_le (L : V →L[ℝ] W) (A : SmoothTimeField K E V) (n : ℕ) :
    ‖(A.map L).jet n‖ ≤ ‖L‖ * ‖A.jet n‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg L) (norm_nonneg _))).2
  intro t
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (norm_nonneg L) (norm_nonneg _))).2
  intro x
  rw [map_jet_apply]
  exact (L.norm_compContinuousMultilinearMap_le (A.jet n t x)).trans
    (mul_le_mul_of_nonneg_left
      (((A.jet n t).norm_coe_le_norm x).trans ((A.jet n).norm_coe_le_norm t)) (norm_nonneg L))

end SmoothTimeField

namespace SmoothTimeField

open Set

variable {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T : ℝ} {hT : 0 ≤ T}

theorem TimeDerivative.map (L : V →L[ℝ] W)
    {A A₁ : SmoothTimeField (Icc (0 : ℝ) T) E V}
    (h : TimeDerivative T hT A A₁) : TimeDerivative T hT (A.map L) (A₁.map L) := by
  intro t x
  exact L.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) (h t x)

end SmoothTimeField
end
end EulerChunkUnit


