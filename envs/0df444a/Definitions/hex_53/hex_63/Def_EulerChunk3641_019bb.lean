-- Prove2me | Definitions.hex_53.hex_63.Def_EulerChunk3641_019bb
-- name    : EulerChunk3641_019bb
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:30:42.904935+00:00
-- url     : https://prove2.me/theorems/5363d379-eacb-5ebf-bb63-00d13181e942
-- title:
--   EulerChunk3641_019bb
-- statement:
--   EulerChunk3641_019bb is the next chunk of the Euler equation development (POST-SEQUENCE row121, order idx137, pred 019ba row120), importing only the published server module Def_EulerChunk3641_019ba (sole L1 SERVER; PUBLISHED run512 2nd poll, job b7ad6a2e, tid c82de052-114a-5c17-8597-5f80868abdcc, server sha 03286e01 == posted). It carries the EulerChunkUnit sections verbatim from the canonical chunk_019bb modulo imports (107 canonical imports stripped incl trailing trap lines 106-108 importing 019a/019bz/019ba after blank, body byte-identical from first section line109; metadata FULL64==disk recomputed fresh gate512, sole-L1 header COMPLETE per staging metadata: olean-deleted fresh build EXIT0 genuine Built 7.2s). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_019ba exactly; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/maxRecDepth/axiom absent); gate512 own olean-deleted rebuild EXIT0 Built Definitions.Def_EulerChunk3641_019bb (7.1s) WALL 8.69s <=120s pinned v4.33.1 shared-cache euler-chunk sandbox (sandbox file byte-identical to staged successor, sha asserted; sandbox-clear cwd-scoped pgrep first, cleared after 5s in-process wait), FULL64 recomputed fresh == staging metadata handoffs/euler/019bb-successor/metadata.json (a693a89f). Gate order ...019bz->019ba(PUBLISHED run512)->019bb, one step per run.

import Definitions.hex_c8.hex_2d.Def_EulerChunk3641_019ba

section EulerChunkUnit

/-! Constructing literal bounded smooth coefficient paths from an actual
smooth path family and uniform bounds on its differentiated evolution. -/

noncomputable section


open scoped ContDiff BoundedContinuousFunction

namespace SmoothTimeField

open Set EulerSmoothPathTimeJets EulerBoundedPathFamily EulerVolterraConvolution

variable {E V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (T : ℝ) (hT : 0 ≤ T) (f q : E → C(Icc (0 : ℝ) T,V))
  (hf : ContDiff ℝ ∞ f) (hq : ContDiff ℝ ∞ q)
  (hd : ∀ x (t : Icc (0 : ℝ) T),
    HasDerivWithinAt (extendPath T hT (f x)) (q x t) (Icc (0 : ℝ) T) t)
  (C D : ℕ → ℝ)
  (hC : ∀ n t x, ‖iteratedFDeriv ℝ n (fun y => f y t) x‖ ≤ C n)
  (hD : ∀ n t x, ‖iteratedFDeriv ℝ n (fun y => q y t) x‖ ≤ D n)

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
include hC in
private theorem value_bound (t : Icc (0 : ℝ) T) (x : E) : ‖f x t‖ ≤ C 0 := by
  simpa only [norm_iteratedFDeriv_zero] using hC 0 t x

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
include hT hD in
private theorem derivativeBound_nonneg (n : ℕ) : 0 ≤ D n :=
  (norm_nonneg _).trans (hD n ⟨0,le_rfl,hT⟩ 0)

def ofPathFamily : SmoothTimeField (Icc (0 : ℝ) T) E V where
  field := boundedPath T hT f q hf.continuous (C 0) (D 0)
    (value_bound T f C hC) (derivativeBound_nonneg T hT q D hD 0)
    (value_bound T q D hD) hd
  smooth t := by
    change ContDiff ℝ ∞ (fun x => f x t)
    exact (ContinuousMap.evalCLM ℝ t).contDiff.comp hf
  jet n := boundedPath T hT (jetFamily T f n) (jetFamily T q n)
    (jetFamily_contDiff T f hf n).continuous (C n) (D n)
    (fun t x => by rw [jetFamily_apply T f hf]; exact hC n t x)
    (derivativeBound_nonneg T hT q D hD n)
    (fun t x => by rw [jetFamily_apply T q hq]; exact hD n t x)
    (jetFamily_hasDerivWithinAt T hT f q hf hq hd n)
  jet_eq n t x := jetFamily_apply T f hf n x t

@[simp] theorem ofPathFamily_apply (t : Icc (0 : ℝ) T) (x : E) :
    (ofPathFamily T hT f q hf hq hd C D hC hD).field t x = f x t := rfl

@[simp] theorem ofPathFamily_jet_apply (n : ℕ) (t : Icc (0 : ℝ) T) (x : E) :
    (ofPathFamily T hT f q hf hq hd C D hC hD).jet n t x =
      iteratedFDeriv ℝ n (fun y => f y t) x :=
  jetFamily_apply T f hf n x t

theorem ofPathFamily_jet_norm (n : ℕ) :
    ‖(ofPathFamily T hT f q hf hq hd C D hC hD).jet n‖ ≤ C n := by
  have hnonneg : 0 ≤ C n := (norm_nonneg _).trans (hC n ⟨0,le_rfl,hT⟩ 0)
  apply (ContinuousMap.norm_le _ hnonneg).2
  intro t
  apply (BoundedContinuousFunction.norm_le hnonneg).2
  intro x
  rw [ofPathFamily_jet_apply]
  exact hC n t x

theorem ofPathFamily_field_norm :
    ‖(ofPathFamily T hT f q hf hq hd C D hC hD).field‖ ≤ C 0 := by
  have hnonneg : 0 ≤ C 0 := (norm_nonneg _).trans (hC 0 ⟨0,le_rfl,hT⟩ 0)
  apply (ContinuousMap.norm_le _ hnonneg).2
  intro t
  apply (BoundedContinuousFunction.norm_le hnonneg).2
  intro x
  exact value_bound T f C hC t x

end SmoothTimeField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Joint time-space differentiability of a genuine smooth family of
continuous paths, and the actual mixed derivative of its spatial Jacobian. -/

noncomputable section


open scoped ContDiff Topology

namespace EulerSmoothPathJoint

open Set Filter EulerVolterraConvolution EulerSmoothPathTimeJets

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (T : ℝ) (hT : 0 ≤ T) (f q : E → C(Icc (0 : ℝ) T,V))

def timeSlice (t : ℝ) (x : E) : V := extendPath T hT (f x) t

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem timeSlice_joint_continuous (hf : Continuous f) :
    Continuous (Function.uncurry (timeSlice T hT f)) := by
  unfold timeSlice extendPath
  fun_prop

def spatialDerivative (x : E) : C(Icc (0 : ℝ) T,E →L[ℝ] V) :=
  ((continuousMultilinearCurryFin1 ℝ E V).toContinuousLinearEquiv.toContinuousLinearMap.compLeftContinuous
    ℝ (Icc (0 : ℝ) T)) (jetFamily T f 1 x)

theorem spatialDerivative_contDiff (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (spatialDerivative T f) := by
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(Icc (0 : ℝ) T,E [×1]→L[ℝ] V)) (F := C(Icc (0 : ℝ) T,E →L[ℝ] V))
    ((continuousMultilinearCurryFin1 ℝ E V).toContinuousLinearEquiv.toContinuousLinearMap.compLeftContinuous
      ℝ (Icc (0 : ℝ) T))).comp (jetFamily_contDiff T f hf 1)

theorem spatialDerivative_apply (hf : ContDiff ℝ ∞ f) (x : E) (t : Icc (0 : ℝ) T) :
    spatialDerivative T f x t = fderiv ℝ (fun y => f y t) x := by
  change continuousMultilinearCurryFin1 ℝ E V (jetFamily T f 1 x t) = _
  rw [jetFamily_apply T f hf]
  apply ContinuousLinearMap.ext
  intro v
  rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  simp

theorem timeSlice_hasFDerivAt (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : E) :
    HasFDerivAt (timeSlice T hT f t) (spatialDerivative T f x (projIcc 0 T hT t)) x := by
  rw [spatialDerivative_apply T f hf]
  exact (((ContinuousMap.evalCLM ℝ (projIcc 0 T hT t)).contDiff.comp hf).differentiable
    (by simp) x).hasFDerivAt

def jointDerivative (t : ℝ) (x : E) : (ℝ × E) →L[ℝ] V :=
  (ContinuousLinearMap.toSpanSingleton ℝ (timeSlice T hT q t x)).coprod
    (timeSlice T hT (spatialDerivative T f) t x)

theorem jointDerivative_continuous (hf : ContDiff ℝ ∞ f) (hq : Continuous q) :
    Continuous (Function.uncurry (jointDerivative T hT f q)) := by
  exact ((ContinuousLinearMap.toSpanSingletonLIE ℝ V).continuous.comp
    (timeSlice_joint_continuous T hT q hq)).continuousLinearMapCoprod
      (timeSlice_joint_continuous T hT (spatialDerivative T f)
        (spatialDerivative_contDiff T f hf).continuous)

variable (hf : ContDiff ℝ ∞ f) (hq : ContDiff ℝ ∞ q)
  (hd : ∀ x (t : Icc (0 : ℝ) T),
    HasDerivWithinAt (extendPath T hT (f x)) (q x t) (Icc (0 : ℝ) T) t)

include hf hq hd in
theorem joint_hasFDerivAt (t : ℝ) (ht : t ∈ Ioo 0 T) (x : E) :
    HasFDerivAt (Function.uncurry (timeSlice T hT f)) (jointDerivative T hT f q t x) (t,x) := by
  have hloc : ∀ᶠ p : ℝ × E in 𝓝 (t,x), p.1 ∈ Ioo 0 T :=
    (continuous_fst.tendsto (t,x)).eventually (Ioo_mem_nhds ht.1 ht.2)
  apply HasStrictFDerivAt.hasFDerivAt
  apply hasStrictFDerivAt_uncurry_coprod
    (f := timeSlice T hT f) (u := (t,x))
    (f₁ := fun s y => ContinuousLinearMap.toSpanSingleton ℝ (timeSlice T hT q s y))
    (f₂ := timeSlice T hT (spatialDerivative T f))
  · filter_upwards [hloc] with p hp
    change HasFDerivAt (fun s => timeSlice T hT f s p.2)
      (ContinuousLinearMap.toSpanSingleton ℝ (timeSlice T hT q p.1 p.2)) p.1
    have hh := (hd p.2 ⟨p.1,hp.1.le,hp.2.le⟩).hasDerivAt (Icc_mem_nhds hp.1 hp.2)
    have he : timeSlice T hT q p.1 p.2 = q p.2 ⟨p.1,hp.1.le,hp.2.le⟩ := by
      simp only [timeSlice, extendPath, projIcc_of_mem hT ⟨hp.1.le,hp.2.le⟩]
    rw [he]
    exact hh.hasFDerivAt
  · apply Eventually.of_forall
    intro p
    exact timeSlice_hasFDerivAt T hT f hf p.1 p.2
  · exact ((ContinuousLinearMap.toSpanSingletonLIE ℝ V).continuous.comp
      (timeSlice_joint_continuous T hT q hq.continuous)).continuousAt
  · exact (timeSlice_joint_continuous T hT (spatialDerivative T f)
      (spatialDerivative_contDiff T f hf).continuous).continuousAt

include hf hq hd in
theorem joint_contDiffAt_one (t : ℝ) (ht : t ∈ Ioo 0 T) (x : E) :
    ContDiffAt ℝ 1 (Function.uncurry (timeSlice T hT f)) (t,x) := by
  rw [contDiffAt_one_iff]
  refine ⟨Function.uncurry (jointDerivative T hT f q), {p : ℝ × E | p.1 ∈ Ioo 0 T}, ?_,
    (jointDerivative_continuous T hT f q hf hq.continuous).continuousOn, ?_⟩
  · exact (continuous_fst.tendsto (t,x)).eventually (Ioo_mem_nhds ht.1 ht.2)
  · intro p hp
    exact joint_hasFDerivAt T hT f q hf hq hd p.1 hp p.2

include hf hq hd in
theorem spatialDerivative_time (x : E) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (spatialDerivative T f x))
      (spatialDerivative T q x t) (Icc (0 : ℝ) T) t := by
  have h := (continuousMultilinearCurryFin1 ℝ E V).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt
    (t : ℝ) (jetFamily_hasDerivWithinAt T hT f q hf hq hd 1 x t)
  exact h

end EulerSmoothPathJoint
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine joint time-space regularity of the constructed flow and its
inverse. Interior C² uses only the actual first time derivative of the
velocity coefficient, together with its existing smooth spatial jets. -/

noncomputable section


open scoped ContDiff Topology

namespace EulerSmoothBanachFlow

open Set Filter EulerVolterraConvolution EulerContinuousTimeIntegral
  EulerSmoothPathJoint EulerContinuousPathCalculus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (T : ℝ) (hT : 0 ≤ T) (A A₁ : SmoothTimeField (Icc (0 : ℝ) T) E E)

theorem accelerationFamily_contDiff : ContDiff ℝ ∞ (accelerationFamily T hT A A₁) := by
  have hp := pathFamily_contDiff T hT A
  exact (A₁.superposition_contDiff.comp hp).add
    (contDiff_apply _ _ (A.derivative.superposition_contDiff.comp hp)
      (velocityFamily_contDiff T hT A))

theorem forward_joint_hasFDerivAt (t : ℝ) (ht : t ∈ Ioo 0 T) (x : E) :
    HasFDerivAt (Function.uncurry (flowData T hT A).forward)
      (jointDerivative T hT (pathFamily T hT A) (velocityFamily T hT A) t x) (t,x) := by
  have h := joint_hasFDerivAt T hT (pathFamily T hT A) (velocityFamily T hT A)
    (pathFamily_contDiff T hT A) (velocityFamily_contDiff T hT A)
    (pathFamily_time_derivative T hT A) t ht x
  apply h.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (t,x)).eventually (Ioo_mem_nhds ht.1 ht.2)] with p hp
  change (flowData T hT A).forward p.1 p.2 =
    extendPath T hT (pathFamily T hT A p.2) p.1
  simp only [extendPath, projIcc_of_mem hT ⟨hp.1.le,hp.2.le⟩, pathFamily_apply]

theorem forward_joint_contDiffAt_one (t : ℝ) (ht : t ∈ Ioo 0 T) (x : E) :
    ContDiffAt ℝ 1 (Function.uncurry (flowData T hT A).forward) (t,x) := by
  rw [contDiffAt_one_iff]
  refine ⟨Function.uncurry (jointDerivative T hT (pathFamily T hT A) (velocityFamily T hT A)),
    {p : ℝ × E | p.1 ∈ Ioo 0 T}, ?_,
    (jointDerivative_continuous T hT _ _ (pathFamily_contDiff T hT A)
      (velocityFamily_contDiff T hT A).continuous).continuousOn, ?_⟩
  · exact (continuous_fst.tendsto (t,x)).eventually (Ioo_mem_nhds ht.1 ht.2)
  · intro p hp
    exact forward_joint_hasFDerivAt T hT A p.1 hp p.2

theorem forward_jointDerivative_contDiffAt_one
    (htime : SmoothTimeField.TimeDerivative T hT A A₁)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (x : E) :
    ContDiffAt ℝ 1
      (Function.uncurry (jointDerivative T hT (pathFamily T hT A) (velocityFamily T hT A))) (t,x) := by
  have hq := joint_contDiffAt_one T hT (velocityFamily T hT A) (accelerationFamily T hT A A₁)
    (velocityFamily_contDiff T hT A) (accelerationFamily_contDiff T hT A A₁)
    (velocityFamily_time_derivative T hT A A₁ htime) t ht x
  have hJ := joint_contDiffAt_one T hT (spatialDerivative T (pathFamily T hT A))
    (spatialDerivative T (velocityFamily T hT A))
    (spatialDerivative_contDiff T _ (pathFamily_contDiff T hT A))
    (spatialDerivative_contDiff T _ (velocityFamily_contDiff T hT A))
    (spatialDerivative_time T hT _ _ (pathFamily_contDiff T hT A)
      (velocityFamily_contDiff T hT A) (pathFamily_time_derivative T hT A)) t ht x
  have hs := (ContinuousLinearMap.toSpanSingletonLIE ℝ E).toContinuousLinearEquiv.contDiff.contDiffAt.comp
    (t,x) hq
  let L : ((ℝ →L[ℝ] E) × (E →L[ℝ] E)) →L[ℝ] ((ℝ × E) →L[ℝ] E) :=
    (ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (E := ℝ) (F := E) (G := E) ℝ).toContinuousLinearMap
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := 1)
    (E := (ℝ →L[ℝ] E) × (E →L[ℝ] E)) (F := (ℝ × E) →L[ℝ] E) L).contDiffAt.comp
    (t,x) (hs.prodMk hJ)

theorem forward_joint_contDiffAt_two
    (htime : SmoothTimeField.TimeDerivative T hT A A₁)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (x : E) :
    ContDiffAt ℝ 2 (Function.uncurry (flowData T hT A).forward) (t,x) := by
  rw [show (2 : ℕ∞ω) = ((1 : ℕ) + 1) from rfl, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨Function.uncurry (jointDerivative T hT (pathFamily T hT A) (velocityFamily T hT A)),
    ⟨{p : ℝ × E | p.1 ∈ Ioo 0 T}, ?_, ?_⟩,
    forward_jointDerivative_contDiffAt_one T hT A A₁ htime t ht x⟩
  · exact (continuous_fst.tendsto (t,x)).eventually (Ioo_mem_nhds ht.1 ht.2)
  · intro p hp
    exact forward_joint_hasFDerivAt T hT A p.1 hp p.2

omit [FiniteDimensional ℝ E] in
def timeLiftEquiv (J : E ≃L[ℝ] E) (v : E) : (ℝ × E) ≃L[ℝ] (ℝ × E) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ ℝ E).prod
      (((ContinuousLinearMap.toSpanSingleton ℝ v).comp (ContinuousLinearMap.fst ℝ ℝ E)) +
        J.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ E)))
    ((ContinuousLinearMap.fst ℝ ℝ E).prod
      (J.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.snd ℝ ℝ E) -
          (ContinuousLinearMap.toSpanSingleton ℝ v).comp (ContinuousLinearMap.fst ℝ ℝ E))))
    (by intro p; ext <;> simp)
    (by intro p; ext <;> simp)

def liftForward (p : ℝ × E) : ℝ × E := (p.1, (flowData T hT A).forward p.1 p.2)
def liftBackward (p : ℝ × E) : ℝ × E := (p.1, (flowData T hT A).backward p.1 p.2)

theorem liftForward_hasFDerivAt (t : ℝ) (ht : t ∈ Ioo 0 T) (x : E) :
    HasFDerivAt (liftForward T hT A)
      (timeLiftEquiv (jacobianEquiv T hT A ⟨t,ht.1.le,ht.2.le⟩ x)
        (velocityFamily T hT A x ⟨t,ht.1.le,ht.2.le⟩)).toContinuousLinearMap (t,x) := by
  have h : HasFDerivAt (liftForward T hT A)
      ((ContinuousLinearMap.fst ℝ ℝ E).prod
        (jointDerivative T hT (pathFamily T hT A) (velocityFamily T hT A) t x)) (t,x) :=
    hasFDerivAt_fst.prodMk (forward_joint_hasFDerivAt T hT A t ht x)
  have he : (timeLiftEquiv (jacobianEquiv T hT A ⟨t,ht.1.le,ht.2.le⟩ x)
      (velocityFamily T hT A x ⟨t,ht.1.le,ht.2.le⟩)).toContinuousLinearMap =
      (ContinuousLinearMap.fst ℝ ℝ E).prod
        (jointDerivative T hT (pathFamily T hT A) (velocityFamily T hT A) t x) := by
    apply ContinuousLinearMap.ext
    intro p
    ext
    · rfl
    · change p.1 • velocityFamily T hT A x ⟨t,ht.1.le,ht.2.le⟩ +
        (jacobianEvolution T hT A x).forward ⟨t,ht.1.le,ht.2.le⟩ p.2 =
        (jointDerivative T hT (pathFamily T hT A) (velocityFamily T hT A) t x) p
      simp only [jointDerivative, timeSlice, extendPath,
        projIcc_of_mem hT ⟨ht.1.le,ht.2.le⟩, ContinuousLinearMap.coprod_apply,
        ContinuousLinearMap.toSpanSingleton_apply]
      rw [spatialDerivative_apply T _ (pathFamily_contDiff T hT A)]
      change _ = p.1 • velocityFamily T hT A x ⟨t,ht.1.le,ht.2.le⟩ +
        fderiv ℝ (fun y => (flowData T hT A).forward t y) x p.2
      rw [forward_fderiv T hT A ⟨t,ht.1.le,ht.2.le⟩ x]
  rw [he]
  exact h

theorem liftBackward_contDiffAt_two
    (htime : SmoothTimeField.TimeDerivative T hT A A₁)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (x : E) :
    ContDiffAt ℝ 2 (liftBackward T hT A) (t,x) := by
  let y := (flowData T hT A).backward t x
  have hg : ContDiffAt ℝ 2 (liftForward T hT A) (t,y) :=
    contDiffAt_fst.prodMk (forward_joint_contDiffAt_two T hT A A₁ htime t ht y)
  apply EulerSmoothImplicitLift.contDiffAt_of_identity
    (liftBackward T hT A) (liftForward T hT A) id (t,x) 2 (by norm_num)
    ((continuous_fst.prodMk (flowData T hT A).backward_joint_continuous).continuousAt)
    hg contDiff_id.contDiffAt
    (timeLiftEquiv (jacobianEquiv T hT A ⟨t,ht.1.le,ht.2.le⟩ y)
      (velocityFamily T hT A y ⟨t,ht.1.le,ht.2.le⟩))
  · exact liftForward_hasFDerivAt T hT A t ht y
  · intro p
    ext
    · rfl
    · exact (flowData T hT A).forward_backward p.1 p.2

theorem backward_joint_contDiffAt_two
    (htime : SmoothTimeField.TimeDerivative T hT A A₁)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (x : E) :
    ContDiffAt ℝ 2 (Function.uncurry (flowData T hT A).backward) (t,x) :=
  (liftBackward_contDiffAt_two T hT A A₁ htime t ht x).snd

end EulerSmoothBanachFlow
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual flow displacement and material velocity, with every spatial
jet in the uniform continuous-time bounded-field space. -/

noncomputable section


open scoped ContDiff BoundedContinuousFunction

namespace EulerSmoothBanachFlow

open Set EulerVolterraConvolution EulerContinuousTimeIntegral EulerSmoothFlowGevrey

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc (0 : ℝ) T) E E)
  (B R : ℝ)

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] E) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] E) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] E)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] E)) := inferInstance

variable (hB : 0 ≤ B) (hR : 0 < R) (hsmall : B*R*T ≤ 1/8)
  (hb : ∀ n, ‖A.jet n‖ ≤ B*R^n*(n.factorial : ℝ)^2)

theorem displacementFamily_time_derivative (x : E) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (displacementFamily T hT A x))
      (velocityFamily T hT A x t) (Icc (0 : ℝ) T) t := by
  rw [displacementFamily_integral]
  exact integral_hasDerivWithinAt T hT _ t

include hB hR hsmall hb in
theorem displacementFamily_jet_bound (n : ℕ) (t : Icc (0 : ℝ) T) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => displacementFamily T hT A y t) x‖ ≤
      B*T*(4*R)^n*(n.factorial : ℝ)^2 := by
  have he : (fun y => displacementFamily T hT A y t) = displacement T hT A t := by
    funext y
    simp only [displacement, extendPath, projIcc_of_mem hT t.property]
  rw [he]
  apply (displacement_bound T hT A B R hB hR hsmall hb n t t.property x).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t.property.2 hB)
      (pow_nonneg (by positivity) n)) (sq_nonneg _)

include hB hR hsmall hb in
theorem velocityFamily_jet_bound (n : ℕ) (t : Icc (0 : ℝ) T) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => velocityFamily T hT A y t) x‖ ≤
      B*(flowRadius B R T R)^n*(n.factorial : ℝ)^2 :=
  materialVelocity_bound T hT A B R hB hR hsmall hb n t x

def displacementCoefficient : SmoothTimeField (Icc (0 : ℝ) T) E E :=
  SmoothTimeField.ofPathFamily T hT
    (displacementFamily T hT A) (velocityFamily T hT A)
    (displacementFamily_contDiff T hT A) (velocityFamily_contDiff T hT A)
    (displacementFamily_time_derivative T hT A)
    (fun n => B*T*(4*R)^n*(n.factorial : ℝ)^2)
    (fun n => B*(flowRadius B R T R)^n*(n.factorial : ℝ)^2)
    (displacementFamily_jet_bound T hT A B R hB hR hsmall hb)
    (velocityFamily_jet_bound T hT A B R hB hR hsmall hb)

@[simp] theorem displacementCoefficient_apply (t : Icc (0 : ℝ) T) (x : E) :
    (displacementCoefficient T hT A B R hB hR hsmall hb).field t x =
      (flowData T hT A).forward t x-x := rfl

theorem displacementCoefficient_jet_norm (n : ℕ) :
    ‖(displacementCoefficient T hT A B R hB hR hsmall hb).jet n‖ ≤
      B*T*(4*R)^n*(n.factorial : ℝ)^2 := by
  apply SmoothTimeField.ofPathFamily_jet_norm

variable (A₁ : SmoothTimeField (Icc (0 : ℝ) T) E E)
  (htime : SmoothTimeField.TimeDerivative T hT A A₁)
  (B₁ R₁ : ℝ) (hB₁ : 0 ≤ B₁) (hR₁ : 0 ≤ R₁)
  (hb₁ : ∀ n, ‖A₁.jet n‖ ≤ B₁*R₁^n*(n.factorial : ℝ)^2)

include hB hR hsmall hb hB₁ hR₁ hb₁ in
theorem accelerationFamily_jet_bound (n : ℕ) (t : Icc (0 : ℝ) T) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => accelerationFamily T hT A A₁ y t) x‖ ≤
      (B₁+3*B^2*R)*(flowRadius B R T (4*R+R₁))^n*(n.factorial : ℝ)^2 := by
  have he : (fun y => accelerationFamily T hT A A₁ y t) =
      materialAcceleration T hT A A₁ t := funext (fun y => accelerationFamily_apply T hT A A₁ y t)
  rw [he]
  exact materialAcceleration_bound T hT A A₁ B R B₁ R₁ hB hR hB₁ hR₁ hsmall hb hb₁ n t x

def velocityCoefficient : SmoothTimeField (Icc (0 : ℝ) T) E E :=
  SmoothTimeField.ofPathFamily T hT
    (velocityFamily T hT A) (accelerationFamily T hT A A₁)
    (velocityFamily_contDiff T hT A) (accelerationFamily_contDiff T hT A A₁)
    (velocityFamily_time_derivative T hT A A₁ htime)
    (fun n => B*(flowRadius B R T R)^n*(n.factorial : ℝ)^2)
    (fun n => (B₁+3*B^2*R)*(flowRadius B R T (4*R+R₁))^n*(n.factorial : ℝ)^2)
    (velocityFamily_jet_bound T hT A B R hB hR hsmall hb)
    (accelerationFamily_jet_bound T hT A B R hB hR hsmall hb A₁ B₁ R₁ hB₁ hR₁ hb₁)

@[simp] theorem velocityCoefficient_apply (t : Icc (0 : ℝ) T) (x : E) :
    (velocityCoefficient T hT A B R hB hR hsmall hb A₁ htime B₁ R₁ hB₁ hR₁ hb₁).field t x =
      A.field t ((flowData T hT A).forward t x) := rfl

theorem velocityCoefficient_jet_norm (n : ℕ) :
    ‖(velocityCoefficient T hT A B R hB hR hsmall hb A₁ htime B₁ R₁ hB₁ hR₁ hb₁).jet n‖ ≤
      B*(flowRadius B R T R)^n*(n.factorial : ℝ)^2 := by
  apply SmoothTimeField.ofPathFamily_jet_norm

end EulerSmoothBanachFlow
end
end EulerChunkUnit

section EulerChunkUnit

/-! Pullback of a bounded field by identity plus a bounded displacement.
Uniform spatial Lipschitz control proves continuity in the genuine sup norm. -/

noncomputable section


open scoped BoundedContinuousFunction ContDiff NNReal

namespace EulerBoundedFieldPullback

variable {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]

def pullback (A : E →ᵇ V) (d : E →ᵇ E) : E →ᵇ V :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => A (x+d x))
    (A.continuous.comp (continuous_id.add d.continuous)) ‖A‖
    (fun x => A.norm_coe_le_norm (x+d x))

@[simp] theorem pullback_apply (A : E →ᵇ V) (d : E →ᵇ E) (x : E) :
    pullback A d x = A (x+d x) := rfl

theorem pullback_norm (A : E →ᵇ V) (d : E →ᵇ E) :
    ‖pullback A d‖ ≤ ‖A‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg A) _

theorem pullback_sub_norm (A B : E →ᵇ V) (d e : E →ᵇ E)
    (L : ℝ≥0) (hL : LipschitzWith L A) :
    ‖pullback A d - pullback B e‖ ≤ ‖A-B‖ + L * ‖d-e‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  change ‖A (x+d x)-B (x+e x)‖ ≤ _
  calc
    _ ≤ ‖A (x+d x)-A (x+e x)‖ + ‖A (x+e x)-B (x+e x)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ L*‖d-e‖ + ‖A-B‖ := by
      apply add_le_add
      · have hh := hL.dist_le_mul (x+d x) (x+e x)
        rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub] at hh
        exact hh.trans (mul_le_mul_of_nonneg_left ((d-e).norm_coe_le_norm x) L.coe_nonneg)
      · exact (A-B).norm_coe_le_norm (x+e x)
    _ = _ := add_comm _ _

variable {K : Type*} [TopologicalSpace K]

theorem continuous_pullback (A : C(K,E →ᵇ V)) (d : C(K,E →ᵇ E))
    (L : ℝ≥0) (hL : ∀ t, LipschitzWith L (A t)) :
    Continuous (fun t => pullback (A t) (d t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun s => norm_nonneg _)
    (fun s => pullback_sub_norm (A s) (A t) (d s) (d t) L (hL s))
  have hzero : Filter.Tendsto
      (fun s => ‖A s-A t‖ + (L : ℝ)*‖d s-d t‖) (nhds t) (nhds 0) := by
    have hc : Continuous (fun s => ‖A s-A t‖ + (L : ℝ)*‖d s-d t‖) :=
      ((A.continuous.sub continuous_const).norm).add
        (continuous_const.mul ((d.continuous.sub continuous_const).norm))
    simpa only [sub_self, norm_zero, mul_zero, add_zero] using hc.tendsto t
  exact hzero

def pathPullback (A : C(K,E →ᵇ V)) (d : C(K,E →ᵇ E))
    (L : ℝ≥0) (hL : ∀ t, LipschitzWith L (A t)) : C(K,E →ᵇ V) :=
  ⟨fun t => pullback (A t) (d t), continuous_pullback A d L hL⟩

@[simp] theorem pathPullback_apply (A : C(K,E →ᵇ V)) (d : C(K,E →ᵇ E))
    (L : ℝ≥0) (hL : ∀ t, LipschitzWith L (A t)) (t : K) (x : E) :
    pathPullback A d L hL t x = A t (x+d t x) := rfl

end EulerBoundedFieldPullback

namespace SmoothTimeField

universe u

variable {K E V : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance

theorem jet_lipschitz (A : SmoothTimeField K E V) (n : ℕ) (t : K) :
    LipschitzWith ‖A.jet (n+1)‖₊ (A.jet n t) := by
  have he : (A.jet n t : E → E [×n]→L[ℝ] V) =
      iteratedFDeriv ℝ n (A.field t : E → V) := funext (A.jet_eq n t)
  rw [he]
  apply lipschitzWith_of_nnnorm_fderiv_le
    (((A.smooth t).iteratedFDeriv_right (m := ∞) le_rfl).differentiable (by simp))
  intro x
  change ‖fderiv ℝ (iteratedFDeriv ℝ n (A.field t : E → V)) x‖ ≤ ‖A.jet (n+1)‖
  rw [norm_fderiv_iteratedFDeriv, ← A.jet_eq]
  exact ((A.jet (n+1) t).norm_coe_le_norm x).trans ((A.jet (n+1)).norm_coe_le_norm t)

end SmoothTimeField
end
end EulerChunkUnit

section EulerChunkUnit

/-! A continuous multilinear operation acts on genuine bounded fields in
the uniform norm. This includes the finite Faà di Bruno operations. -/

noncomputable section


open scoped BigOperators BoundedContinuousFunction

namespace EulerBoundedFieldCalculus

variable {α ι : Type*} [TopologicalSpace α] [Fintype ι]
  {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private local instance (i : ι) : NormedAddCommGroup (α →ᵇ V i) := inferInstance
private local instance (i : ι) : NormedSpace ℝ (α →ᵇ V i) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ W) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ W) := inferInstance

def multilinearValue (L : ContinuousMultilinearMap ℝ V W)
    (f : ∀ i, α →ᵇ V i) : α →ᵇ W :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => L (fun i => f i x))
    (L.cont.comp (continuous_pi (fun i => (f i).continuous)))
    (‖L‖ * ∏ i, ‖f i‖) (fun x => (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun i _ => (f i).norm_coe_le_norm x)) (norm_nonneg L)))

@[simp] theorem multilinearValue_apply (L : ContinuousMultilinearMap ℝ V W)
    (f : ∀ i, α →ᵇ V i) (x : α) :
    multilinearValue L f x = L (fun i => f i x) := rfl

theorem multilinearValue_norm (L : ContinuousMultilinearMap ℝ V W)
    (f : ∀ i, α →ᵇ V i) :
    ‖multilinearValue L f‖ ≤ ‖L‖ * ∏ i, ‖f i‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))) _

def multilinearAlgebra (L : ContinuousMultilinearMap ℝ V W) :
    MultilinearMap ℝ (fun i => α →ᵇ V i) (α →ᵇ W) := by
  classical
  refine MultilinearMap.mk' (multilinearValue L) ?_ ?_
  · intro f i a b
    apply BoundedContinuousFunction.ext
    intro x
    change L (fun j => Function.update f i (a+b) j x) =
      L (fun j => Function.update f i a j x) + L (fun j => Function.update f i b j x)
    have he (c : α →ᵇ V i) :
        (fun j => Function.update f i c j x) =
          Function.update (fun j => f j x) i (c x) := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj]
    simp only [he, BoundedContinuousFunction.add_apply]
    exact L.map_update_add _ _ _ _
  · intro f i r a
    apply BoundedContinuousFunction.ext
    intro x
    change L (fun j => Function.update f i (r • a) j x) =
      r • L (fun j => Function.update f i a j x)
    have he (c : α →ᵇ V i) :
        (fun j => Function.update f i c j x) =
          Function.update (fun j => f j x) i (c x) := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj]
    simp only [he, BoundedContinuousFunction.smul_apply]
    exact L.map_update_smul _ _ _ _

def multilinearMap (L : ContinuousMultilinearMap ℝ V W) :
    ContinuousMultilinearMap ℝ (fun i => α →ᵇ V i) (α →ᵇ W) :=
  (multilinearAlgebra L).mkContinuous ‖L‖ (multilinearValue_norm L)

@[simp] theorem multilinearMap_apply (L : ContinuousMultilinearMap ℝ V W)
    (f : ∀ i, α →ᵇ V i) (x : α) :
    multilinearMap L f x = L (fun i => f i x) := rfl

theorem multilinearMap_norm (L : ContinuousMultilinearMap ℝ V W) :
    ‖multilinearMap (α := α) L‖ ≤ ‖L‖ :=
  (multilinearAlgebra L).mkContinuous_norm_le (norm_nonneg L) (multilinearValue_norm L)

end EulerBoundedFieldCalculus
end
end EulerChunkUnit


