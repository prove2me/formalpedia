-- Prove2me | Definitions.hex_af.hex_b7.Def_EulerChunk3641_018ea
-- name    : EulerChunk3641_018ea
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:48:54.845956+00:00
-- url     : https://prove2.me/theorems/afb778af-62ff-5c46-90db-5127abaa56c4
-- title:
--   EulerChunk3641_018ea
-- statement:
--   EulerChunk3641_018ea is the next chunk of the Euler equation development (POST-SEQUENCE row113, order idx129, pred 018db row112), importing only the published server module Def_EulerChunk3641_018db (sole L1 SERVER; PUBLISHED run497 2nd poll, job dd2083c2, tid c531e3c3-4d76-5ce4-a07e-3be6c6c0dbc5, server sha 9daf623b). It carries the EulerChunkUnit sections verbatim from the canonical chunk_018ea modulo imports (128 canonical imports stripped incl trailing-import trap lines122-129, body byte-identical from first section EulerChunkUnit; metadata FULL64==disk). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_018db; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent); gate497 own olean-deleted rebuild EXIT0 Built Definitions.Def_EulerChunk3641_018ea (11s) pinned v4.33.1 shared-cache euler-chunk sandbox (sandbox file byte-identical to staged successor, sha asserted), FULL64 recomputed fresh == keeper metadata handoffs/euler/018ea-successor/metadata.json.

import Definitions.hex_c5.hex_31.Def_EulerChunk3641_018db

section EulerChunkUnit

/-! Constants and bounded bilinear operations on actual smooth bounded
coefficient paths, with the spatial product rule at every order. -/

noncomputable section


open scoped ContDiff BoundedContinuousFunction

universe u

namespace SmoothTimeField

open EulerBoundedFieldCalculus

variable {K E : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [CompactSpace K] [NormedSpace ℝ E] in
@[simp] theorem mapPath_apply {V W : Type u}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) (A : C(K,E →ᵇ V)) (t : K) (x : E) :
    mapPath L A t x = L (A t x) := rfl

section Constant

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

def constant (v : V) : SmoothTimeField K E V where
  field := ContinuousMap.const K (BoundedContinuousFunction.const E v)
  smooth _ := contDiff_const
  jet n := ContinuousMap.const K (BoundedContinuousFunction.const E
    (iteratedFDeriv ℝ n (fun _ : E => v) 0))
  jet_eq n _ x := by
    change iteratedFDeriv ℝ n (fun _ : E => v) 0 = iteratedFDeriv ℝ n (fun _ : E => v) x
    cases n with
    | zero => rfl
    | succ n => simp only [iteratedFDeriv_succ_const, Pi.zero_apply]

@[simp] theorem constant_apply (v : V) (t : K) (x : E) :
    (constant (K := K) (E := E) v).field t x = v := rfl

end Constant

variable {V W Z : Type u}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] Z) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] Z) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] Z)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] Z)) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] Z) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] Z) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] (E →L[ℝ] Z)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] (E →L[ℝ] Z)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] (E →L[ℝ] Z))) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] (E →L[ℝ] Z))) := inferInstance

def bilinearPath (B : V →L[ℝ] W →L[ℝ] Z)
    (A : SmoothTimeField K E V) (C : SmoothTimeField K E W) : C(K,E →ᵇ Z) :=
  ⟨fun t => bilinearMap B (A.field t) (C.field t),
    ((bilinearMap (α := E) B).continuous.comp A.field.continuous).clm_apply C.field.continuous⟩

@[simp] theorem bilinearPath_apply (B : V →L[ℝ] W →L[ℝ] Z)
    (A : SmoothTimeField K E V) (C : SmoothTimeField K E W) (t : K) (x : E) :
    bilinearPath B A C t x = B (A.field t x) (C.field t x) := rfl

def uncurryRightPath (n : ℕ) (J : C(K,E →ᵇ (E [×n]→L[ℝ] (E →L[ℝ] Z)))) :
    C(K,E →ᵇ (E [×(n+1)]→L[ℝ] Z)) :=
  mapPath (continuousMultilinearCurryRightEquiv' ℝ n E Z).symm.toContinuousLinearEquiv.toContinuousLinearMap J

omit [CompactSpace K] in
@[simp] theorem uncurryRightPath_apply (n : ℕ)
    (J : C(K,E →ᵇ (E [×n]→L[ℝ] (E →L[ℝ] Z)))) (t : K) (x : E) :
    uncurryRightPath n J t x = (continuousMultilinearCurryRightEquiv' ℝ n E Z).symm (J t x) := rfl

theorem exists_bilinear_jet (B : V →L[ℝ] W →L[ℝ] Z)
    (A : SmoothTimeField K E V) (C : SmoothTimeField K E W) (n : ℕ) :
    ∃ J : C(K,E →ᵇ (E [×n]→L[ℝ] Z)), ∀ t x,
      J t x = iteratedFDeriv ℝ n (fun y => B (A.field t y) (C.field t y)) x := by
  induction n generalizing V W Z with
  | zero =>
    refine ⟨mapPath (continuousMultilinearCurryFin0 ℝ E Z).symm.toContinuousLinearEquiv.toContinuousLinearMap
      (bilinearPath B A C), ?_⟩
    intro t x
    rfl
  | succ n ih =>
    obtain ⟨J₁,hJ₁⟩ := ih (V := V) (W := E →L[ℝ] W) (Z := E →L[ℝ] Z)
      (B.precompR E) A C.derivative
    obtain ⟨J₂,hJ₂⟩ := ih (V := E →L[ℝ] V) (W := W) (Z := E →L[ℝ] Z)
      (B.precompL E) A.derivative C
    refine ⟨uncurryRightPath n (J₁+J₂), ?_⟩
    intro t x
    rw [uncurryRightPath_apply, ContinuousMap.add_apply, BoundedContinuousFunction.add_apply]
    rw [hJ₁, hJ₂, iteratedFDeriv_succ_eq_comp_right]
    apply congrArg (continuousMultilinearCurryRightEquiv' ℝ n E Z).symm
    have hd : fderiv ℝ (fun y => B (A.field t y) (C.field t y)) =
        fun y => B.precompR E (A.field t y) (C.derivative.field t y)+
          B.precompL E (A.derivative.field t y) (C.field t y) := by
      funext y
      rw [B.fderiv_of_bilinear ((A.smooth t).differentiable (by simp) y)
        ((C.smooth t).differentiable (by simp) y)]
      simp only [derivative, derivativeField_eq]
    rw [hd]
    exact (fun_iteratedFDeriv_add_apply
      ((((B.precompR E).contDiff.comp (A.smooth t)).clm_apply (C.derivative.smooth t)).contDiffAt.of_le ENat.LEInfty.out)
      ((((B.precompL E).contDiff.comp (A.derivative.smooth t)).clm_apply (C.smooth t)).contDiffAt.of_le ENat.LEInfty.out)).symm

def bilinear (B : V →L[ℝ] W →L[ℝ] Z)
    (A : SmoothTimeField K E V) (C : SmoothTimeField K E W) : SmoothTimeField K E Z where
  field := bilinearPath B A C
  smooth t := (B.contDiff.comp (A.smooth t)).clm_apply (C.smooth t)
  jet n := (exists_bilinear_jet B A C n).choose
  jet_eq n := (exists_bilinear_jet B A C n).choose_spec

@[simp] theorem bilinear_apply (B : V →L[ℝ] W →L[ℝ] Z)
    (A : SmoothTimeField K E V) (C : SmoothTimeField K E W) (t : K) (x : E) :
    (bilinear B A C).field t x = B (A.field t x) (C.field t x) := rfl

end SmoothTimeField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Addition of actual smooth bounded fields and their genuine time jets. -/

noncomputable section


open scoped ContDiff BoundedContinuousFunction

universe u

namespace SmoothTimeField

variable {K E V : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance

def add (A B : SmoothTimeField K E V) : SmoothTimeField K E V where
  field := A.field + B.field
  smooth t := (A.smooth t).add (B.smooth t)
  jet n := A.jet n + B.jet n
  jet_eq n t x := by
    change A.jet n t x + B.jet n t x =
      iteratedFDeriv ℝ n ((A.field t : E → V) + (B.field t : E → V)) x
    rw [A.jet_eq, B.jet_eq]
    exact (iteratedFDeriv_add_apply ((A.smooth t).contDiffAt.of_le ENat.LEInfty.out)
      ((B.smooth t).contDiffAt.of_le ENat.LEInfty.out)).symm

@[simp] theorem add_apply (A B : SmoothTimeField K E V) (t : K) (x : E) :
    (A.add B).field t x = A.field t x + B.field t x := rfl

theorem add_jet_norm_le (A B : SmoothTimeField K E V) (n : ℕ) :
    ‖(A.add B).jet n‖ ≤ ‖A.jet n‖ + ‖B.jet n‖ := norm_add_le _ _

theorem jet_eq_of_field_eq (A B : SmoothTimeField K E V)
    (h : ∀ t x, A.field t x = B.field t x) (n : ℕ) : A.jet n = B.jet n := by
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro x
  rw [A.jet_eq, B.jet_eq]
  exact congrArg (fun f : E → V => iteratedFDeriv ℝ n f x) (funext (h t))

end SmoothTimeField

namespace SmoothTimeField

open Set

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T : ℝ} {hT : 0 ≤ T}

theorem TimeDerivative.add
    {A A₁ B B₁ : SmoothTimeField (Icc (0 : ℝ) T) E V}
    (hA : TimeDerivative T hT A A₁) (hB : TimeDerivative T hT B B₁) :
    TimeDerivative T hT (A.add B) (A₁.add B₁) := by
  intro t x
  exact (hA t x).add (hB t x)

end SmoothTimeField
end
end EulerChunkUnit

section EulerChunkUnit

/-! The packet coefficients are constructed from the actual parent
particle-map displacement and its two time derivatives. The inverse is
the polynomial cofactor, and the strain and Jacobi curvature are their
literal products; no separate inverse or coefficient evolution is assumed. -/

noncomputable section

namespace EulerParentPacketFrames

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerPacketCofactor
  EulerPacketPiola
open scoped ContDiff BoundedContinuousFunction

structure Parent where
  T : ℝ
  T_pos : 0 < T
  ell : ℝ
  ell_pos : 0 < ell
  ell_le_one : ell ≤ 1
  displacement : SmoothTimeField (Icc (0 : ℝ) T) Space Space
  velocity : SmoothTimeField (Icc (0 : ℝ) T) Space Space
  acceleration : SmoothTimeField (Icc (0 : ℝ) T) Space Space
  displacement_time : SmoothTimeField.TimeDerivative T T_pos.le displacement velocity
  velocity_time : SmoothTimeField.TimeDerivative T T_pos.le velocity acceleration
  initial : ∀ x, displacement.field ⟨0,le_rfl,T_pos.le⟩ x=0
  determinant : ∀ (t : Icc (0 : ℝ) T) x,
    (operatorMatrix (ContinuousLinearMap.id ℝ Space+
      fderiv ℝ (displacement.field t : Space → Space) (ell • x))).det=1

namespace Parent

variable (G : Parent)

def zeroTime : Icc (0 : ℝ) G.T := ⟨0,le_rfl,G.T_pos.le⟩

def frame : SmoothTimeField (Icc (0 : ℝ) G.T) Space EndSpace :=
  (SmoothTimeField.constant (ContinuousLinearMap.id ℝ Space)).add
    (G.displacement.derivative.precompLinear (G.ell • ContinuousLinearMap.id ℝ Space))

def first : SmoothTimeField (Icc (0 : ℝ) G.T) Space EndSpace :=
  G.velocity.derivative.precompLinear (G.ell • ContinuousLinearMap.id ℝ Space)

def second : SmoothTimeField (Icc (0 : ℝ) G.T) Space EndSpace :=
  G.acceleration.derivative.precompLinear (G.ell • ContinuousLinearMap.id ℝ Space)

def inverse : SmoothTimeField (Icc (0 : ℝ) G.T) Space EndSpace :=
  SmoothTimeField.bilinear cofactorBilinear G.frame G.frame

def strain : SmoothTimeField (Icc (0 : ℝ) G.T) Space EndSpace :=
  SmoothTimeField.bilinear (compL ℝ Space Space Space) G.first G.inverse

def curvature : SmoothTimeField (Icc (0 : ℝ) G.T) Space EndSpace :=
  (SmoothTimeField.bilinear (compL ℝ Space Space Space) G.second G.inverse).map
    (-ContinuousLinearMap.id ℝ EndSpace)

@[simp] theorem frame_apply (t : Icc (0 : ℝ) G.T) (x : Space) :
    G.frame.field t x = ContinuousLinearMap.id ℝ Space+
      fderiv ℝ (G.displacement.field t : Space → Space) (G.ell • x) := by
  change ContinuousLinearMap.id ℝ Space+G.displacement.derivativeField t (G.ell • x) = _
  rw [SmoothTimeField.derivativeField_eq]

@[simp] theorem first_apply (t : Icc (0 : ℝ) G.T) (x : Space) :
    G.first.field t x = fderiv ℝ (G.velocity.field t : Space → Space) (G.ell • x) :=
  G.velocity.derivativeField_eq t (G.ell • x)

@[simp] theorem second_apply (t : Icc (0 : ℝ) G.T) (x : Space) :
    G.second.field t x = fderiv ℝ (G.acceleration.field t : Space → Space) (G.ell • x) :=
  G.acceleration.derivativeField_eq t (G.ell • x)

@[simp] theorem inverse_apply (t : Icc (0 : ℝ) G.T) (x : Space) :
    G.inverse.field t x = adjugate (G.frame.field t x) := rfl

@[simp] theorem strain_apply (t : Icc (0 : ℝ) G.T) (x : Space) :
    G.strain.field t x = (G.first.field t x).comp (G.inverse.field t x) := rfl

@[simp] theorem curvature_apply (t : Icc (0 : ℝ) G.T) (x : Space) :
    G.curvature.field t x = -((G.second.field t x).comp (G.inverse.field t x)) := rfl

theorem frame_det (t : Icc (0 : ℝ) G.T) (x : Space) : (operatorMatrix (G.frame.field t x)).det=1 := by
  rw [G.frame_apply]
  exact G.determinant t x

theorem inverse_left (t : Icc (0 : ℝ) G.T) (x v : Space) :
    G.inverse.field t x (G.frame.field t x v)=v :=
  congrArg (fun A : EndSpace => A v) (adjugate_comp (G.frame.field t x) (G.frame_det t x))

theorem inverse_right (t : Icc (0 : ℝ) G.T) (x v : Space) :
    G.frame.field t x (G.inverse.field t x v)=v :=
  congrArg (fun A : EndSpace => A v) (comp_adjugate (G.frame.field t x) (G.frame_det t x))

theorem frame_time : SmoothTimeField.TimeDerivative G.T G.T_pos.le G.frame G.first := by
  have h := (SmoothTimeField.TimeDerivative.derivative G.T G.T_pos.le
    G.displacement G.velocity G.displacement_time).precompLinear (G.ell • ContinuousLinearMap.id ℝ Space)
  intro t x
  exact (h t x).const_add (ContinuousLinearMap.id ℝ Space)

theorem first_time : SmoothTimeField.TimeDerivative G.T G.T_pos.le G.first G.second :=
  (SmoothTimeField.TimeDerivative.derivative G.T G.T_pos.le G.velocity G.acceleration G.velocity_time).precompLinear
    (G.ell • ContinuousLinearMap.id ℝ Space)

theorem frame_initial (x : Space) : G.frame.field G.zeroTime x = ContinuousLinearMap.id ℝ Space := by
  rw [G.frame_apply]
  have he : (G.displacement.field G.zeroTime : Space → Space) = fun _ => 0 := funext G.initial
  have hd : fderiv ℝ (fun _ : Space => (0 : Space)) (G.ell • x) = 0 :=
    (hasFDerivAt_const (0 : Space) (G.ell • x)).fderiv
  rw [he,hd,add_zero]

theorem inverse_initial (x v : Space) : G.inverse.field G.zeroTime x v=v := by
  have h := G.inverse_left G.zeroTime x v
  rwa [G.frame_initial,ContinuousLinearMap.id_apply] at h

theorem strain_equation (t : Icc (0 : ℝ) G.T) (x v : Space) :
    G.first.field t x v = G.strain.field t x (G.frame.field t x v) := by
  rw [G.strain_apply,comp_apply,G.inverse_left]

theorem second_equation (t : Icc (0 : ℝ) G.T) (x v : Space) :
    G.second.field t x v = -(G.curvature.field t x (G.frame.field t x v)) := by
  rw [G.curvature_apply,neg_apply,comp_apply,G.inverse_left,neg_neg]

def initialStrain : BoundedSmoothField EndSpace where
  field := G.first.field G.zeroTime
  smooth := G.first.smooth G.zeroTime
  bounded n := ⟨‖G.first.jet n G.zeroTime‖,fun x => by
    rw [← G.first.jet_eq]
    exact (G.first.jet n G.zeroTime).norm_coe_le_norm x⟩

@[simp] theorem initialStrain_apply (x : Space) :
    G.initialStrain.field x = G.first.field G.zeroTime x := rfl

end Parent
end EulerParentPacketFrames
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual parent label fields construct both source-provider data
records. Their coefficient agreement, inverses and time identities are
conclusions. Only the manuscript's scalar low-order guards remain inputs. -/

noncomputable section

namespace EulerParentPacketFrames

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerMeanCoefficients
  EulerMeanBoundary EulerMeanSourceInverse EulerMeanHarmonic EulerVolterraConvolution
  EulerTransverseFrameCoordinates
open scoped ContDiff BoundedContinuousFunction

structure LowBounds (G : Parent) where
  Be : ℝ
  Bc : ℝ
  L : ℝ
  r : ℝ
  K : ℝ
  Be_nonneg : 0 ≤ Be
  Bc_nonneg : 0 ≤ Bc
  L_lower : boundaryLocalizationC1*Bc ≤ L
  r_nonneg : 0 ≤ r
  r_le_quarter : r ≤ 1/4
  K_nonneg : 0 ≤ K
  exterior_lower : ∀ x, r ≤ ‖G.ell • x‖ → ∀ v : Space,
    -Be*‖v‖^2 ≤ ⟪G.initialStrain.field x v,v⟫_ℝ
  core_lower : ∀ x, ‖G.ell • x‖ < r → ∀ v : Space,
    -Bc*‖v‖^2 ≤ ⟪G.initialStrain.field x v,v⟫_ℝ
  curvature_upper : ∀ t x v, ⟪G.curvature.field t x v,v⟫_ℝ ≤ K*‖v‖^2
  small : K*(G.T^2/2)+Be*G.T+boundaryLocalizationC2*Bc*r^3*G.T ≤ 1/2

namespace Parent

variable (G : Parent)

theorem frame_within (t : ℝ) (ht : t ∈ Icc (0 : ℝ) G.T) (x : Space) :
    HasDerivWithinAt (fun s => extendPath G.T G.T_pos.le G.frame.field s x)
      (extendPath G.T G.T_pos.le G.first.field t x) (Icc (0 : ℝ) G.T) t := by
  simpa only [extendPath,SmoothTimeField.realField,projIcc_of_mem G.T_pos.le ht]
    using G.frame_time ⟨t,ht⟩ x

theorem first_within (t : ℝ) (ht : t ∈ Icc (0 : ℝ) G.T) (x : Space) :
    HasDerivWithinAt (fun s => extendPath G.T G.T_pos.le G.first.field s x)
      (extendPath G.T G.T_pos.le G.second.field t x) (Icc (0 : ℝ) G.T) t := by
  simpa only [extendPath,SmoothTimeField.realField,projIcc_of_mem G.T_pos.le ht]
    using G.first_time ⟨t,ht⟩ x

def meanData (H : LowBounds G) : EulerMeanPacketProvider.Data where
  T := G.T
  T_pos := G.T_pos
  ℓ := G.ell
  ℓ_pos := G.ell_pos
  ℓ_le_one := G.ell_le_one
  F := G.frame.toSmoothCoefficientPath
  F₁ := G.first.toSmoothCoefficientPath
  F₂ := G.second.toSmoothCoefficientPath
  M := G.strain.toSmoothCoefficientPath
  H := G.curvature.toSmoothCoefficientPath
  FInv := G.inverse.field
  M0 := G.initialStrain
  Be := H.Be
  Bc := H.Bc
  L := H.L
  r := H.r
  K := H.K
  Be_nonneg := H.Be_nonneg
  Bc_nonneg := H.Bc_nonneg
  L_lower := H.L_lower
  r_nonneg := H.r_nonneg
  r_le_quarter := H.r_le_quarter
  K_nonneg := H.K_nonneg
  exterior_lower := H.exterior_lower
  core_lower := H.core_lower
  inverse_left := G.inverse_left
  inverse_right := G.inverse_right
  inverse_initial := G.inverse_initial
  derivative_initial _ := rfl
  frame_time := G.frame_within
  derivative_time := G.first_within
  second_equation := G.second_equation
  strain_equation := G.strain_equation
  curvature_upper := H.curvature_upper
  small := H.small

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (m : Space) (hm : ‖m‖=1) (R : U ≃ₗᵢ[ℝ] referencePlane m)
  (S : Set Space) (hS : IsCompact S)

def transverseData : EulerTransversePacketProvider.Data U where
  T := G.T
  T_pos := G.T_pos
  support := S
  support_compact := hS
  m₀ := m
  m₀_unit := hm
  R := R
  F := G.frame.toSmoothCoefficientPath
  F₁ := G.first.toSmoothCoefficientPath
  FInv := G.inverse.toSmoothCoefficientPath
  M := G.strain.toSmoothCoefficientPath
  inverse_left := G.inverse_left
  inverse_right := G.inverse_right
  frame_time := G.frame_within
  strain_equation := G.strain_equation

theorem sourceAgreement (H : LowBounds G) :
    EulerPacketCylinderField.SourceCoefficientAgreement (G.meanData H) (G.transverseData m hm R S hS) where
  inverse t x := by
    change G.inverse.field t x = G.inverse.field ((G.transverseData m hm R S hS).clamp t) x
    exact congrArg (fun s => G.inverse.field s x)
      ((G.transverseData m hm R S hS).clamp_coe t).symm
  strain t x := by
    change G.strain.field t x = G.strain.field ((G.transverseData m hm R S hS).clamp t) x
    exact congrArg (fun s => G.strain.field s x)
      ((G.transverseData m hm R S hS).clamp_coe t).symm

theorem history_small (H : LowBounds G) : H.K*(G.T^2/2) ≤ 1/2 := by
  have hB := mul_nonneg H.Be_nonneg G.T_pos.le
  have hR := mul_nonneg (mul_nonneg (mul_nonneg boundaryLocalizationC2_nonneg H.Bc_nonneg)
    (pow_nonneg H.r_nonneg 3)) G.T_pos.le
  linarith [H.small]

def historyData (H : LowBounds G) : EulerTransversePacketProvider.HistoryData (G.transverseData m hm R S hS) where
  H := G.curvature.toSmoothCoefficientPath
  jacobi t ht x := by
    have h := G.first_within t ht x
    convert h using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro v
      change -(G.curvature.field (projIcc 0 G.T G.T_pos.le t) x
        (G.frame.field (projIcc 0 G.T G.T_pos.le t) x v)) =
          G.second.field (projIcc 0 G.T G.T_pos.le t) x v
      rw [projIcc_of_mem G.T_pos.le ht]
      exact (G.second_equation ⟨t,ht⟩ x v).symm
    · rfl
  potential := H.K
  potential_nonneg := H.K_nonneg
  potential_bound := H.curvature_upper
  small := G.history_small H

end Parent
end EulerParentPacketFrames
end
end EulerChunkUnit

section EulerChunkUnit

/-! The coefficient factory agrees with the physical velocity gradient
and pressure Hessian. The only matching data are the literal Lagrangian
velocity and acceleration laws, not separate coefficient identities. -/

noncomputable section

namespace EulerParentPacketFrames

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerMeanCoefficients
  EulerMeanBoundary EulerMeanHarmonic
open scoped ContDiff

namespace Parent

variable (G : Parent)

def position (t : Icc (0 : ℝ) G.T) (x : Space) : Space :=
  x+G.displacement.field t x

@[simp] theorem position_initial (x : Space) : G.position G.zeroTime x=x := by
  change x+G.displacement.field ⟨0,le_rfl,G.T_pos.le⟩ x=x
  rw [G.initial,add_zero]

theorem position_hasFDerivAt (t : Icc (0 : ℝ) G.T) (x : Space) :
    HasFDerivAt (G.position t) (ContinuousLinearMap.id ℝ Space+
      fderiv ℝ (G.displacement.field t : Space → Space) x) x :=
  (hasFDerivAt_id x).add ((G.displacement.smooth t).differentiable (by norm_num)).differentiableAt.hasFDerivAt

theorem position_frame (t : Icc (0 : ℝ) G.T) (x : Space) :
    HasFDerivAt (G.position t) (G.frame.field t x) (G.ell • x) := by
  rw [G.frame_apply]
  exact G.position_hasFDerivAt t (G.ell • x)

variable (u force : Icc (0 : ℝ) G.T → Space → Space)
  (hu : ∀ t x, DifferentiableAt ℝ (u t) x)
  (hf : ∀ t x, DifferentiableAt ℝ (force t) x)
  (hvelocity : ∀ t x, G.velocity.field t x=u t (G.position t x))
  (hacceleration : ∀ t x, G.acceleration.field t x= -(force t (G.position t x)))

include hu hvelocity in
theorem first_physical (t : Icc (0 : ℝ) G.T) (x : Space) :
    G.first.field t x =
      (fderiv ℝ (u t) (G.position t (G.ell • x))).comp (G.frame.field t x) := by
  rw [G.first_apply]
  have he : (G.velocity.field t : Space → Space) = (u t) ∘ G.position t :=
    funext (hvelocity t)
  rw [he]
  exact ((hu t (G.position t (G.ell • x))).hasFDerivAt.comp (G.ell • x)
    (G.position_frame t x)).fderiv

include hf hacceleration in
theorem second_physical (t : Icc (0 : ℝ) G.T) (x : Space) :
    G.second.field t x =
      -((fderiv ℝ (force t) (G.position t (G.ell • x))).comp (G.frame.field t x)) := by
  rw [G.second_apply]
  have he : (G.acceleration.field t : Space → Space) = fun y => -(force t (G.position t y)) :=
    funext (hacceleration t)
  rw [he]
  exact (((hf t (G.position t (G.ell • x))).hasFDerivAt.comp (G.ell • x)
    (G.position_frame t x)).neg).fderiv

include hu hvelocity in
theorem strain_physical (t : Icc (0 : ℝ) G.T) (x : Space) :
    G.strain.field t x = fderiv ℝ (u t) (G.position t (G.ell • x)) := by
  rw [G.strain_apply,G.first_physical u hu hvelocity]
  apply ContinuousLinearMap.ext
  intro v
  simp only [comp_apply,G.inverse_right]

include hf hacceleration in
theorem curvature_physical (t : Icc (0 : ℝ) G.T) (x : Space) :
    G.curvature.field t x = fderiv ℝ (force t) (G.position t (G.ell • x)) := by
  rw [G.curvature_apply,G.second_physical force hf hacceleration]
  apply ContinuousLinearMap.ext
  intro v
  simp only [neg_apply,comp_apply,G.inverse_right,neg_neg]

include hu hvelocity in
theorem initialStrain_physical (x : Space) :
    G.initialStrain.field x = fderiv ℝ (u G.zeroTime) (G.ell • x) := by
  rw [G.initialStrain_apply,G.first_physical u hu hvelocity,G.position_initial,G.frame_initial]
  exact ContinuousLinearMap.comp_id _

/-- The source low-order hypotheses follow from the actual physical
gradient at time zero and the actual physical pressure-force derivative. -/
def lowBoundsOfPhysical (Be Bc L r K : ℝ)
    (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc) (hL : boundaryLocalizationC1*Bc ≤ L)
    (hr : 0 ≤ r) (hrq : r ≤ 1/4) (hK : 0 ≤ K)
    (hexterior : ∀ x, r ≤ ‖x‖ → ∀ v : Space,
      -Be*‖v‖^2 ≤ ⟪fderiv ℝ (u G.zeroTime) x v,v⟫_ℝ)
    (hcore : ∀ x, ‖x‖ < r → ∀ v : Space,
      -Bc*‖v‖^2 ≤ ⟪fderiv ℝ (u G.zeroTime) x v,v⟫_ℝ)
    (hpressure : ∀ t x v, ⟪fderiv ℝ (force t) x v,v⟫_ℝ ≤ K*‖v‖^2)
    (hsmall : K*(G.T^2/2)+Be*G.T+boundaryLocalizationC2*Bc*r^3*G.T ≤ 1/2) :
    LowBounds G where
  Be := Be
  Bc := Bc
  L := L
  r := r
  K := K
  Be_nonneg := hBe
  Bc_nonneg := hBc
  L_lower := hL
  r_nonneg := hr
  r_le_quarter := hrq
  K_nonneg := hK
  exterior_lower x hx v := by
    rw [G.initialStrain_physical u hu hvelocity]
    exact hexterior (G.ell • x) hx v
  core_lower x hx v := by
    rw [G.initialStrain_physical u hu hvelocity]
    exact hcore (G.ell • x) hx v
  curvature_upper t x v := by
    rw [G.curvature_physical force hf hacceleration]
    exact hpressure t (G.position t (G.ell • x)) v
  small := hsmall

end Parent
end EulerParentPacketFrames
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual differentiation through the oscillating phase graph and a parent
flow. These identities convert the normalized lifted equation into the
ordinary Euler momentum residual of the physical perturbation. -/

noncomputable section

namespace EulerPacketPhysicalTransform

open Set InnerProductSpace ContinuousLinearMap EulerGraphPullback EulerLagrangian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def spaceTimeGraph (k : ℝ) (m : E) : (ℝ × E) →L[ℝ] (ℝ × (E × ℝ)) :=
  (fst ℝ ℝ E).prod ((graphMap k m).comp (snd ℝ ℝ E))

theorem spaceTimeGraph_apply (k : ℝ) (m : E) (q : ℝ × E) :
    spaceTimeGraph k m q = (q.1,(q.2,k*⟪m,q.2⟫_ℝ)) := rfl

def graphVelocity (κ k : ℝ) (m : E) (F : ℝ × E → E →L[ℝ] E)
    (z : ℝ × (E × ℝ) → E) (q : ℝ × E) : E :=
  κ • F q (z (spaceTimeGraph k m q))

theorem graphVelocity_hasFDerivAt (κ k : ℝ) (m : E)
    (F : ℝ × E → E →L[ℝ] E) (z : ℝ × (E × ℝ) → E) (q : ℝ × E)
    (DF : (ℝ × E) →L[ℝ] (E →L[ℝ] E)) (Dz : (ℝ × (E × ℝ)) →L[ℝ] E)
    (hF : HasFDerivAt F DF q) (hz : HasFDerivAt z Dz (spaceTimeGraph k m q)) :
    HasFDerivAt (graphVelocity κ k m F z)
      (κ • ((F q).comp (Dz.comp (spaceTimeGraph k m)) +
        DF.flip (z (spaceTimeGraph k m q)))) q :=
  (hF.clm_apply (hz.comp q (spaceTimeGraph k m).hasFDerivAt)).const_smul κ

theorem graphVelocity_fderiv (κ k : ℝ) (m : E)
    (F : ℝ × E → E →L[ℝ] E) (z : ℝ × (E × ℝ) → E) (q : ℝ × E)
    (DF : (ℝ × E) →L[ℝ] (E →L[ℝ] E)) (Dz : (ℝ × (E × ℝ)) →L[ℝ] E)
    (hF : HasFDerivAt F DF q) (hz : HasFDerivAt z Dz (spaceTimeGraph k m q)) (v : ℝ × E) :
    fderiv ℝ (graphVelocity κ k m F z) q v =
      κ • (DF v (z (spaceTimeGraph k m q)) + F q (Dz (spaceTimeGraph k m v))) := by
  rw [(graphVelocity_hasFDerivAt κ k m F z q DF Dz hF hz).fderiv]
  simp only [smul_apply,add_apply,comp_apply,flip_apply]
  rw [add_comm]

/-- The normalized equation is exactly the ordinary Lagrangian perturbation
equation after evaluation on the phase graph, with its actual derivatives. -/
theorem graph_residual_identity (κ k : ℝ) (hκ : k*κ=1) (m : E)
    (F : ℝ × E → E →L[ℝ] E) (z : ℝ × (E × ℝ) → E) (q : ℝ × E)
    (DF : (ℝ × E) →L[ℝ] (E →L[ℝ] E)) (Dz : (ℝ × (E × ℝ)) →L[ℝ] E)
    (hF : HasFDerivAt F DF q) (hz : HasFDerivAt z Dz (spaceTimeGraph k m q))
    (A : E ≃L[ℝ] E) (hA : F q = A.toContinuousLinearMap) (p : E) :
    fderiv ℝ (graphVelocity κ k m F z) q (1,0) +
      DF (1,0) (A.symm (graphVelocity κ k m F z q)) +
      fderiv ℝ (graphVelocity κ k m F z) q (0,A.symm (graphVelocity κ k m F z q)) +
      A.symm.toContinuousLinearMap.adjoint (κ • p) =
    κ • A (Dz (1,(0,0)) +
      (2 : ℝ) • A.symm (DF (1,0) (z (spaceTimeGraph k m q))) +
      Dz (0,(κ • z (spaceTimeGraph k m q),⟪m,z (spaceTimeGraph k m q)⟫_ℝ)) +
      κ • A.symm (DF (0,z (spaceTimeGraph k m q)) (z (spaceTimeGraph k m q))) +
      A.symm (A.symm.toContinuousLinearMap.adjoint p)) := by
  have hv : A.symm (graphVelocity κ k m F z q) = κ • z (spaceTimeGraph k m q) := by
    simp only [graphVelocity,hA,map_smul,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  have ht : spaceTimeGraph k m (1,0) = (1,(0,0)) := by
    simp only [spaceTimeGraph_apply,inner_zero_right,mul_zero]
  have hs : spaceTimeGraph k m (0,κ • z (spaceTimeGraph k m q)) =
      (0,(κ • z (spaceTimeGraph k m q),⟪m,z (spaceTimeGraph k m q)⟫_ℝ)) := by
    simp only [spaceTimeGraph_apply,real_inner_smul_right,← mul_assoc,hκ,one_mul]
  have ha : ((0 : ℝ),κ • z (spaceTimeGraph k m q)) = κ • (0,z (spaceTimeGraph k m q)) := by
    simp only [Prod.smul_mk,smul_zero]
  rw [hv,graphVelocity_fderiv κ k m F z q DF Dz hF hz,
    graphVelocity_fderiv κ k m F z q DF Dz hF hz,ht,hs,ha]
  simp only [hA,map_smul,smul_apply,map_add,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  module

/-- A literal pullback identity determines the physical momentum residual.
The hypotheses are genuine derivatives of the parent flow and the two fields. -/
theorem euler_residual_of_pullback
    (u w : ℝ × E → E) (p q : ℝ × E → ℝ)
    (X G : ℝ × E → E) (Q : ℝ × E → ℝ) (t : ℝ) (x : E)
    (A : E ≃L[ℝ] E) (Du Dw DG : (ℝ × E) →L[ℝ] E)
    (hXtime : HasDerivAt (fun s => X (s,x)) (u (t,X (t,x))) t)
    (hXspace : HasFDerivAt (fun y => X (t,y)) A.toContinuousLinearMap x)
    (hu : HasFDerivAt u Du (t,X (t,x))) (hw : HasFDerivAt w Dw (t,X (t,x)))
    (hG : HasFDerivAt G DG (t,x))
    (hp : DifferentiableAt ℝ (fun y => p (t,y)) (X (t,x)))
    (hq : DifferentiableAt ℝ (fun y => q (t,y)) (X (t,x)))
    (hwX : ∀ s y, w (s,X (s,y)) = G (s,y))
    (hqX : ∀ y, q (t,X (t,y)) = Q (t,y))
    (hparent : momentumResidual u p (t,X (t,x)) = 0) :
    momentumResidual (fun y => u y+w y) (fun y => p y+q y) (t,X (t,x)) =
      DG (1,0) + Du (0,G (t,x)) + DG (0,A.symm (G (t,x))) +
        A.symm.toContinuousLinearMap.adjoint (gradient (fun y => Q (t,y)) x) := by
  have htime : HasDerivAt (fun s => w (s,X (s,x))) (DG (1,0)) t := by
    have he : (fun s => w (s,X (s,x))) = fun s => G (s,x) := funext (fun s => hwX s x)
    rw [he]
    exact hG.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hspace := hw.comp x ((hasFDerivAt_const t x).prodMk hXspace)
  have he : (fun y => w (t,X (t,y))) = fun y => G (t,y) := funext (hwX t)
  change HasFDerivAt (fun y => w (t,X (t,y))) _ x at hspace
  rw [he] at hspace
  have hgs := hG.comp x (hasFDerivAt_prodMk_right t x)
  have hadv : Dw (0,G (t,x)) = DG (0,A.symm (G (t,x))) := by
    have h := congrArg (fun L : E →L[ℝ] E => L (A.symm (G (t,x)))) (hspace.unique hgs)
    simpa only [comp_apply,prod_apply,zero_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,inr_apply] using h
  have hpress : gradient (fun y => q (t,y)) (X (t,x)) =
      A.symm.toContinuousLinearMap.adjoint (gradient (fun y => Q (t,y)) x) := by
    have h := gradient_pullback_inverse (fun y => q (t,y)) (fun y => X (t,y)) A x hXspace hq
    have heq : (fun y => q (t,X (t,y))) = fun y => Q (t,y) := funext hqX
    simpa only [Function.comp_def,heq] using h
  rw [euler_perturbation_along_flow u w p q (fun s => X (s,x)) t Du Dw (DG (1,0))
    hXtime hu hw htime hp hq hparent,hwX t x,hadv,hpress]

def inverseCoordinates (Y : ℝ × E → E) (q : ℝ × E) : ℝ × E := (q.1,Y q)

def physicalVelocity (κ k : ℝ) (m : E) (F : ℝ × E → E →L[ℝ] E)
    (z : ℝ × (E × ℝ) → E) (Y : ℝ × E → E) : ℝ × E → E :=
  fun q => graphVelocity κ k m F z (inverseCoordinates Y q)

def physicalPressure (Q : ℝ × E → ℝ) (Y : ℝ × E → E) : ℝ × E → ℝ :=
  fun q => Q (inverseCoordinates Y q)

/-- The physical perturbation is defined by the actual inverse flow. The
normalized lifted equation, rather than a physical PDE hypothesis, forces
its Euler momentum residual to vanish. -/
theorem physical_euler_momentum
    (κ k : ℝ) (hκ : k*κ=1) (m : E)
    (F : ℝ × E → E →L[ℝ] E) (z : ℝ × (E × ℝ) → E)
    (u : ℝ × E → E) (p Q : ℝ × E → ℝ) (X Y : ℝ × E → E)
    (t : ℝ) (x : E) (A : E ≃L[ℝ] E)
    (DF : (ℝ × E) →L[ℝ] (E →L[ℝ] E)) (Dz : (ℝ × (E × ℝ)) →L[ℝ] E)
    (Du : (ℝ × E) →L[ℝ] E) (P : E)
    (hleft : ∀ s y, Y (s,X (s,y)) = y)
    (hY : DifferentiableAt ℝ (inverseCoordinates Y) (t,X (t,x)))
    (hXtime : HasDerivAt (fun s => X (s,x)) (u (t,X (t,x))) t)
    (hXspace : HasFDerivAt (fun y => X (t,y)) A.toContinuousLinearMap x)
    (hF : HasFDerivAt F DF (t,x)) (hz : HasFDerivAt z Dz (spaceTimeGraph k m (t,x)))
    (hA : F (t,x) = A.toContinuousLinearMap)
    (hu : HasFDerivAt u Du (t,X (t,x)))
    (hp : DifferentiableAt ℝ (fun y => p (t,y)) (X (t,x)))
    (hQ : DifferentiableAt ℝ (fun y => Q (t,y)) x)
    (hstrain : ∀ v, Du (0,v) = DF (1,0) (A.symm v))
    (hQgradient : gradient (fun y => Q (t,y)) x = κ • P)
    (hparent : momentumResidual u p (t,X (t,x)) = 0)
    (hlift : Dz (1,(0,0)) +
      (2 : ℝ) • A.symm (DF (1,0) (z (spaceTimeGraph k m (t,x)))) +
      Dz (0,(κ • z (spaceTimeGraph k m (t,x)),⟪m,z (spaceTimeGraph k m (t,x))⟫_ℝ)) +
      κ • A.symm (DF (0,z (spaceTimeGraph k m (t,x))) (z (spaceTimeGraph k m (t,x)))) +
      A.symm (A.symm.toContinuousLinearMap.adjoint P) = 0) :
    momentumResidual (fun q => u q+physicalVelocity κ k m F z Y q)
      (fun q => p q+physicalPressure Q Y q) (t,X (t,x)) = 0 := by
  let G := graphVelocity κ k m F z
  have hG := graphVelocity_hasFDerivAt κ k m F z (t,x) DF Dz hF hz
  have hyx : inverseCoordinates Y (t,X (t,x)) = (t,x) := by
    simp only [inverseCoordinates,hleft]
  have hw : DifferentiableAt ℝ (physicalVelocity κ k m F z Y) (t,X (t,x)) := by
    apply DifferentiableAt.comp _ _ hY
    rw [hyx]
    exact hG.differentiableAt
  have hq : DifferentiableAt ℝ (fun y => physicalPressure Q Y (t,y)) (X (t,x)) := by
    have hy := hY.snd.comp (X (t,x)) (hasFDerivAt_prodMk_right t (X (t,x))).differentiableAt
    change DifferentiableAt ℝ (fun y => Y (t,y)) (X (t,x)) at hy
    have hQ' : DifferentiableAt ℝ (fun y => Q (t,y)) (Y (t,X (t,x))) := by
      rw [hleft]
      exact hQ
    change DifferentiableAt ℝ (fun y => Q (t,Y (t,y))) (X (t,x))
    have hcomp := hQ'.comp (X (t,x)) hy
    exact hcomp
  have hphys := euler_residual_of_pullback u (physicalVelocity κ k m F z Y) p
    (physicalPressure Q Y) X G Q t x A Du (fderiv ℝ (physicalVelocity κ k m F z Y) (t,X (t,x)))
    (fderiv ℝ G (t,x)) hXtime hXspace hu hw.hasFDerivAt hG.differentiableAt.hasFDerivAt hp hq
    (fun s y => by simp only [physicalVelocity,inverseCoordinates,hleft]; rfl)
    (fun y => by simp only [physicalPressure,inverseCoordinates,hleft]) hparent
  rw [hstrain,hQgradient] at hphys
  have he := graph_residual_identity κ k hκ m F z (t,x) DF Dz hF hz A hA P
  rw [hlift,map_zero,smul_zero] at he
  exact hphys.trans he

end EulerPacketPhysicalTransform
end
end EulerChunkUnit


