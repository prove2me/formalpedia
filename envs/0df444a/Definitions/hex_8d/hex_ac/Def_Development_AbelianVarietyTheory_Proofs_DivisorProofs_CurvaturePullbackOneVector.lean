-- Prove2me | Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:15:42.435887+00:00
-- url     : https://prove2.me/theorems/8dac6d35-d188-56ca-a583-2de515d5d6c2
-- title:
--   Curvature Pullback One Vector
-- statement:
--   Definitions and structural lemmas for Curvature Pullback One Vector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvaturePullbackOneVector.lean

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_e8.hex_fa.Thm_GlobalTheory_TorsionForm_dbar_add_vector
import Theorems.hex_7b.hex_8f.Thm_GlobalTheory_TorsionForm_dz_add_vector
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply


set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TorsionForm.OneVec.CurvPull
section Lin
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
theorem fderiv_cplx (D : V →L[ℝ] W) (c : ℂ) (w : V) :
    D (c • w) = (c.re : ℂ) • D w + (c.im : ℂ) • D (Complex.I • w) := by
  have hc : c • w = c.re • w + c.im • (Complex.I • w) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  rw [hc, map_add, map_smul, map_smul, Complex.coe_smul, Complex.coe_smul]
theorem dz_add_vector (f : V → W) (P v w : V) : d10 f P (v + w) = d10 f P v + d10 f P w := by
  unfold d10; simp only [smul_add, map_add]; module
theorem d10_smul (f : V → W) (P v : V) (c : ℂ) : d10 f P (c • v) = c • d10 f P v := by
  unfold d10
  rw [smul_smul, fderiv_cplx _ c v, fderiv_cplx _ (Complex.I * c) v]
  have e1 : (Complex.I * c).re = - c.im := by simp
  have e2 : (Complex.I * c).im = c.re := by simp
  rw [e1, e2]
  conv_rhs => rw [← Complex.re_add_im c]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq] <;> ring
theorem dbar_add_vector (f : V → W) (P v w : V) : d01 f P (v + w) = d01 f P v + d01 f P w := by
  unfold d01; simp only [smul_add, map_add]; module
theorem d01_smul (f : V → W) (P v : V) (c : ℂ) : d01 f P (c • v) = star c • d01 f P v := by
  unfold d01
  rw [smul_smul, fderiv_cplx _ c v, fderiv_cplx _ (Complex.I * c) v]
  have e1 : (Complex.I * c).re = - c.im := by simp
  have e2 : (Complex.I * c).im = c.re := by simp
  rw [e1, e2]
  conv_rhs => rw [← Complex.re_add_im c]
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq] <;> ring
end Lin
section Lin2
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
def d10Linear (f : V → W) (P : V) : V →ₗ[ℂ] W where
  toFun := d10 f P
  map_add' := dz_add_vector f P
  map_smul' := fun c v => d10_smul f P v c
def d01ConjLinear (f : V → W) (P : V) : V →ₗ⋆[ℂ] W where
  toFun := d01 f P
  map_add' := dbar_add_vector f P
  map_smul' := fun c v => d01_smul f P v c
end Lin2
section Ops
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
def contrL {m : ℕ} (i : Fin m) : Ext m →L[ℂ] Ext m :=
  LinearMap.toContinuousLinearMap
    { toFun := contr i
      map_add' := fun x y => by funext S; simp only [contr, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c x => by
        funext S; simp only [contr, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
end Ops
section JoinLemmas
open GlobalTheory.TorsionForm.OneVec.StrPull
end JoinLemmas
section Coord
open GlobalTheory.TorsionForm.OneVec.StrPull
end Coord
section Key
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
def epsS (S : Finset (Fin (1 + 1))) : ℂ :=
  (if Fin.castAdd 1 (0 : Fin 1) ∈ S then -1 else 1) * (if Fin.natAdd 1 (0 : Fin 1) ∈ S then -1 else 1)
end Key
section Main
variable {g : ℕ}
variable {n : ℕ} (a : Fin n → ℂ) (S : Finset (Fin (1 + 1))) (c : ℂ)
end Main
end GlobalTheory.TorsionForm.OneVec.CurvPull


