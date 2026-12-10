-- Prove2me | Definitions.hex_e1.hex_b0.Def_EulerChunk3641_010bb_a
-- name    : EulerChunk3641_010bb_a
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T18:50:13.456193+00:00
-- url     : https://prove2.me/theorems/e1b06e09-e6de-5151-9e82-c106fe5a6865
-- title:
--   Euler blowup chunk 010bb_a (#3641)
-- statement:
--   Chunk 010bb_a (split piece 1/6 of 010bb) of the modular Lean proof of finite-time Euler blowup on $\mathbb{R}^3$ (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries. Gate run 13 frontier post; predecessor 010ba is PUBLISHED server-side.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane); split lane wave6/euler7 STAGED-VERIFIED, sandbox lake build OK 5.9s; see handoffs/euler/010bb_a/metadata.json and POST-SEQUENCE.md.

import Definitions.hex_83.hex_4c.Def_EulerChunk3641_000
import Definitions.hex_52.hex_28.Def_EulerChunk3641_001
import Definitions.hex_2c.hex_86.Def_EulerChunk3641_002
import Definitions.hex_4e.hex_20.Def_EulerChunk3641_003
import Definitions.hex_4e.hex_05.Def_EulerChunk3641_004
import Definitions.hex_c6.hex_ee.Def_EulerChunk3641_007
import Definitions.hex_52.hex_90.Def_EulerChunk3641_007b
import Definitions.hex_a3.hex_ab.Def_EulerChunk3641_007c
import Definitions.hex_dd.hex_70.Def_EulerChunk3641_007c2
import Definitions.hex_1c.hex_81.Def_EulerChunk3641_007c3
import Definitions.hex_a5.hex_3d.Def_EulerChunk3641_007d
import Definitions.hex_6f.hex_46.Def_EulerChunk3641_008
import Definitions.hex_cd.hex_85.Def_EulerChunk3641_008c
import Definitions.hex_d1.hex_d9.Def_EulerChunk3641_008d
import Definitions.hex_3d.hex_16.Def_EulerChunk3641_008e
import Definitions.hex_51.hex_c7.Def_EulerChunk3641_008ex
import Definitions.hex_56.hex_e0.Def_EulerChunk3641_008f
import Definitions.hex_76.hex_03.Def_EulerChunk3641_008g
import Definitions.hex_c3.hex_f4.Def_EulerChunk3641_009
import Definitions.hex_b3.hex_ba.Def_EulerChunk3641_009c
import Definitions.hex_19.hex_bc.Def_EulerChunk3641_009d2
import Definitions.hex_2a.hex_af.Def_EulerChunk3641_009dx
import Definitions.hex_a6.hex_d1.Def_EulerChunk3641_009e
import Definitions.hex_13.hex_dc.Def_EulerChunk3641_009f
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_ee.hex_91.Def_EulerChunk3641_010a
import Definitions.hex_21.hex_44.Def_EulerChunk3641_010bz
import Definitions.hex_d2.hex_89.Def_EulerChunk3641_010ba

section EulerChunkUnit

/-!
# Quantitative bounds for the actual frozen forward equation

The frozen coefficient has a polynomial tensor multiplier bound derived
from the original coefficient and the H3 Green bound. Its fixed-Sobolev
forcing block is bounded directly by the original initial/forcing blocks.
No profile extremum, inverse amplitude, or raw weighted primitive is used.
-/

noncomputable section

namespace EulerLinearDuhamel

open Set ContinuousLinearMap EulerContinuousTimeIntegral EulerContinuousTimeWeight
  EulerContinuousPathCalculus EulerOperatorGevreyCalculus EulerGevrey EulerParameterWordGevrey
open scoped ContDiff

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T) (B : P → C(Icc (0 : ℝ) T,E →L[ℝ] E))
  (U : ∀ x, Evolution T hT (B x))
  (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)

private local instance : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,E) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,E) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,E →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,E →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E)) := inferInstance
private local instance : NormedSpace ℝ (C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E)) := inferInstance

/-- The frozen coefficient amplitude is polynomial in the original coefficient and H3 constant. -/
def frozenAmplitude (T C CB : ℝ) : ℝ := 1+2*C*T*CB

/-- Actual derivatives of the frozen coefficient have the stated polynomial bound. -/
theorem frozenOperator_bound (hB : ContDiff ℝ ∞ B)
    (hg₀ : g ⟨0,le_rfl,hT⟩ = 1) (C CB Rc : ℝ) (hC : 0 ≤ C) (hCB : 0 ≤ CB) (hRc : 0 ≤ Rc)
    (hBb : ∀ n y, ‖iteratedFDeriv ℝ n B y‖ ≤ CB*majorant Rc 0 n)
    (x : P) (hU : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ‖(U x).propagator t s‖ ≤ C*g t/g s)
    (n : ℕ) (y : P) :
    ‖iteratedFDeriv ℝ n (frozenOperator T hT B U g hg x) y‖ ≤
      frozenAmplitude T C CB*majorant Rc 0 n := by
  let K := (U x).weightedForcing g hg
  let D := (fun z => multiplier (B z))-fun _ => multiplier (B x)
  have hM := contDiff_multiplier B hB
  have hD : ContDiff ℝ ∞ D := hM.sub contDiff_const
  have hMb := multiplier_bound B hB Rc CB hRc hCB 0 hBb
  have hMx : ‖multiplier (B x)‖ ≤ CB := by
    simpa only [norm_iteratedFDeriv_zero, majorant, Nat.add_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] using hMb 0 x
  have hDb := sub_bound (fun z => multiplier (B z)) (fun _ : P => multiplier (B x))
    hM contDiff_const Rc CB CB 0 hMb (const_bound (multiplier (B x)) Rc CB hRc hMx)
  have hKb : ‖K‖ ≤ C*T := (U x).weightedForcing_norm g hg hg₀ C hC hU
  have hKD (j : ℕ) (z : P) : ‖iteratedFDeriv ℝ j (fun w => K.comp (D w)) z‖ ≤
      (2*C*T*CB)*majorant Rc 0 j := by
    have h := clm_comp_const_left_bound K D hD Rc (CB+CB) hRc (by positivity) 0 hDb j z
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (majorant_nonneg Rc hRc 0 j)
    calc
      ‖K‖*(CB+CB) ≤ (C*T)*(CB+CB) := mul_le_mul_of_nonneg_right hKb (by positivity)
      _ = 2*C*T*CB := by ring
  have h := sub_bound (fun _ : P => ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) T,E))
    (fun z => K.comp (D z)) contDiff_const (contDiff_const.clm_comp hD)
    Rc 1 (2*C*T*CB) 0
    (const_bound (ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) T,E)) Rc 1 hRc norm_id_le) hKD n y
  exact h

/-- The transformed right side preserves the original fixed-Sobolev external radius. -/
theorem frozenForcing_block_bound {ι : Type*} [Fintype ι] (directions : ι → P) (q : ℕ)
    (f : P → C(Icc (0 : ℝ) T,E)) (a₀ : P → E)
    (hf : ContDiff ℝ ∞ f) (ha₀ : ContDiff ℝ ∞ a₀)
    (hg₀ : g ⟨0,le_rfl,hT⟩ = 1) (C A D R : ℝ) (hC : 0 ≤ C)
    (x : P) (hU : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ‖(U x).propagator t s‖ ≤ C*g t/g s)
    (d : ℕ) (hfa : ∀ n, block directions q f n x ≤ D*majorant R d n)
    (haa : ∀ n, block directions q a₀ n x ≤ A*majorant R d n) (n : ℕ) :
    block directions q (frozenForcing T hT B U g hg f a₀ x) n x ≤
      (C*A+C*T*D)*majorant R d n := by
  let H := (U x).weightedInitial g hg
  let K := (U x).weightedForcing g hg
  have hH := block_comp_clm_le directions q H a₀ ha₀ n x
  have hK := block_comp_clm_le directions q K f hf n x
  have hs := block_add_le directions q (H ∘ a₀) (K ∘ f)
    (H.contDiff.comp ha₀) (K.contDiff.comp hf) n x
  apply hs.trans
  calc
    _ ≤ C*(A*majorant R d n)+(C*T)*(D*majorant R d n) := add_le_add
      (hH.trans (mul_le_mul ((U x).weightedInitial_norm g hg hg₀ C hC hU)
        (haa n) (block_nonneg directions q a₀ n x) hC))
      (hK.trans (mul_le_mul ((U x).weightedForcing_norm g hg hg₀ C hC hU)
        (hfa n) (block_nonneg directions q f n x) (mul_nonneg hC hT)))
    _ = _ := by ring

end EulerLinearDuhamel
end
end EulerChunkUnit


