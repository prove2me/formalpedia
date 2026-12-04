-- Prove2me | Definitions.hex_3b.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLRadTAsmA
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLRadTAsmA
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T17:47:41.466702+00:00
-- url     : https://prove2.me/theorems/3b2f3abd-f833-5ce2-bb0f-0306f731c4ca
-- title:
--   Cut GCore GTCLRad TAsm A
-- statement:
--   Definitions and structural lemmas for Cut GCore GTCLRad TAsm A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCLRadTAsmA.lean

import Definitions.hex_fb.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLRadTCut
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_d8.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedF
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_d6.hex_fc.Thm_Formalism_FourierDecayAlt_P_radical_reduction_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadTA
noncomputable section
open Classical
def Ann {k r : ℕ} (z z' : Fin (2 * r + k + 1) → ℂ) : Set ℂ := {ζ | Tz k r z * Tz k r z' < Complex.normSq ζ}
def e2 : Fin 2 → ℂ := ![1, Complex.I]
def crd : Fin 2 → (ℂ →L[ℝ] ℝ) := ![Complex.reCLM, Complex.imCLM]
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
end
section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
def fibS (z z' : Fin (2 * r + k + 1) → ℂ) (μs : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (π : Q.Mx k r → (Wp →L[ℂ] Wp)) (π' : Q.Mx k r → (Wq →L[ℂ] Wq)) (ζ : ℂ) : Submodule ℂ (Wq →L[ℂ] Wp) where
  carrier := NF.Fib k r z z' μs π π' ζ
  add_mem' := by
    intro X X' hX hX' p hp
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hX p hp, hX' p hp]
  zero_mem' := by
    intro p _
    simp
  smul_mem' := by
    intro s X hX p hp
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hX p hp]
end
end
noncomputable section
open Classical
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {z z' : Fin (2 * r + k + 1) → ℂ} {μs : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
  {π : Q.Mx k r → (Wp →L[ℂ] Wp)} {π' : Q.Mx k r → (Wq →L[ℂ] Wq)}
  {Pr : (Wq →L[ℂ] Wp) →ₗ[ℂ] (Wq →L[ℂ] Wp)}
def phiP (z z' : Fin (2 * r + k + 1) → ℂ) (Pr : (Wq →L[ℂ] Wp) →ₗ[ℂ] (Wq →L[ℂ] Wp)) (p : ℂ → (Wq →L[ℂ] Wp)) :
    (Fin r → ℂ) × ℂ → (Wq →L[ℂ] Wp) :=
  (NF.QR k r z z').indicator fun q => Pr (p q.2)
def Gd (z z' : Fin (2 * r + k + 1) → ℂ) (μs : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (π : Q.Mx k r → (Wp →L[ℂ] Wp)) (π' : Q.Mx k r → (Wq →L[ℂ] Wq)) (Pr : (Wq →L[ℂ] Wp) →ₗ[ℂ] (Wq →L[ℂ] Wp)) : Prop :=
  NF.RadBase k r z z' μs π π' ∧ ∀ x, ∀ ζ ∈ Ann z z', Pr x ∈ NF.Fib k r z z' μs π π' ζ
theorem pr_contDiff (Pr : (Wq →L[ℂ] Wp) →ₗ[ℂ] (Wq →L[ℂ] Wp)) : ContDiff ℝ ∞ (fun x => Pr x) :=
  (LinearMap.toContinuousLinearMap (Pr.restrictScalars ℝ)).contDiff
theorem phiP_mem (hG : Gd z z' μs π π' Pr) {p : ℂ → (Wq →L[ℂ] Wp)} (hp : ContDiff ℝ ∞ p) :
    phiP z z' Pr p ∈ NF.RadSec k r z z' μs π π' := by
  refine ⟨?_, fun q hq => ?_, fun q hq => ?_⟩
  · refine ((pr_contDiff Pr).comp (hp.comp contDiff_snd)).contDiffOn.congr fun q hq => ?_
    simp only [phiP, Set.indicator_of_mem hq, Function.comp]
  · simp only [phiP, Set.indicator_of_mem hq]
    exact hG.2 _ _ hq.2
  · simp only [phiP, Set.indicator_of_notMem hq]
def PhiP (z z' : Fin (2 * r + k + 1) → ℂ) (μs : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (π : Q.Mx k r → (Wp →L[ℂ] Wp)) (π' : Q.Mx k r → (Wq →L[ℂ] Wq)) (Pr : (Wq →L[ℂ] Wp) →ₗ[ℂ] (Wq →L[ℂ] Wp))
    (p : ℂ → (Wq →L[ℂ] Wp)) : Q.RadSp k r z z' π π' :=
  if h : Gd z z' μs π π' Pr ∧ ContDiff ℝ ∞ p then
    ⟨Classical.choose (Formalism.FourierDecayAlt.P.radical_reduction_surjective Wp Wq k r z z' μs π π' h.1.1 (phiP z z' Pr p)
      (phiP_mem h.1 h.2)),
     (Classical.choose_spec (Formalism.FourierDecayAlt.P.radical_reduction_surjective Wp Wq k r z z' μs π π' h.1.1 (phiP z z' Pr p)
      (phiP_mem h.1 h.2))).1⟩
  else 0
def VV (z z' : Fin (2 * r + k + 1) → ℂ) (μs : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (π : Q.Mx k r → (Wp →L[ℂ] Wp)) (π' : Q.Mx k r → (Wq →L[ℂ] Wq)) (Pr : (Wq →L[ℂ] Wp) →ₗ[ℂ] (Wq →L[ℂ] Wp))
    (T : Module.End ℂ (Q.RadSp k r z z' π π')) (c0 : Fin r → ℂ) (p : ℂ → (Wq →L[ℂ] Wp)) (ζ : ℂ) : Wq →L[ℂ] Wp :=
  NF.radR k r z z' μs ((T (PhiP z z' μs π π' Pr p) : Q.RadSp k r z z' π π') : Q.Fn k r (Wq →L[ℂ] Wp)) (c0, ζ)
variable {T : Module.End ℂ (Q.RadSp k r z z' π π')} {c0 : Fin r → ℂ}
end
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadTA


