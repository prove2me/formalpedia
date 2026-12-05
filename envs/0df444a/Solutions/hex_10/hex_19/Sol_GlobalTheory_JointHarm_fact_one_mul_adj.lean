-- Prove2me | solution 1 for GlobalTheory.JointHarm.fact_one_mul_adj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:21:47.973375+00:00
-- url     : https://prove2.me/submissions/ac3edc75-1de6-4edd-b6e7-c1f38eca7384

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Theorems.hex_9c.hex_e9.Thm_GlobalTheory_JointHarm_FMul_fmat_conj
import Theorems.hex_94.hex_70.Thm_GlobalTheory_JointHarm_FMul_fmat_mul
import Theorems.hex_fb.hex_6e.Thm_GlobalTheory_JointHarm_FMul_fmat_one
import Theorems.hex_e5.hex_2b.Thm_GlobalTheory_JointHarm_FMul_fockL_lsub_adj
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_JointHarm_FMul_lsub_mul
import Theorems.hex_9c.hex_08.Thm_GlobalTheory_JointHarm_FMul_lsub_one
import Theorems.hex_7a.hex_18.Thm_GlobalTheory_JointHarm_fchar_conj
import Theorems.hex_f6.hex_a4.Thm_GlobalTheory_JointHarm_fchar_mul
import Theorems.hex_30.hex_18.Thm_GlobalTheory_JointHarm_fchar_one
import Theorems.hex_f2.hex_d3.Thm_GlobalTheory_JointHarm_fsub_eq_lsub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JointHarm
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution : ∀ (D : D7) (m n : ℕ) (ε : D.what₂.Tau → Fin m → Bool) (x₁ x₂ x₃ : D.what₂.Tau → ℤ), fact (n := n) ε x₁ x₂ x₃ 1 1 = 1 ∧ (∀ (k k' : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ) (u u' : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ), (∀ τ, k τ ∈ GlobalTheory.Dec.KC (ε τ)) → (∀ τ, k' τ ∈ GlobalTheory.Dec.KC (ε τ)) → (∀ τ, IsUnit (u τ)) → (∀ τ, IsUnit (u' τ)) → fact ε x₁ x₂ x₃ (k * k') (u * u') = fact ε x₁ x₂ x₃ k u * fact ε x₁ x₂ x₃ k' u') ∧ ∀ (k : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ) (u : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ), (∀ τ, k τ ∈ GlobalTheory.Dec.KC (ε τ)) → (∀ τ, IsUnit (u τ)) → ∀ F F' : PolF D m n, fockL (fact ε x₁ x₂ x₃ k u F) F' = fockL F (fact ε x₁ x₂ x₃ (fun τ => (k τ)ᴴ) (fun τ => (u τ)ᴴ) F') := by
  intro D m n ε x₁ x₂ x₃
  refine ⟨?_, fun k k' u u' hk hk' _ _ => ?_, fun k u hk _ F F' => ?_⟩
  · rw [fact, fchar_one, one_smul, fsub_eq_lsub, FMul.fmat_one, FMul.lsub_one]
    rfl
  · simp only [fact]
    rw [fchar_mul ε x₁ x₂ x₃ k k' u u' hk, smul_mul_smul_comm, fsub_eq_lsub, fsub_eq_lsub, fsub_eq_lsub,
      FMul.fmat_mul ε k k' u u' hk', FMul.lsub_mul]
    rfl
  · simp only [fact]
    rw [fchar_conj ε x₁ x₂ x₃ k u hk, fsub_eq_lsub, fsub_eq_lsub, FMul.fmat_conj ε k u hk]
    simp only [LinearMap.smul_apply, AlgHom.toLinearMap_apply, LinearMap.map_smulₛₗ, starRingEnd_apply,
      RingHom.id_apply, FMul.fockL_lsub_adj]
