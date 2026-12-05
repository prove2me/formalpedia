-- Prove2me | solution 1 for GlobalTheory.TopExt.hat_transport
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:14:04.417003+00:00
-- url     : https://prove2.me/submissions/97f5dfea-9468-4fb4-9fbc-3de5f498e658

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_1e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridTopVertexFramePointTransportLattice
import Theorems.hex_f2.hex_16.Thm_GlobalTheory_TopExt_crd_extM
import Theorems.hex_62.hex_72.Thm_GlobalTheory_TopExt_mem_hat_sum
import Theorems.hex_8c.hex_a3.Thm_GlobalTheory_TopExt_prj_extM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TopExt
open Formalism.UG GlobalTheory.AutFunCounterexample
variable {D : D7} {A B : HSp D}
local notation "σ" => (D.sp.cm.sig : D.host.E →+* D.host.E)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "ιf" => inclE (F := F) (E := E) (Formalism.L2.Herm.Af F)
local notation "hat" => Formalism.L2.Herm.hatL (F := F) (E := E)
variable {n k c : ℕ} {M : Matrix (Fin n) (Fin k) E} {a : Matrix (Fin n) (Fin c) E} {Q : Matrix (Fin k) (Fin n) E}
  {C : Matrix (Fin c) (Fin n) E}
theorem solution (QM : Q * M = 1) (Qa : Q * a = 0) (CM : C * M = 0) (Ca : C * a = 1)
    (sp : M.map ιf * Q.map ιf + a.map ιf * C.map ιf = 1) {Λ₀ Λ : Submodule (𝓞 E) (Fin k → E)}
    {Λ₁ : Submodule (𝓞 E) (Fin c → E)} {Λs₀ Λs : Submodule (𝓞 E) (Fin n → E)}
    (hs₀ : ∀ x, x ∈ Λs₀ ↔ ∃ y ∈ Λ₀, ∃ u ∈ Λ₁, x = M *ᵥ y + a *ᵥ u)
    (hs : ∀ x, x ∈ Λs ↔ ∃ y ∈ Λ, ∃ u ∈ Λ₁, x = M *ᵥ y + a *ᵥ u)
    (T : Matrix (Fin k) (Fin k) (E ⊗[F] Formalism.L2.Herm.Af F)) (hT : ∀ w, w ∈ hat Λ₀ ↔ T *ᵥ w ∈ hat Λ) (v) :
    v ∈ hat Λs₀ ↔ extM (M.map ιf) (Q.map ιf) T *ᵥ v ∈ hat Λs := by
  have qm : Q.map ιf * M.map ιf = 1 := by
    rw [← Matrix.map_mul, QM, Matrix.map_one _ (map_zero _) (map_one _)]
  have cm : C.map ιf * M.map ιf = 0 := by
    rw [← Matrix.map_mul, CM]; ext i j; simp
  rw [mem_hat_sum QM Qa CM Ca sp hs₀, mem_hat_sum QM Qa CM Ca sp hs, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    prj_extM _ _ _ qm, crd_extM _ _ _ _ cm, ← Matrix.mulVec_mulVec, hT]
