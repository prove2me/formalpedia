-- Prove2me | Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T22:34:26.705309+00:00
-- url     : https://prove2.me/theorems/c9f4583a-9adb-59dd-ac7c-08fd49bdf9a4
-- title:
--   Is Transv
-- statement:
--   Definitions and structural lemmas for Is Transv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTransv.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open Formalism.UG (cT)
namespace GlobalTheory.EisCT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
def StabL (x : Matrix (Fin n) (Fin 1) E) (g : GAd σ J) : Prop :=
  ∃ l : (AF F ⊗[F] E)ˣ, (matHom _ σ J g).1 * adMat F x = l.1 • adMat F x
def IsTransv (x : Matrix (Fin n) (Fin 1) E) (T : Set (ratPts σ J)) : Prop :=
  ∀ γ : ratPts σ J, ∃! t, t ∈ T ∧ StabL σ J x (γ * t⁻¹ : ratPts σ J).1
def OrthL (x : Matrix (Fin n) (Fin 1) E) (g : GAd σ J) : Prop :=
  adMat F (cT (σ : E →+* E) x * J) * (matHom _ σ J g⁻¹).1 * adMat F x = 0
def lineSet (x : Matrix (Fin n) (Fin 1) E) (T : Set (ratPts σ J)) : Set (ratPts σ J) :=
  {t | t ∈ T ∧ StabL σ J x t.1}
def midSet (x : Matrix (Fin n) (Fin 1) E) (T : Set (ratPts σ J)) : Set (ratPts σ J) :=
  {t | t ∈ T ∧ ¬ StabL σ J x t.1 ∧ OrthL σ J x t.1}
def bigSet (x : Matrix (Fin n) (Fin 1) E) (T : Set (ratPts σ J)) : Set (ratPts σ J) :=
  {t | t ∈ T ∧ ¬ OrthL σ J x t.1}
def fs (h : GAd σ J → ℝ) (s : ℂ) (g : GAd σ J) : ℂ := (h g : ℂ) ^ (s + ((n : ℂ) - 1) / 2)
def lineSum (x : Matrix (Fin n) (Fin 1) E) (T : Set (ratPts σ J)) (h : GAd σ J → ℝ) (s : ℂ) (g : GAd σ J) : ℂ :=
  ∑' t : lineSet σ J x T, fs σ J h s (t.1.1 * g)
def midSum (x : Matrix (Fin n) (Fin 1) E) (T : Set (ratPts σ J)) (h : GAd σ J → ℝ) (s : ℂ) (g : GAd σ J) : ℂ :=
  ∑' t : midSet σ J x T, fs σ J h s (t.1.1 * g)
def bigSum (x : Matrix (Fin n) (Fin 1) E) (T : Set (ratPts σ J)) (h : GAd σ J → ℝ) (s : ℂ) (g : GAd σ J) : ℂ :=
  ∑' t : bigSet σ J x T, fs σ J h s (t.1.1 * g)
end GlobalTheory.EisCT
end


