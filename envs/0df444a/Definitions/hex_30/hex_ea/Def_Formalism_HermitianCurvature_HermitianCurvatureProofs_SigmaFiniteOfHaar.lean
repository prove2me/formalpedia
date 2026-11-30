-- Prove2me | Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:05:18.779818+00:00
-- url     : https://prove2.me/theorems/30eaf2e0-9864-4e16-a0b8-3ee578a6a1fc
-- title:
--   Sigma Finite Of Haar
-- statement:
--   Definitions and structural lemmas for Sigma Finite Of Haar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SigmaFiniteOfHaar.lean

import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_cf.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RightSingleRule_PatEntryZero
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val
attribute [local simp] NFOne.sg_val


set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
section psi
variable {k r : ℕ}
end psi
section eq
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
def lmulHomeo (n : B.Mat k r) (hn : IsUnit n.det) : Mt k r ≃ₜ Mt k r where
  toFun x := n * Matrix.of x
  invFun x := n⁻¹ * Matrix.of x
  left_inv x := by
    show n⁻¹ * (n * Matrix.of x) = x
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hn, Matrix.one_mul]; rfl
  right_inv x := by
    show n * (n⁻¹ * Matrix.of x) = x
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hn, Matrix.one_mul]; rfl
  continuous_toFun := by
    show Continuous fun x : Mt k r => n * Matrix.of x
    exact Continuous.matrix_mul continuous_const continuous_id
  continuous_invFun := by
    show Continuous fun x : Mt k r => n⁻¹ * Matrix.of x
    exact Continuous.matrix_mul continuous_const continuous_id
end eq
section rule
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
end rule
section ring
open Classical Formalism.FourierDecayAlt.P.CapelliWordSumExpansion
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
def KrW (Bs : B.RealPlaceData k r Wp Wq) (F : B.Mat k r → (Wq →L[ℂ] Wp)) (U₀ : Set (B.Mat k r)) (hU₀ : IsOpen U₀)
    (hK : ∀ g ∈ U₀, g ∈ B.GV k r → Loc (⊤ : ℕ∞) (Kr Bs F) g) : Wsm (E := Wq →L[ℂ] Wp) U₀ :=
  ⟨fun g => if g ∈ U₀ ∧ g ∈ B.GV k r then Kr Bs F g else 0, fun g hg hgG =>
    loc_of_eq (hK g hg hgG) hU₀ hg (fun x hx hxG => by simp [hx, hxG])⟩
def LaK (Bs : B.RealPlaceData k r Wp Wq) (F : B.Mat k r → (Wq →L[ℂ] Wp)) (U₀ : Set (B.Mat k r)) (hU₀ : IsOpen U₀)
    (hK : ∀ g ∈ U₀, g ∈ B.GV k r → Loc (⊤ : ℕ∞) (Kr Bs F) g) (x₀ : B.Mat k r) :
    Module.End ℂ (Wsm (E := Wq →L[ℂ] Wp) U₀) →ₗ[ℂ] (Wq →L[ℂ] Wp) where
  toFun X := (X (KrW Bs F U₀ hU₀ hK)).1 x₀
  map_add' X Y := rfl
  map_smul' c X := rfl
end ring
end Formalism.FourierDecayAlt.P.PBG


