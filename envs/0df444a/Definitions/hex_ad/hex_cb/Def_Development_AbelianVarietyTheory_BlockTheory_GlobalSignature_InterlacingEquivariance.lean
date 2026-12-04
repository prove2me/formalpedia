-- Prove2me | Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
-- name    : Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T10:05:03.939294+00:00
-- url     : https://prove2.me/theorems/adcbd92a-ccc7-5d78-9059-8fceabb954d3
-- title:
--   Interlacing Equivariance
-- statement:
--   Definitions and structural lemmas for Interlacing Equivariance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/InterlacingEquivariance.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
def brOne (K : Type) [Field K] {N n : ℕ} (hN : N = n + 1) (lam : DomWeight N) (sg : DomWeight n) :
    MvPolynomial (Fin N × Fin N) K →ₗ[K] MvPolynomial (Fin n × Fin n) K :=
  (rename (Prod.snd : Unit × Fin n × Fin n → Fin n × Fin n)).toLinearMap ∘ₗ
    (VV K fun _ : Unit => sg).subtype ∘ₗ
      Br.brStdP (K := K) hN (fun _ : Unit => lam) (fun _ : Unit => sg) ∘ₗ
        (rename (fun v : Fin N × Fin N => (((), v) : Unit × Fin N × Fin N))).toLinearMap
def OnePlace : Prop :=
  ∀ (N n : ℕ) (hN : N = n + 1) (lam : DomWeight N) (sg : DomWeight n),
    Br.Interlace hN lam sg → Br.SameShift lam sg →
      Formalism.MainNotions.PrimeDegreeVariant.IsBr hN.symm lam sg (brOne ℂ hN lam sg)
def Equivariance : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι] (N n : ℕ) (hN : N = n + 1)
    (lam : ι → DomWeight N) (sg : ι → DomWeight n),
    (∀ τ, Br.Interlace hN (lam τ) (sg τ)) → Br.BrEquiv K hN lam sg
def Integrality : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (N n : ℕ) (hN : N = n + 1)
    (lam : ι → DomWeight N) (sg : ι → DomWeight n), Br.BrIntegral K hN lam sg
def Homogeneity : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι] (N n : ℕ) (hN : N = n + 1)
    (lam : ι → DomWeight N) (sg : ι → DomWeight n),
    (∀ τ, Br.Interlace hN (lam τ) (sg τ)) → (∀ τ, Br.SameShift (lam τ) (sg τ)) →
    ∀ t : ι → Kˣ,
      Br.brStd hN lam sg ∘ₗ (rhoK lam fun τ => (Formalism.MainNotions.PrimeDegreeVariant.lastGL K N (t τ))⁻¹) = Br.brAt hN lam sg (fun τ => (t τ : K)) ∧
      Br.brAt hN lam sg (fun τ => (t τ : K)) =
        ((∏ τ, t τ ^ (-((∑ i, (lam τ).w i) - ∑ i, (sg τ).w i)) : Kˣ) : K) • Br.brStd hN lam sg
def Members : Prop :=
  ∀ (X : Fields) (Word : Type) (R : Ranks) (W : Wts X Word R), W.Ok → ∀ (u : Word) (τ : X.Tau),
    Br.Interlace (N_m_succ R) (W.lamTrue u R.m τ) (W.sgTrue τ) ∧ Br.SameShift (W.lamTrue u R.m τ) (W.sgTrue τ)
def Statement : Prop := OnePlace ∧ Equivariance ∧ Integrality ∧ Homogeneity ∧ Members
def Transposed : Prop :=
  ∀ (N n : ℕ) (hN : N = n + 1) (lam : DomWeight N) (sg : DomWeight n),
    Br.Interlace hN lam sg → Br.SameShift lam sg →
      ∃ io, Formalism.MainNotions.PrimeDegreeVariant.IsIota hN.symm lam sg io ∧ Formalism.MainNotions.PrimeDegreeVariant.IsTranspose lam sg io (brOne ℂ hN lam sg)
def Tensor : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι] (N n : ℕ) (hN : N = n + 1)
    (lam : ι → DomWeight N) (sg : ι → DomWeight n),
    (∀ τ, Br.Interlace hN (lam τ) (sg τ)) → (∀ τ, Br.SameShift (lam τ) (sg τ)) →
    ∀ (f : ι → MvPolynomial (Fin N × Fin N) K) (G : VV K lam), (∀ τ, f τ ∈ nablaSq K N (lam τ)) → (G : Pol K ι N) = ten f →
      ((Br.brStd hN lam sg G : VV K sg) : Pol K ι n) = ten fun τ => brOne K hN (lam τ) (sg τ) (f τ)
def BaseChange : Prop :=
  ∀ (K K' : Type) [Field K] [CharZero K] [Field K'] (φ : K →+* K') (N n : ℕ) (hN : N = n + 1)
    (lam : DomWeight N) (sg : DomWeight n), Br.Interlace hN lam sg → Br.SameShift lam sg →
    ∀ f ∈ nablaSq K N lam, brOne K' hN lam sg (map φ f) = map φ (brOne K hN lam sg f)
def iotaNormSq {N n : ℕ} (hN : N = n + 1) (lam : DomWeight N) (sg : DomWeight n) : ℝ :=
  ((Formalism.MainNotions.PrimeDegreeVariant.cBr hN.symm lam sg : ℤ) : ℝ) ^ 2 *
    (normFock lam (Formalism.MainNotions.PrimeDegreeVariant.xi ℂ hN.symm lam sg) (Formalism.MainNotions.PrimeDegreeVariant.xi ℂ hN.symm lam sg)).re
def ExactNorm : Prop :=
  ∀ (N n : ℕ) (hN : N = n + 1) (lam : DomWeight N) (sg : DomWeight n),
    Br.Interlace hN lam sg → Br.SameShift lam sg →
      (∀ a : ℂˣ, IsGreatest
        {r : ℝ | ∃ f ∈ delSq ℂ N lam,
          (normFock lam (sqAct ℂ N lam (Formalism.MainNotions.PrimeDegreeVariant.lastGL ℂ N a) f) (sqAct ℂ N lam (Formalism.MainNotions.PrimeDegreeVariant.lastGL ℂ N a) f)).re = 1 ∧
          r = (normFock sg (brOne ℂ hN lam sg f) (brOne ℂ hN lam sg f)).re}
        ((‖(a : ℂ)‖ ^ 2) ^ (-Br.nBr lam sg) * iotaNormSq hN lam sg)) ∧
      iotaNormSq hN lam sg ≤ Formalism.MainNotions.PrimeDegreeVariant.brBd hN.symm lam sg ^ 2 ∧
      (Br.d0 hN lam sg = 0 → iotaNormSq hN lam sg = 1)
def StatementSharp : Prop := Statement ∧ Transposed ∧ Tensor ∧ BaseChange ∧ ExactNorm
example : ∃ (lam : DomWeight 3) (sg : DomWeight 2),
    Br.Interlace (by rfl : 3 = 2 + 1) lam sg ∧ Br.SameShift lam sg ∧ Br.d0 (by rfl : 3 = 2 + 1) lam sg = 1 := by
  refine ⟨⟨![2, 0, -1], by decide⟩, ⟨![1, -1], by decide⟩, ?_, ?_, ?_⟩
  · unfold Br.Interlace; decide
  · unfold Br.SameShift; decide
  · decide
end GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance


