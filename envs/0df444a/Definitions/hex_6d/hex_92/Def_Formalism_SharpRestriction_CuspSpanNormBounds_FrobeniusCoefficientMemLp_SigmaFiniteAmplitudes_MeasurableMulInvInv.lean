-- Prove2me | Definitions.hex_6d.hex_92.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_MeasurableMulInvInv
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_MeasurableMulInvInv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-30T16:44:03.345259+00:00
-- url     : https://prove2.me/theorems/6d92c778-1c09-5c66-95c9-2c368fcc7da5
-- title:
--   Measurable Mul Inv Inv
-- statement:
--   Definitions and structural lemmas for Measurable Mul Inv Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/MeasurableMulInvInv.lean

import Definitions.hex_ec.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_NormPsiOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
namespace Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
attribute [local instance] Formalism.FourierDecayAlt.P.B7.properFD
section Ext
variable {H Wp : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp]
def cM (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)) (v w0 : H) : Mt k r → ℂ :=
  {g : Mt k r | Matrix.of g ∈ UH (Hpk k r)}.indicator fun g => ⟪v, σ (Matrix.of g) w0⟫_ℂ
def piV (z : Fin (2 * r + k + 1) → ℂ)
    (π : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (Wp →L[ℂ] Wp)) (ξ : Wp) : Mt k r → Wp :=
  {h : Mt k r | Matrix.of h ∈ UWset k r z}.indicator fun h => π (Matrix.of h) ξ
def aM (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ)
    (π : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (Wp →L[ℂ] Wp))
    (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)) (w0 v : H) (ξ : Wp)
    (t : Mt k r) (p1 : Mt k r × Mt k r) : Wp :=
  (psi k r z c (Matrix.of p1.2) *
      cM σ v w0 (Formalism.FourierDecayAlt.P.B7.mulM (Formalism.FourierDecayAlt.P.B7.mulM (Formalism.FourierDecayAlt.P.B7.invM p1.1) (Formalism.FourierDecayAlt.P.B7.invM p1.2)) t)) •
    piV z π ξ p1.1
end Ext
def PsiM (L : LocBessel k r) (w0 v v' : L.Hs) (ξ : L.Wp) (ξ' : L.Wq)
    (γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (q : PairSp k r × Mt k r) : L.Wq →L[ℂ] L.Wp :=
  (innerSL ℂ (aM L.z' L.c L.π' L.σ w0 v' ξ' q.2 q.1.2)).smulRight
    (aM L.z L.c L.π L.σ w0 v ξ (Formalism.FourierDecayAlt.P.B7.mulM (γ : Mt k r) q.2) q.1.1)
end Formalism.MainNotions.S.Pv.AmpDDPf


