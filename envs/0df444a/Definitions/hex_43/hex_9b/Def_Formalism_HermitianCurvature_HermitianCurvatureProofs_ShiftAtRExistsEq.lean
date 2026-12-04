-- Prove2me | Definitions.hex_43.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftAtRExistsEq
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftAtRExistsEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:05:22.11114+00:00
-- url     : https://prove2.me/theorems/439b73d3-5688-5674-8b91-47106f7ab7aa
-- title:
--   Shift At RExists Eq
-- statement:
--   Definitions and structural lemmas for Shift At RExists Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ShiftAtRExistsEq.lean

import Definitions.hex_f0.hex_56.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CellIdentityShifted
import Theorems.hex_93.hex_d9.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_lower
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBPEq
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TBB Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def uPlus (u : ℕ → ℝ) (l n₀ : ℕ) : ℕ → ℝ := fun i => if i = l + 1 then u i + n₀ else u i
def uMinus (u : ℕ → ℝ) (l n₀ : ℕ) : ℕ → ℝ := fun i => if i = l then u i - n₀ else u i
structure WigData (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) {Wq : Type} [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (π' : B.Mat k r → (Wq →L[ℂ] Wq)) (u : ℕ → ℝ) (l n₀ : ℕ)
    (b : ℝ) where
  Wqp : Type
  Wqm : Type
  [iNp : NormedAddCommGroup Wqp]
  [iIp : InnerProductSpace ℂ Wqp]
  [iFp : FiniteDimensional ℂ Wqp]
  [iNm : NormedAddCommGroup Wqm]
  [iIm : InnerProductSpace ℂ Wqm]
  [iFm : FiniteDimensional ℂ Wqm]
  πp : B.Mat k r → (Wqp →L[ℂ] Wqp)
  πm : B.Mat k r → (Wqm →L[ℂ] Wqm)
  Ap : B.Mat k r → (Wqp →L[ℂ] Wq)
  Am : B.Mat k r → (Wqm →L[ℂ] Wq)
  typeP : Q.IsType k r z' πp (uPlus u l n₀)
  typeM : Q.IsType k r z' πm (uMinus u l n₀)
  polyP : PolyOp (n₀ * (r + 1)) Ap
  polyM : PolyOp (n₀ * (r + 1)) Am
  equivP : WigEquiv z z' π' πp Ap
  equivM : WigEquiv z z' π' πm Am
  upperP : WigUpper z z' n₀ Ap
  upperM : WigUpper z z' n₀ Am
  lower : WigLower z z' b n₀ Ap Am
attribute [instance] WigData.iNp WigData.iIp WigData.iFp WigData.iNm WigData.iIm WigData.iFm
def WigExists : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (Wq : Type) [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
    [FiniteDimensional ℂ Wq] (π' : B.Mat k r → (Wq →L[ℂ] Wq)) (u : ℕ → ℝ) (l n₀ : ℕ) (b : ℝ),
    inWb k r z → inWb k r z' → 0 < Tz k r z → 0 < Tz k r z' → Q.IsType k r z' π' u →
    (∀ i ∈ Finset.Ico 1 k, u (i + 1) + 1 ≤ u i) →
    1 ≤ l → l < k → (2 * n₀ + 1 : ℝ) ≤ u l - u (l + 1) → 3 ≤ b → (∀ i ∈ Finset.Icc 1 k, |u i| ≤ b) →
    Nonempty (WigData k r z z' π' u l n₀ b)
def PlaceSwapExists : Prop :=
  ∀ (P : M.Par) (Wp Wq Wq' : Type)
    [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
    [NormedAddCommGroup Wq'] [InnerProductSpace ℂ Wq'] [FiniteDimensional ℂ Wq']
    (p : KB.Pl P Wp Wq) (u'' : ℕ → ℝ) (π'' : B.Mat P.k P.r → (Wq' →L[ℂ] Wq')) (l0 : ℕ),
    Q.IsType P.k P.r p.T.base.z' π'' u'' → (shP P P.u u'').OK → 1 ≤ l0 → l0 ≤ P.k →
    ∃ q : KB.Pl (shP P P.u u'') Wp Wq', SwapTie p q ∧ q.T.base.π' = π'' ∧ q.l0 = l0
end
end Formalism.FourierDecayAlt.P.CutBPEq


