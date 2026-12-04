-- Prove2me | Definitions.hex_0d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolynomialSmulCapelliEigenfunctionSum
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolynomialSmulCapelliEigenfunctionSum
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T14:04:13.209796+00:00
-- url     : https://prove2.me/theorems/0dbb5837-b2b9-56ad-a9cf-75146d61665b
-- title:
--   Polynomial Smul Capelli Eigenfunction Sum
-- statement:
--   Definitions and structural lemmas for Polynomial Smul Capelli Eigenfunction Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PolynomialSmulCapelliEigenfunctionSum.lean

import Mathlib
import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_66.hex_cd.Def_Formalism_HermitianCurvature_LetterProductDoubleDegreeCount
import Definitions.hex_b4.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliEigenSumLinearCombinationStatement
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_09.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConjEntrySmulCapelliEigenSum
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Finset
namespace GlobalTheory.EigenSumPoly
section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
def IsEigenSum (lam : Fin (2 * r + k + 1) → ℝ) (d : ℕ) (A : ℝ) (F : B.Mat k r → (Wq →L[ℂ] Wp)) : Prop :=
  ∃ (N₀ : ℕ) (Fi : Fin N₀ → B.Mat k r → (Wq →L[ℂ] Wp)) (ν : Fin N₀ → Fin (2 * r + k + 1) → ℤ),
    (∀ i s, |ν i s| ≤ ((d : ℕ) : ℤ)) ∧
    (∀ i, (B.CkOn ⊤ (B.GV k r) (Fi i) ∧ ∀ m : ℕ, B.InCC (A) m (Fi i))) ∧
    (∀ i, (∀ Y : ℝ, ∀ g ∈ B.GV k r, Q.CV k r (Y : ℂ) (Fi i) g =
      ((∏ s, (Y + lam s + (ν i s : ℝ)) : ℝ) : ℂ) • (Fi i) g)) ∧
    ∀ g ∈ B.GV k r, (F) g = ∑ i, Fi i g
def entryVar (g : B.Mat k r) :
    (Fin (2 * r + k + 1) × Fin (2 * r + k + 1)) ⊕ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1)) → ℂ :=
  Sum.elim (fun x => g x.1 x.2) (fun x => star (g x.1 x.2))
end
end GlobalTheory.EigenSumPoly


