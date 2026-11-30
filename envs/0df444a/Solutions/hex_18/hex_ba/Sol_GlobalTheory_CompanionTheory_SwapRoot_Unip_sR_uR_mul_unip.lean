-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwapRoot.Unip.sR_uR_mul_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:06:04.174121+00:00
-- url     : https://prove2.me/submissions/eb82968d-02f6-407f-9bba-476ece7fd4d7

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_55.hex_dc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UnitaryRootEmbedding
import Definitions.hex_9f.hex_75.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UpperTriangular
import Definitions.hex_0c.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionRootUnipotentShift
import Theorems.hex_d5.hex_f2.Thm_UpperTheory_Reformulated_B_AntidiagonalWeylElement_sR_uR_mul_unip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot GlobalTheory.CompanionTheory.SwapRoot.Unip
variable {L : Type} [Field L] {n : ℕ}
namespace GlobalTheory.CompanionTheory.SwapRoot.Unip
theorem _root_.solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (σ : L →+* L) (n : ℕ) (hσ : ∀ x, σ (σ x) = x) (a : ℕ) (h : 2 * (a + 2) ≤ n) (v : GU σ n), IsUnipU v →
    ∃ y : L, ∀ x : L, ∃ b : GU σ n, IsUnipU b ∧
      sR σ hσ a h * uR σ hσ a h x * v = b * (sR σ hσ a h * uR σ hσ a h (x + y)) :=
  _root_.UpperTheory.Reformulated.B.AntidiagonalWeylElement.sR_uR_mul_unip
end GlobalTheory.CompanionTheory.SwapRoot.Unip
