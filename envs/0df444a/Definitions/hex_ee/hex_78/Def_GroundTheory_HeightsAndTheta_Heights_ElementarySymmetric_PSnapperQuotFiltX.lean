-- Prove2me | Definitions.hex_ee.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSnapperQuotFiltX
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSnapperQuotFiltX
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T12:33:22.416202+00:00
-- url     : https://prove2.me/theorems/ee789449-c4c1-5d9f-9ad1-52f67eae9d17
-- title:
--   PSnapper Quot Filt X
-- statement:
--   Definitions and structural lemmas for PSnapper Quot Filt X, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PSnapperQuotFiltX.lean

import Mathlib
import Definitions.hex_33.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_HomogeneousComponentMulForm
import Definitions.hex_0e.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepTwoFilt
import Definitions.hex_a5.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationExists
import Definitions.hex_72.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PExtension
import Definitions.hex_94.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepTwoPiece
import Definitions.hex_35.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PIdealTwistFamily
import Theorems.hex_af.hex_64.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_gBar_bijective_ebe17ed8c09f
import Theorems.hex_18.hex_41.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_gBar_comm_97ac83e727d0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
namespace SnapperQuotFilt
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
  {E : Type v} [AddCommGroup E] [Module Ω E] [Module S E] [IsScalarTower S Ω E]
def pieceIso (N₀ N₁ : FinGradedSub (S := S) (x := x) E) {g : E} {e : ℤ} {pp : Ideal (Poly S N)}
    (Q : LineBundle S x) (c : ℤ) (hpp : pp.IsPrime) (hg : g ∈ N₁.piece e)
    (hN : ∀ c, N₁.piece c = N₀.piece c ⊔ Submodule.span S
      {z | ∃ (f : Poly S N) (d : ℕ), f.IsHomogeneous d ∧ e + d = c ∧ z = aeval x f • g})
    (hiff : ∀ (f : Poly S N) (d : ℕ), f.IsHomogeneous d → (f ∈ pp ↔ aeval x f • g ∈ N₀.piece (e + d))) :
    QuotIso ((N₁.tildeSys 0).twist (Q.twist (twistSys S x c))) ((N₀.tildeSys 0).twist (Q.twist (twistSys S x c)))
      (Q.twist (twistSys S x (c - e))) ((Q.twist (twistSys S x (c - e))).twist (idealSys x pp)) where
  equiv I := (LinearEquiv.ofBijective (StepTwo.Piece.gBar N₀ N₁ Q c hg hiff I)
    (StepTwo.Piece.gBar_bijective N₀ N₁ Q c hpp hg hN hiff I)).symm
  comm I J h y := by
    apply (LinearEquiv.ofBijective _ (StepTwo.Piece.gBar_bijective N₀ N₁ Q c hpp hg hN hiff J)).injective
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.ofBijective_apply, StepTwo.Piece.gBar_comm]
    congr 1
    exact ((LinearEquiv.ofBijective _ (StepTwo.Piece.gBar_bijective N₀ N₁ Q c hpp hg hN hiff I)).apply_symm_apply
      y).symm
end SnapperQuotFilt
end
end GroundTheory.Heights₂.Heights.Kleiman


