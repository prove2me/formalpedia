-- Prove2me | Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T23:51:01.787647+00:00
-- url     : https://prove2.me/theorems/ddc97b9a-d4c6-430a-89d5-9ceca9d0e35b
-- title:
--   Exists Unit Conjugate Norm Two Power Two Adic
-- statement:
--   Definitions and structural lemmas for Exists Unit Conjugate Norm Two Power Two Adic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExistsUnitConjugateNormTwoPowerTwoAdic.lean

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Filter Topology
namespace GlobalTheory.ThLoc.GoodTwo
open PI.GoodTwo
section
open Formalism.L2.Th1.CM (HasCMBy omegaK jInv)
open Formalism.L2.Th1.F (scalePair)
def RootCubic : Prop :=
  ∀ j r : ℂ_[2], ‖j‖ ≤ 1 → (r + 16) ^ 3 = j * r → ‖r‖ ≤ 1
def UnitOfRoot : Prop :=
  ∀ j r : ℂ_[2], ‖r‖ = 1 → (r + 16) ^ 3 = j * r → ‖j‖ = 1
def UnitChoice : Prop :=
  ∀ d : ℕ, d % 8 = 7 → ∀ (h : ℕ) (x y : ℤ), 0 < h → Odd y →
    x ^ 2 + x * y + (((d + 1) / 4 : ℕ) : ℤ) * y ^ 2 = 2 ^ h → ∀ ι : ℂ ≃+* ℂ_[2],
    ∃ π : ℂ, (π = x + y * omegaK d ∨ π = x + y * conj (omegaK d)) ∧ ‖ι π‖ = 1
def DeuringScale : Prop :=
  ∀ (L : PeriodPair) (ι : ℂ ≃+* ℂ_[2]) (W : WeierstrassCurve ℂ_[2]), W.Δ ≠ 0 →
    W.c₄ ^ 3 = ι (jInv L) * W.Δ →
    ∃ (c : ℂ) (hc : c ≠ 0), W.c₄ / 12 = ι (scalePair L c hc).g₂ ∧ W.c₆ / 216 = ι (scalePair L c hc).g₃
end
namespace HalfW
open Formalism.L2.Th1.CM (HasCMBy omegaK jInv)
open Formalism.L2.Th1.F (scalePair)
end HalfW
section
open Formalism.L2.Th1.CM (HasCMBy omegaK jInv)
open Formalism.L2.Th1.F (scalePair)
end
section
end
section
end
section
open Formalism.L2.Th1.CM (HasCMBy omegaK jInv)
open Formalism.L2.Th1.F (scalePair)
end
section
end
section
namespace IsogenyReduction
end IsogenyReduction
open IsogenyReduction
end
section
open Formalism.L2.Th1.CM (omegaK)
end
section
end
section
end
section
end
section
end
end GlobalTheory.ThLoc.GoodTwo


