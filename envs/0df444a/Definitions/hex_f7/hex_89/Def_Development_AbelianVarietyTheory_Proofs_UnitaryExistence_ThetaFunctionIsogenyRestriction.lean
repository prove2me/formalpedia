-- Prove2me | Definitions.hex_f7.hex_89.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaFunctionIsogenyRestriction
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaFunctionIsogenyRestriction
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-25T16:13:43.626318+00:00
-- url     : https://prove2.me/theorems/f7892909-7c71-4abe-a3c2-8c43d167d1e7
-- title:
--   Theta Function Isogeny Restriction
-- statement:
--   Definitions and structural lemmas for Theta Function Isogeny Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ThetaFunctionIsogenyRestriction.lean

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_49.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTranslateJetNeZero
import Definitions.hex_6a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_CoeffEqZeroOfOrthonormal
import Definitions.hex_f7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsImEqLattice
import Definitions.hex_de.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableFderivApply
import Definitions.hex_96.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ImFormApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix ReciprocityTheory.ChartRestriction.G.I2
open scoped ComplexOrder
namespace GlobalTheory.ThetaTranslJet
noncomputable def pairing {σ : Type} [Fintype σ] (P : MvPolynomial σ ℂ) :
    MvPowerSeries σ ℂ →ₗ[ℂ] ℂ :=
  ∑ m ∈ P.support, (P.coeff m * ((∏ i, (m i).factorial : ℕ) : ℂ)) • MvPowerSeries.coeff m
variable {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ}
end GlobalTheory.ThetaTranslJet


