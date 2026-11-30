-- Prove2me | Definitions.hex_c9.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDeterminantPowDepthBasisChangeInvaria
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDeterminantPowDepthBasisChangeInvaria
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:51:21.12187+00:00
-- url     : https://prove2.me/theorems/c90bc8c8-6021-5e1a-9a6b-162d36fa187b
-- title:
--   Formal Group Determinant Pow Depth Basis Change Invaria
-- statement:
--   Definitions and structural lemmas for Formal Group Determinant Pow Depth Basis Change Invaria, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupDeterminantPowDepthBasisChangeInvaria.lean

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_0a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubst
import Definitions.hex_ec.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartIndependentClosedField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
namespace GlobalTheory.DetDepthBasis
open MvPowerSeries ReciprocityTheory.PGsh GlobalTheory.FGDepth
noncomputable section
variable {C : Type} [Field C]
def kerMat {i : ℕ} (g : Matrix (Fin i) (Fin i) C) (s t : Σ _ : Fin i, Fin i) : C :=
  if s.1 = t.1 then g t.2 s.2 else 0
def linP {i : ℕ} (g : Matrix (Fin i) (Fin i) C) (s : Σ _ : Fin i, Fin i) :
    MvPolynomial (Σ _ : Fin i, Fin i) C :=
  ∑ t, MvPolynomial.C (kerMat g s t) * MvPolynomial.X t
end
end GlobalTheory.DetDepthBasis
namespace GlobalTheory.DetDepthBasis
open MvPowerSeries ReciprocityTheory.PGsh GlobalTheory.FGDepth
noncomputable section
variable {C : Type} [Field C]
end
end GlobalTheory.DetDepthBasis
namespace GlobalTheory.DetDepthBasis
open MvPowerSeries ReciprocityTheory.PGsh GlobalTheory.FGDepth
noncomputable section
variable {C : Type} [Field C]
end
end GlobalTheory.DetDepthBasis


