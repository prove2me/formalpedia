-- Prove2me | Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionRankZeroExtRestriction
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionRankZeroExtRestriction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T09:39:04.99467+00:00
-- url     : https://prove2.me/theorems/221df140-ae4b-5f44-bf95-f194b478ea62
-- title:
--   Witt Decomposition Rank Zero Ext Restriction
-- statement:
--   Definitions and structural lemmas for Witt Decomposition Rank Zero Ext Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WittDecompositionRankZeroExtRestriction.lean

import Mathlib
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmallQ
import Definitions.hex_e9.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawThetaIdentity
import Definitions.hex_eb.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HyperbolicZeroEmbeddingId
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutes
import Definitions.hex_f2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepRankZeroWittEmbeddingValueAtZero
import Definitions.hex_8a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDatumIsTwoVariableThetaFunction
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing MeasureTheory GlobalTheory.FinPl.VLast
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FinPl.VLast.KernPf
variable {D : D7}
def wittCoreRestrictionHom {S S₀ : HSp D} {ρ : ℕ} (e : HypDec S S₀ ρ) (T : HSp D) : WO S T →+ WO S₀ T where
  toFun w := w ⬝ e.j0
  map_zero' := Matrix.zero_mul _
  map_add' _ _ := Matrix.add_mul _ _ _
end GlobalTheory.FinPl.VLast.KernPf
namespace GlobalTheory.FinPl.VLast.KernPf
end GlobalTheory.FinPl.VLast.KernPf


