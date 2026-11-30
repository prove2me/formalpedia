-- Prove2me | solution 1 for Formalism.L2.Th1.B.Fs.emb_atS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T22:22:13.013898+00:00
-- url     : https://prove2.me/submissions/de3f197f-24c3-46c3-b94a-a9fbf822c483

import Mathlib
import Definitions.hex_59.hex_19.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalA
import Definitions.hex_33.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementD
import Definitions.hex_2d.hex_03.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_RealAdelicInertTransportTypeFormsEqAlt
import Theorems.hex_b1.hex_f8.Thm_Formalism_L2_Th1_B_Fs_embed_pair_X_zero
import Theorems.hex_1e.hex_27.Thm_Formalism_L2_Th1_B_Fs_embed_pair_X_one
import Theorems.hex_f6.hex_35.Thm_Formalism_L2_Th1_B_Fs_emb_psubst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Fs
open Formalism.InvariantFactorPaths.G7 (at1)
variable {K : Type} [Field K] [CharZero K]
local notation "A3" => MvPowerSeries (Fin 3) K
namespace Formalism.L2.Th1.B.Fs
theorem _root_.solution (j k : Fin 3) (f : PowerSeries K) :
    emb j k (atS f) = PowerSeries.subst (MvPowerSeries.X j + MvPowerSeries.X k : A3) f := by
  rw [atS, emb_psubst j k f (by simp), map_add, embed_pair_X_zero, embed_pair_X_one]
end Formalism.L2.Th1.B.Fs
