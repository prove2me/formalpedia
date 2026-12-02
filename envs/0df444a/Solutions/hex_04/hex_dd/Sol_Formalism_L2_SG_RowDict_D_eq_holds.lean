-- Prove2me | solution 1 for Formalism.L2.SG.RowDict.D_eq_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:40:11.551025+00:00
-- url     : https://prove2.me/submissions/695c337a-06de-406d-bf41-25a6fe1488b8

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_ae.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DstarEq
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Theorems.hex_b1.hex_68.Thm_Formalism_L2_SG_RowDict_D_eq_of
import Theorems.hex_e8.hex_1b.Thm_Formalism_L2_SG_Closed_RowsBij_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RowDict
open Formalism.L2.SG.ProjRows
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.RowDict
theorem _root_.solution (ι : D.s.HH ≃ₗᵢ[ℂ] HHX X)
    (hU : ∀ v, IsURepOn (UJset (X.B.I.ε v)) (X.B.σ v)) (hIrr : ∀ v, IsIrredOn (UJset (X.B.I.ε v)) (X.B.σ v))
    (hF : ∀ v, IsFdeg (Formalism.REAL.muG (X.B.I.ε v)) (X.B.σ v) (fdegOf (Formalism.REAL.muG (X.B.I.ε v)) (X.B.σ v) (X.B.w v)))
    (hw : ∀ v, ‖X.B.w v‖ = 1)
    (hint : ∀ v, Integrable (phLoc (ε := X.B.I.ε v) (X.B.σ v) (X.B.w v)
      (fdegOf (Formalism.REAL.muG (X.B.I.ε v)) (X.B.σ v) (X.B.w v))) (Formalism.REAL.muG (X.B.I.ε v))) :
    X.B.D = D.what₂.Dall :=
  D_eq_of X Formalism.L2.SG.Closed.RowsBij_holds ι hU hIrr hF hw hint
end Formalism.L2.SG.RowDict
