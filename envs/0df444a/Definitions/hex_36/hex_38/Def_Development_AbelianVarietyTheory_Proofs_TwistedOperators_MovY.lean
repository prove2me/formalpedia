-- Prove2me | Definitions.hex_36.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovY
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovY
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T05:12:56.506393+00:00
-- url     : https://prove2.me/theorems/3638f525-a0ec-5d3b-adcd-fffead164590
-- title:
--   Mov Y
-- statement:
--   Definitions and structural lemmas for Mov Y, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MovY.lean

import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowKFix
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc)
def movY (j : ℕ) (hj : j + 1 + 1 < D.R.m) (k : GA D (G.V (.grid D.R.m (j + 1))))
    (y : ∀ i : Fin D.R.m, Mx D (G.V (.grid D.R.m (i + 1))).rank (G.V (.grid D.R.m i)).rank) :
    ∀ i : Fin D.R.m, Mx D (G.V (.grid D.R.m (i + 1))).rank (G.V (.grid D.R.m i)).rank :=
  Function.update (Function.update y ⟨j, by omega⟩
      (actO (G.V (.grid D.R.m j)) (G.V (.grid D.R.m (j + 1))) 1 k⁻¹ (y ⟨j, by omega⟩)))
    ⟨j + 1, by omega⟩ (actO (G.V (.grid D.R.m (j + 1))) (G.V (.grid D.R.m (j + 1 + 1))) k⁻¹ 1 (y ⟨j + 1, by omega⟩))
end GlobalTheory.RowKFix
end


