-- Prove2me | Definitions.hex_82.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MeasurableBetGm
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MeasurableBetGm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T05:44:45.498643+00:00
-- url     : https://prove2.me/theorems/82b83f3d-2a83-4de9-b7ae-85a4bce1b822
-- title:
--   Measurable Bet Gm
-- statement:
--   Definitions and structural lemmas for Measurable Bet Gm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MeasurableBetGm.lean

import Definitions.hex_7d.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_CutFold
import Definitions.hex_80.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivB
import Definitions.hex_e2.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSInt
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
variable {k r : ℕ}
def sP (p : Mt k r × Mt k r) : Mat k r := Matrix.of p.2 * Matrix.of p.1
def Fm (p : Mt k r × Mt k r) (x : Mt k r) : Mt k r := lmulM (sP p)⁻¹ x
def Gm (p : Mt k r × Mt k r) (x : Mt k r) : Mt k r := lmulM (sP p) x
def bet (x : Mt k r) : ℝ := gN (Matrix.of x : Mat k r) ^ (-AB k r)
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
def orbN (D : RealPlaceData k r Wp Wp) (x : Mt k r) : ℝ := ∫ p, bet (Gm p x) ∂(D.μW.prod D.μN)
end ReciprocityTheory.ChartRestriction.DS.Mult1.Fold


