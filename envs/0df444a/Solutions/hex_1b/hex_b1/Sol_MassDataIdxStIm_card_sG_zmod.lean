-- Prove2me | solution 1 for MassDataIdxStIm.card_sG_zmod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:36:56.479486+00:00
-- url     : https://prove2.me/submissions/b31c15ad-0133-499c-806d-a238d22b25c2

import Definitions.hex_75.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_Block31OfBlocks
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_14.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CardNuGZmod
import Theorems.hex_f8.hex_f7.Thm_MassDataIdxStIm_card_sG
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxStIm
open Matrix
open Formalism.DoubleCosetMeasures (IsUpUni upUniG)
open Formalism.FourierDecayAlt.S3 Formalism.L2.SG.TypedSets
variable {A : Type} [CommRing A] {r k : ℕ}
namespace MassDataIdxStIm
theorem _root_.solution (g : ℕ) [Fact g.Prime] (r k : ℕ) :
    Nat.card (sG (ZMod g) r k) = glkC k g * nnC r k g := by
  haveI : NeZero g := ⟨(Fact.out : g.Prime).ne_zero⟩
  exact card_sG (ZMod g) r k
end MassDataIdxStIm
