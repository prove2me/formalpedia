-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.GK.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:26:28.588247+00:00
-- url     : https://prove2.me/submissions/2b4ec280-7d56-4277-87d7-26d3259d6ac2

import Definitions.hex_9a.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsCg
import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Theorems.hex_da.hex_f5.Thm_Formalism_L2_FormalSeriesBounds_VS_EK_add
import Theorems.hex_bc.hex_94.Thm_Formalism_BaseCaseIdentities_HasWt_add
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_56.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_InL_add
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_e1.hex_8d.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_add
import Theorems.hex_94.hex_83.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_add
import Theorems.hex_85.hex_e3.Thm_Formalism_L2_FormalSeriesBounds_VS_GImg_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
variable (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o))
namespace Formalism.L2.FormalSeriesBounds.VS
namespace GK
theorem _root_.solution {κ κ' : WVO (IS I0) → C} (h : GK Y p κ) (h' : GK Y p κ') : GK Y p (κ + κ') := by
  have h2 : GImg V (AA Y p) (VP.addAt Y (EK Y p κ) (EK Y p κ')) := by
    first
      | exact GImg.add (Y := Y) (cc_AA Y p) h h'
      | exact GImg.add (Y := Y) h h'
      | exact GImg.add (cc_AA Y p) h h'
  rw [EK_add] at h2
  exact h2
end GK
end Formalism.L2.FormalSeriesBounds.VS
