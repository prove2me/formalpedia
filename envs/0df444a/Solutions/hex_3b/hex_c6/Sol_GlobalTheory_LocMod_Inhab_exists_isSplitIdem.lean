-- Prove2me | solution 1 for GlobalTheory.LocMod.Inhab.exists_isSplitIdem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:03:03.154748+00:00
-- url     : https://prove2.me/submissions/425cdc0a-a69c-40f9-8039-99321e84873a

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Definitions.hex_fb.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPlaceOverTwo
import Theorems.hex_b0.hex_27.Thm_GlobalTheory_LocMod_Inhab_exists_place_over_two
import Theorems.hex_e0.hex_6b.Thm_GlobalTheory_IdemModTwo_isSplitIdem_iff
import Theorems.hex_48.hex_e1.Thm_GlobalTheory_SplitIdem_exists_split_idempotent
import Theorems.hex_06.hex_22.Thm_GlobalTheory_WeilTieCompare_isSplitIdem_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
noncomputable section
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.Inhab
namespace GlobalTheory.LocMod.Inhab
theorem _root_.solution : ∀ D : D7, ∃ e : Formalism.L2.Theta.AE D, IsSplitIdem D e := by
  intro D
  obtain ⟨v, hv⟩ := exists_place_over_two D.host.F
  obtain ⟨e, he1, he2, he3, -⟩ := GlobalTheory.SplitIdem.exists_split_idempotent D v hv
  exact ⟨e, (GlobalTheory.IdemModTwo.isSplitIdem_iff e).2 ⟨v, he1, he2, he3⟩⟩
end GlobalTheory.LocMod.Inhab
