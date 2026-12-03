-- Prove2me | solution 1 for Formalism.L2.Col.DecoPts.card_nb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:31:33.571864+00:00
-- url     : https://prove2.me/submissions/42dcd2ba-a568-4f79-b419-bfd83886c019

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Theorems.hex_c6.hex_66.Thm_Formalism_L2_Col_DecoSet_card_heckeSet
import Theorems.hex_0b.hex_76.Thm_Formalism_L2_Col_DecoSet_heckeSet_finite
import Theorems.hex_cf.hex_ae.Thm_Formalism_L2_Col_SplitOff_conjP_ne
import Theorems.hex_f5.hex_eb.Thm_Formalism_L2_Col_SplitOff_ne_of_mem
import Theorems.hex_11.hex_b0.Thm_Formalism_L2_Col_conjIdeal_ne_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
namespace Formalism.L2.Col
namespace DecoPts
theorem _root_.solution (c : DecoPts S E n ST SG) {S0 : Set (HeightOneSpectrum (𝓞 E))} (P : LevOff ST SG S0)
    (i : ℕ) (d : S.D) : (c.nb P.1.asIdeal i d).card = gaussBin (SplitOff.q P) n i := by
  have hfin := DecoSet.heckeSet_finite P.1.ne_bot (conjIdeal_ne_bot P.1.ne_bot) i (c.pts d)
  unfold DecoPts.nb DecoSet.heckeNb
  rw [Finset.card_map, dif_pos hfin, ← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq]
  exact DecoSet.card_heckeSet (c.pts d) P.1 (SplitOff.conjP_ne P)
    (fun Q => SplitOff.ne_of_mem P (Or.inl (Or.inr Q.2))) (fun w => SplitOff.ne_of_mem P (Or.inr w.2)) i
end DecoPts
end Formalism.L2.Col
