-- Prove2me | solution 1 for Formalism.L2.PT.hasLabelO_greenO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:37:37.429156+00:00
-- url     : https://prove2.me/submissions/e1c72438-955f-4f9c-92f3-f1e9d5646031

import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
import Definitions.hex_33.hex_9b.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_IntertwiningIsomorphisms_IsoIffIntertwiningHolds
import Definitions.hex_1c.hex_57.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_PendTie
import Theorems.hex_8c.hex_15.Thm_Formalism_L2_PT_labO_greenO
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_5b.hex_ac.Thm_ReciprocityTheory_Ty_Fin_CuspIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial CategoryTheory
open Formalism Formalism.L2 Formalism.L2.PT
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT Formalism.IrreducibleCountingLemmas.TYPES
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
namespace Formalism.L2.PT
theorem _root_.solution (cv : LabelConv K) (hC : CuspParam K cv) {ι : Type} [Fintype ι] [DecidableEq ι]
    {τ : FDRep ℂ (GL ι K)} {f : K[X]} (h : HasLabel cv τ f) : HasLabelO (greenO cv hC) τ f := by
  obtain ⟨s, b, lam, P, hb, hl, hcons, rfl⟩ := h
  refine ⟨s, b, lam, hb, fun c => ⟨(hl c).1, (hl c).2.1⟩, hcons, Finset.prod_congr rfl fun c _ => ?_⟩
  obtain ⟨i, hi⟩ := hb c
  exact (labO_greenO cv hC (hl c).1 (hl c).2.1 (hl c).2.2 (Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩)).symm
end Formalism.L2.PT
