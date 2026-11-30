-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.bcSplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:23:12.631532+00:00
-- url     : https://prove2.me/submissions/a9f357ef-3d54-4612-a55e-a285cfbd5c29

import Definitions.hex_53.hex_e4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_ChainFromPrimitiveData
import Definitions.hex_ae.hex_66.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_RingObjectsExist
import Definitions.hex_e2.hex_9c.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DeltaRing
import Definitions.hex_df.hex_b4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DensityPointOfCornerSimple
import Definitions.hex_9e.hex_d8.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_Density
import Definitions.hex_5d.hex_1d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_CornerSimple
import Definitions.hex_eb.hex_8c.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_MemCcIdealIffForall
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_6c.hex_5d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_AbsIrrOfSpan
import Theorems.hex_34.hex_2a.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_blockPoly_factor
import Theorems.hex_42.hex_9d.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_idem_factor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
theorem _root_.solution : StatBcSplit := by
  intro K _ d _ _ e a t he hea hae hrk
  obtain ⟨S, _, _, U, W, hUW, hWU⟩ := idem_factor e he
  have hcard : Fintype.card S = t := by
    rw [← hrk, ← hUW]
    apply le_antisymm
    · calc Fintype.card S = (1 : Matrix S S K).rank := (Matrix.rank_one).symm
        _ = (W * (U * W) * U).rank := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hWU, Matrix.mul_one, hWU]
        _ ≤ (U * W).rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width U)
  have ha : a = U * (W * a * U) * W := by
    calc a = e * a * e := by rw [hea, hae]
      _ = _ := by rw [← hUW]; simp only [Matrix.mul_assoc]
  have hpoly : blockPoly e a = (W * a * U).charpoly := by
    conv_lhs => rw [ha, ← hUW]
    exact blockPoly_factor U W hWU _
  have hmon : (blockPoly e a).Monic := hpoly ▸ Matrix.charpoly_monic _
  have hdeg : (blockPoly e a).natDegree = t := by
    rw [hpoly, Matrix.charpoly_natDegree_eq_dim, hcard]
  refine ⟨hmon, hdeg, fun hsep hspl => ?_⟩
  set Q := blockPoly e a with hQ
  have hnd : Q.roots.Nodup := Polynomial.nodup_roots hsep
  have hc : Q.roots.toFinset.card = t := by
    rw [Multiset.toFinset_card_of_nodup hnd, ← hspl.natDegree_eq_card_roots, hdeg]
  let en := Q.roots.toFinset.equivFinOfCardEq hc
  refine ⟨fun i => (en.symm i).1, fun i j hij => en.symm.injective (Subtype.ext hij), ?_⟩
  rw [Equiv.prod_comp en.symm (fun z : Q.roots.toFinset => Polynomial.X - Polynomial.C z.1),
    Finset.prod_coe_sort Q.roots.toFinset (fun z => Polynomial.X - Polynomial.C z)]
  conv_lhs => rw [hspl.eq_prod_roots_of_monic hmon]
  rw [Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
end Formalism.RepresentationBoundsCohomology.ringDataObjects
