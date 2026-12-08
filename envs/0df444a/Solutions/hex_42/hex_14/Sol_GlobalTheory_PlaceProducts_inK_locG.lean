-- Prove2me | solution 1 for GlobalTheory.PlaceProducts.inK_locG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:45:37.043466+00:00
-- url     : https://prove2.me/submissions/4952a1f4-d4b7-4559-8a8e-b47e25d5faa0

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_66.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPlaceStabilizerPartialProductsFiniteSet
import Theorems.hex_66.hex_4c.Thm_GlobalTheory_PlaceProducts_mt_locG
import Theorems.hex_1c.hex_6f.Thm_GlobalTheory_PlaceProducts_mem_grpAt
import Theorems.hex_5d.hex_db.Thm_GlobalTheory_PlaceProducts_pe_mul_of_mem
import Theorems.hex_7a.hex_6b.Thm_GlobalTheory_PlaceProducts_pe_mul_mem
import Theorems.hex_48.hex_54.Thm_GlobalTheory_PlaceProducts_idAt_mono
import Theorems.hex_dd.hex_89.Thm_GlobalTheory_PlaceProducts_latV_iff
import Theorems.hex_cd.hex_a4.Thm_GlobalTheory_PlaceProducts_mulVec_loc
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.PlaceProducts
open Classical Matrix
set_option synthInstance.maxHeartbeats 400000
variable {D : D7}
namespace GlobalTheory.PlaceProducts
theorem _root_.solution (S : HSp D) (L : Lat S) {P : Pl D → Prop} {κ : GA D S} (hκ : InK S L P κ) {v : Pl D} (hv : P v) :
    InK S L (· = v) (locG S (pe_idem v) (cA_pe v) κ) := by
  refine ⟨mem_grpAt.2 fun i j => ?_, fun z hz => ?_⟩
  · rw [mt_locG, locM_apply]
    have : pe D v * mt S κ i j + (1 - pe D v) * (1 : Matrix (Fin S.rank) (Fin S.rank) (AE D)) i j -
        (1 : Matrix (Fin S.rank) (Fin S.rank) (AE D)) i j =
        pe D v * (mt S κ i j - (1 : Matrix (Fin S.rank) (Fin S.rank) (AE D)) i j) := by ring
    rw [this]; exact pe_mul_mem v _
  · rw [mt_locG, mulVec_loc _ hz]
    have he : pe D v • z = z := funext fun i => pe_mul_of_mem (hz i)
    have hz' : ∀ i, (mt S κ *ᵥ z) i ∈ idAt D (· = v) := fun i => by
      rw [← he, Matrix.mulVec_smul]; exact pe_mul_mem v _
    rw [← latV_iff S L hv hz, ← latV_iff S L hv hz']
    exact hκ.2 z fun i => idAt_mono hv (hz i)
end GlobalTheory.PlaceProducts
