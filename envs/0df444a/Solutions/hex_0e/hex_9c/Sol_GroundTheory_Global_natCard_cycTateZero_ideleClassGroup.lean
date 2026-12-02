-- Prove2me | solution 1 for GroundTheory.Global.natCard_cycTateZero_ideleClassGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:17:06.479433+00:00
-- url     : https://prove2.me/submissions/e6bf6d31-a092-4100-9c2b-6bef640a23b3

import Mathlib
import Definitions.hex_b5.hex_6a.Def_GroundTheory_GlobalFields_FirstInequality_HerbrandClass
import Definitions.hex_f3.hex_f9.Def_GroundTheory_GlobalFields_FirstInequalityStatement
import Definitions.hex_5a.hex_21.Def_GroundTheory_GlobalFields_FirstInequality
import Theorems.hex_9d.hex_74.Thm_GroundTheory_Global_ideleClassToCycTateZero_surjective
import Theorems.hex_fd.hex_e2.Thm_GroundTheory_Global_ker_ideleClassToCycTateZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField GroundTheory.GroupCoh Module
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (σ : Gal(L/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    Nat.card (CycTateZero (Representation.ofMulDistribMulAction Gal(L/K) (IdeleClassGroup L)) σ) =
      (ideleClassNorm K L).range.index := by
  rw [← Subgroup.index_toAddSubgroup, ← ker_ideleClassToCycTateZero σ, AddSubgroup.index]
  exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _
    (ideleClassToCycTateZero_surjective σ hσ)).toEquiv).symm
end GroundTheory.Global
