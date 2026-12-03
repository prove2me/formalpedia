-- Prove2me | solution 1 for GlobalTheory.LevSplit.mem_lev_of_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:56:02.938592+00:00
-- url     : https://prove2.me/submissions/d0c753a5-6622-4d61-90f2-e8533b678a7d

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Theorems.hex_3e.hex_4f.Thm_Formalism_L2_DIV_mem_lev
import Theorems.hex_dc.hex_b5.Thm_Formalism_L2_DIV_mem_parLev
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevSplit
open Formalism.IndefR.Lev Formalism.L2.DIV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.LevSplit
theorem _root_.solution [StarRing E] {LL : Type} [CommRing LL] (hc : CMData F E) (J : Matrix (Fin n) (Fin n) E)
    (β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (L : LevDat E LL n)
    (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (hU : x ∈ UA hc J) (hS : x ∈ St β)
    (h : ∀ PP, PP ∈ L.Pg ∨ PP ∈ L.Q → redFn β PP x = 1) : x ∈ lev hc J β L := by
  refine mem_lev.2 ⟨mem_parLev.2 ⟨hU, hS, fun PP hP => ?_, fun PP hP => ?_⟩, ?_⟩
  · rw [h PP (Or.inl hP)]; exact Subgroup.one_mem _
  · rw [h PP (Or.inr hP)]; exact Subgroup.one_mem _
  · have h1 : rTup β L x = 1 := by
      funext PP
      show upperLeftBlock L.hr (redFn β PP.1 x) = 1
      rw [h PP.1 (Or.inl PP.2)]; exact blockDiagonalExtendByOnePrimeField_one _ _
    rw [h1]; exact Subgroup.one_mem _
end GlobalTheory.LevSplit
