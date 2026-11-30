-- Prove2me | solution 1 for GlobalTheory.LevelCompare.endo_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:25:09.939799+00:00
-- url     : https://prove2.me/submissions/0182a967-d909-4037-be79-92c6ac963dce

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_f6.hex_85.Thm_GlobalTheory_LevelCompare_mem_of_tmul
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_LevelCompare_eq_zero_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.LevelCompare
theorem _root_.solution {φ ψ : Lhat D →ₗ[Zhat] Lhat D} (h : ∀ n, 0 < n → ∀ a, φ (1 ⊗ₜ a) - ψ (1 ⊗ₜ a) ∈ mulSub D n) :
    φ = ψ :=
  LinearMap.ext fun x => sub_eq_zero.1 (eq_zero_of_mem fun n hn => mem_of_tmul _ (φ - ψ) (h n hn) x)
end GlobalTheory.LevelCompare
