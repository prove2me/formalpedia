-- Prove2me | solution 1 for GlobalTheory.Vert.FiniteNear.eq_genericPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:46:03.31437+00:00
-- url     : https://prove2.me/submissions/71a17305-b460-4ce0-a02a-2c622e3bf08f

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_97.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicOfFiniteTypeOfComapEqBot
import Definitions.hex_dd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeHeightComapFiniteTypeStatement
import Definitions.hex_16.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteCoverRelDimZero
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_IdemSupport_eq_of_le
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_8b.hex_f8.Thm_GlobalTheory_Specialise_specializes_iff
import Theorems.hex_c7.hex_40.Thm_GlobalTheory_apply_genericPoint_of_isDominant
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.Twist
open TopologicalSpace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.FiniteNear
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B B' : Model O}
attribute [local instance low] specializationOrder
namespace GlobalTheory.Vert.FiniteNear
theorem _root_.solution (f : Model.Hom B' B) (hf : f.relDim = 0) (z : B'.X)
    (hz : f.f z = genericPoint B.X) : z = genericPoint B'.X := by
  have hη : f.f (genericPoint B'.X) = genericPoint B.X := apply_genericPoint_of_isDominant f.f
  obtain ⟨w, rfl⟩ : z ∈ Set.range (f.f.fiberι (genericPoint B.X)) := by
    rw [Scheme.Hom.range_fiberι]; exact hz
  obtain ⟨w₀, hw₀⟩ : genericPoint B'.X ∈ Set.range (f.f.fiberι (genericPoint B.X)) := by
    rw [Scheme.Hom.range_fiberι]; exact hη
  have hsp : w₀ ⤳ w := (f.f.fiberι _).isEmbedding.isInducing.specializes_iff.1
    (hw₀ ▸ genericPoint_specializes (α := B'.X) _)
  have hd : topologicalKrullDim (f.f.fiber (genericPoint B.X)) ≤ 0 := by
    have := f.dim_genFibre_le
    rw [hf] at this
    exact_mod_cast this
  rw [show topologicalKrullDim (f.f.fiber (genericPoint B.X)) = Order.krullDim (f.f.fiber (genericPoint B.X)) from
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := f.f.fiber (genericPoint B.X)))] at hd
  have hle : w ≤ w₀ := hsp
  rw [← hw₀, (Order.krullDim_nonpos_iff_forall_isMin.1 hd w₀).eq_of_le hle]
end GlobalTheory.Vert.FiniteNear
