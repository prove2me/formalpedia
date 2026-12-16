-- Prove2me | solution 1 for GlobalTheory.LKGeo.KNLevel.int_of_congOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:13:44.231988+00:00
-- url     : https://prove2.me/submissions/3c396a62-340d-4847-8a4c-78d6aa43b9dc

import Mathlib
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Classify
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
import Definitions.hex_76.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelEqKN
import Theorems.hex_81.hex_17.Thm_GlobalTheory_LKGeo_KNLevel_repr_isIntAf
import Theorems.hex_c2.hex_a2.Thm_GlobalTheory_LKGeo_KNLevel_isIntAf_iff
import Theorems.hex_6e.hex_a3.Thm_GlobalTheory_LKGeo_KNLevel_bA_mem
import Theorems.hex_e2.hex_51.Thm_GlobalTheory_LKGeo_KNLevel_matL_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField Matrix IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.DiscreteGroups.LocalClassField
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
open scoped TensorProduct
open scoped Classical
open scoped RestrictedProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LKGeo GlobalTheory.LKGeo.KNLevel
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {κ : Type} [Fintype κ] [DecidableEq κ] {G : HTGroup p}
namespace GlobalTheory.LKGeo.KNLevel
theorem _root_.solution (b : Module.Basis κ ℤ D.La) (L : Link D G) {N : ℕ} {g : G.GAf} (h : L.CongOne N g)
    (i j : κ) :
    IsIntAf (matL b L (((g : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).1 : (AfP p ⊗[ℚ] G.C)ˣ) : AfP p ⊗[ℚ] G.C) i j) := by
  obtain ⟨w, hw, e⟩ := h (bA b j) (bA_mem b j)
  rw [matL_apply, e, map_add, map_nsmul, Finsupp.add_apply, Finsupp.smul_apply, isIntAf_iff]
  exact add_mem (repr_isIntAf b _ (bA_mem b j) i) (nsmul_mem (repr_isIntAf b w hw i) N)
end GlobalTheory.LKGeo.KNLevel
