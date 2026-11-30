-- Prove2me | solution 1 for GlobalTheory.PrimVan.nontrivial_sec_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:28:05.256801+00:00
-- url     : https://prove2.me/submissions/23778484-2864-46cc-a806-2c2622725358

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_df.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CechHOneVanishesOnOpenOfIsAffineOpen
import Definitions.hex_90.hex_94.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKerIffMinors
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFinAffineCover
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_AbLaw_SecOnR_topEquiv_f
import Theorems.hex_6a.hex_3e.Thm_GlobalTheory_AbLaw_SecOn_coord_pullLE
import Theorems.hex_5d.hex_f7.Thm_GlobalTheory_AbLaw_SecOn_topEquiv_f
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_30.hex_6c.Thm_GlobalTheory_TrivLocus_nonempty_of_ne_zero
import Theorems.hex_77.hex_3c.Thm_GlobalTheory_TrivLocus_nontrivial_sec_iff
import Theorems.hex_ef.hex_a2.Thm_GlobalTheory_TrivLocus_rs_ne_zero
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw GlobalTheory.PrimNorm
noncomputable section
open GlobalTheory GlobalTheory.PrimVan
variable {X Y Y' : Scheme.{0}}
namespace GlobalTheory.PrimVan
theorem _root_.solution [IsIntegral X] (M : LB X) (e : X ⟶ X) [IsIso e]
    (hn : Nontrivial (LB.Sec M)) : Nontrivial (LB.Sec (M.pull e)) := by
  rw [TrivLocus.nontrivial_sec_iff] at hn ⊢
  obtain ⟨σ, i, hi⟩ := hn
  obtain ⟨x, hx⟩ := TrivLocus.nonempty_of_ne_zero hi
  obtain ⟨y, rfl⟩ := e.homeomorph.surjective x
  have hy : y ∈ (M.pull e).U fun _ => i := mem_pull.2 hx
  refine ⟨SecOn.topEquiv _ (SecOn.pullLE M e ⊤ ⊤ le_top (GlobalTheory.LB.ofSec σ ⊤)), fun _ => i, ?_⟩
  refine (SecOn.topEquiv_f _ _).trans_ne ?_
  refine TrivLocus.rs_ne_zero _ ⟨y, hy⟩ ?_
  refine (SecOn.coord_pullLE e le_top (GlobalTheory.LB.ofSec σ ⊤) fun _ => i).trans_ne ?_
  refine TrivLocus.rs_ne_zero (U := e ⁻¹ᵁ (⊤ ⊓ M.U i)) (V := ⊤ ⊓ (M.pull e).U fun _ => i)
    (fun _ hz => ⟨trivial, mem_pull.1 hz.2⟩) ⟨y, trivial, hy⟩ ?_
  refine (map_ne_zero_iff _ (ConcreteCategory.bijective_of_isIso (e.app _)).1).2 ?_
  exact TrivLocus.rs_ne_zero (U := M.U i) (V := ⊤ ⊓ M.U i) inf_le_right ⟨_, trivial, hx⟩ hi
end GlobalTheory.PrimVan
