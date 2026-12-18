-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Aff.MemLoc.torsMap_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:51:37.48417+00:00
-- url     : https://prove2.me/submissions/ead8fb58-f43b-4cb0-84e1-ceb9c10b2972

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_d7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfResidueEqOne
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_GroupBplus_Aff_MemLoc_torsMap_mul
import Theorems.hex_08.hex_f5.Thm_GlobalTheory_GroupBplus_Aff_MemLoc_torsMap_one
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_32.hex_9d.Thm_GlobalTheory_FlagBundle_Mat_map_inv
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.MemLoc
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {N : ℕ}
namespace GlobalTheory.GroupBplus.Aff.MemLoc
theorem _root_.solution {B C : Type} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    (x : Tors G N B) : torsMap φ x⁻¹ = (torsMap φ x)⁻¹ :=
  map_inv ({ toFun := torsMap φ, map_one' := torsMap_one φ, map_mul' := torsMap_mul φ } :
    Tors G N B →* Tors G N C) x
end GlobalTheory.GroupBplus.Aff.MemLoc
