-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Aff.liftTors_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:00:36.684281+00:00
-- url     : https://prove2.me/submissions/dcc41f60-cf9f-4fbe-a3c9-60b09b707af8

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_db.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleModelActionPolarization
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF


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
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {G : Over (Sp R)} [GrpObj G] {G₀ : Over (Sp K)} [GrpObj G₀]
  {F : G₀.left ⟶ G.left} (hF : IsGrpPullback G₀ G (spMap (algebraMap R K)) F) {B : Type} [CommRing B] [Algebra R B]
  [Algebra K B] [IsScalarTower R K B]
namespace GlobalTheory.GroupBplus.Aff
theorem _root_.solution {N : ℕ} (z : Tors G₀ N B) : (liftTors hF z).1.left = z.1.left ≫ F := rfl
end GlobalTheory.GroupBplus.Aff
