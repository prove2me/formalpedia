-- Prove2me | Definitions.hex_7a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinesCompAndMul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinesCompAndMul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:12:52.960348+00:00
-- url     : https://prove2.me/theorems/7a4e3634-8165-5a50-a9b9-713fdb5b95eb
-- title:
--   Intertwines Comp And Mul
-- statement:
--   Definitions and structural lemmas for Intertwines Comp And Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwinesCompAndMul.lean

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Theorems.hex_5a.hex_11.Thm_GlobalTheory_SiegelDescent_one_comp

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
namespace GlobalTheory.GroupBplus.Aff
variable {p : ℕ} {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A] [IsCommMonObj A] {GG : PDivGroup p R}
def torsComp {N : ℕ} {B : Type} [CommRing B] [Algebra R B] (f : A ⟶ A) [IsMonHom f] (z : Tors A N B) : Tors A N B :=
  ⟨z.1 ≫ f, by rw [← MonObj.pow_comp, z.2, MonObj.one_comp]⟩
end GlobalTheory.GroupBplus.Aff


