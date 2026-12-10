-- Prove2me | Definitions.hex_40.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquare
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquare
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T11:07:03.888587+00:00
-- url     : https://prove2.me/theorems/40926b27-02e3-5849-bcd1-7f774a1f2202
-- title:
--   Exists Square
-- statement:
--   Definitions and structural lemmas for Exists Square, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSquare.lean

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_c5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricTwoCocycleSumPowMulStatement
import Definitions.hex_4b.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTwoPointFunctionMultiplesNaturalCharPStatement
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi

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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PtExt.Descent
variable {R : Type} [CommRing R]
variable {A : Over (Sp R)} [GrpObj A]
def sig (p : ℕ) (f : Fn1 A) (g : Fn2 A) {D D' : Type} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D']
    (ψ : D →ₐ[R] D') (x : Pt A D) (z : Pt A D') : D' :=
  chi p g D' z + f R D' (Algebra.ofId R D') 1 - f D D' ψ x
end GlobalTheory.PtExt.Descent


