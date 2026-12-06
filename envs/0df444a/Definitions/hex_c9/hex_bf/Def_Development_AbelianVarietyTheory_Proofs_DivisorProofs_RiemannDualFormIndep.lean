-- Prove2me | Definitions.hex_c9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDualFormIndep
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDualFormIndep
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:00:34.968458+00:00
-- url     : https://prove2.me/theorems/c9bfa905-56cc-5021-954a-a765b9a9e329
-- title:
--   Riemann Dual Form Indep
-- statement:
--   Definitions and structural lemmas for Riemann Dual Form Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannDualFormIndep.lean

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_30.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormPullEqOfLbIsoPow
import Definitions.hex_b9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqZeroOfFderivEqZero
import Definitions.hex_fa.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DifferentiableOnProdOfForall
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoOfSameFactor
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsMonHomLift
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open MonoidalCategory CartesianMonoidalCategory MonObj Limits
open scoped CategoryTheory.Obj
open GlobalTheory.CechPic (Pic cls lam)
noncomputable section
namespace GlobalTheory.RiemIndep
section Frames
variable {A A' : Over (Sp ℂ)} [GrpObj A] [GrpObj A'] {L N : LB A.left} {L' : LB A'.left} {g : ℕ}
variable (u : HolUnif A L g) (u' : HolUnif A' L' g) (ψ : A ⟶ A') (T : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ))
theorem covers (hT : ∀ z, u'.ex (T z) = u.ex z ≫ ψ) (k : Fin 3) (z : Fin g → ℂ) :
    u'.ex (![T + T, T, 0] k z) = u.ex z ≫ ![ψ * ψ, ψ, 1] k := by
  fin_cases k
  · change u'.ex (T z + T z) = u.ex z ≫ (ψ * ψ)
    rw [u'.ex_add, hT, MonObj.comp_mul]
  · exact hT z
  · change u'.ex 0 = u.ex z ≫ 1
    rw [MonObj.comp_one]
    exact (u'.ker 0).2 (zero_mem _)
abbrev diagLB (L' : LB A'.left) (ψ : A ⟶ A') : LB A.left :=
  LB.LinComb L' (fun k => (![ψ * ψ, ψ, 1] k).left) ![1, -2, 1]
end Frames
end GlobalTheory.RiemIndep


