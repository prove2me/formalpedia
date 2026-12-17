-- Prove2me | solution 1 for GlobalTheory.HeatGlue.quad_add
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:23:45.912163+00:00
-- url     : https://prove2.me/submissions/346dbb41-5efa-4957-8bae-ddabbfb3f5ec

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_3c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantVectorFieldConstFnEqZeroStatement
import Definitions.hex_e9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantVectorFieldPreservesRaynaudTorusWeightStatement
import Definitions.hex_db.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusWeightScalarZeroCharacterEqOneStatement
import Definitions.hex_b8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusInvariantHeatOperatorOfSymmetricRelat
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HeatGlue
variable {Ω : Type} [CommRing Ω]
theorem _root_.solution {n : ℕ} {Θ : Fin n → Fin n → Ω} (hΘ : ∀ a b, Θ a b = Θ b a) (x y : Fin n → Ω) :
    ∑ a, ∑ b, Θ a b * (x a + y a) * (x b + y b) =
      ∑ a, ∑ b, Θ a b * x a * x b + ∑ a, ∑ b, Θ a b * y a * y b + 2 * ∑ a, ∑ b, Θ a b * x b * y a := by
  have h1 : ∑ a, ∑ b, Θ a b * x a * y b = ∑ a, ∑ b, Θ a b * x b * y a := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [hΘ]
  have e : ∀ a b, Θ a b * (x a + y a) * (x b + y b) = Θ a b * x a * x b + Θ a b * y a * y b + Θ a b * x a * y b + Θ a b * x b * y a := by
    intro a b; ring
  simp_rw [e, Finset.sum_add_distrib]
  rw [h1]; ring
