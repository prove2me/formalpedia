-- Prove2me | solution 1 for GlobalTheory.TensorFinite.isFinite_mapLeft
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:22:22.302801+00:00
-- url     : https://prove2.me/submissions/82aa9080-498c-4893-a694-0cdc1e59985f

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TensorMapFiniteOfSplit
import Theorems.hex_ce.hex_17.Thm_GlobalTheory_TensorFinite_isFinite_of_comp
import Theorems.hex_b3.hex_55.Thm_GlobalTheory_TensorFinite_isFinite_id_pow_powObj
import Theorems.hex_61.hex_f2.Thm_GlobalTheory_TensorFinite_isFinite_id_pow_of_retract
import Theorems.hex_9d.hex_2b.Thm_GlobalTheory_TensorFinite_mapLeft_nsmul_id
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_d6.hex_fc.Thm_GlobalTheory_Retract_isProper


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Serre
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TensorFinite
variable {S : Scheme.{0}}
namespace GlobalTheory.TensorFinite
theorem _root_.solution : Out.Laws → ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (P : Out.PolAV S) [IsCommMonObj P.A] (O : Type) [CommRing O] (M : Type) [AddCommGroup M] [Module O M] [Module.Finite O M] [Module.Projective O M] (A : Over S) [GrpObj A] [IsCommMonObj A] (a : OAct O P.A) (b : OAct O A) (t : IsTensor A b P.A a M) (n k : ℕ) (l : M →ₗ[O] (Fin k → O)) (r : (Fin k → O) →ₗ[O] M), 0 < n → (∀ m, r (l m) = n • m) → IsFinite (t.mapLeft (IsTensor.pow (Out.powIsPowGrp P.A k) a) l).left := by
  intro hL S _ P _ O _ M _ _ _ _ A _ _ a b t n k l r hn hr
  have := P.isAb.proper
  have : IsProper A.hom := t.isProper
  have hpow : ∀ m, IsSeparated (Out.powObj P.A m).hom :=
    powObj_property @IsSeparated inferInstance P.A inferInstance
  have hP : IsFinite ((𝟙 P.A) ^ n).left := (hL.mulN S P n hn).1
  obtain ⟨m, ρ, hi, -⟩ := t.exists_retract
  have := hpow m
  have := hpow k
  have hA : IsFinite ((𝟙 A) ^ n).left :=
    isFinite_id_pow_of_retract ρ n (isFinite_id_pow_powObj P.A n hP m)
  refine isFinite_of_comp _ ((IsTensor.pow (Out.powIsPowGrp P.A k) a).mapLeft t r) ?_
  have e : r ∘ₗ l = n • LinearMap.id := LinearMap.ext hr
  rw [← IsTensor.mapLeft_comp, e, mapLeft_nsmul_id]
  exact hA
end GlobalTheory.TensorFinite
