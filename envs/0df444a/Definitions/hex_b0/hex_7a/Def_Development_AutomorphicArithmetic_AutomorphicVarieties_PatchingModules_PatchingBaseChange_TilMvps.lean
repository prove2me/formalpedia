-- Prove2me | Definitions.hex_b0.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_TilMvps
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_TilMvps
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:24:07.284185+00:00
-- url     : https://prove2.me/theorems/b07add3d-28bd-453b-b6da-92ad271043e1
-- title:
--   Til Mvps
-- statement:
--   Definitions and structural lemmas for Til Mvps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/TilMvps.lean

import Definitions.hex_14.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_AlgebraMapEq
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
open scoped TensorProduct
noncomputable section
namespace UpperTheory.V.Pa.BC
section swap
variable (K A σ : Type) [CommRing K] [CommRing A] [Algebra K A]
def swF (f : PowerSeries (MvPowerSeries σ A)) : MvPowerSeries σ (PowerSeries A) :=
  fun n => PowerSeries.mk fun k => MvPowerSeries.coeff n (PowerSeries.coeff k f)
theorem coeff_swF (f : PowerSeries (MvPowerSeries σ A)) (n : σ →₀ ℕ) (k : ℕ) :
    PowerSeries.coeff k (MvPowerSeries.coeff n (swF A σ f)) = MvPowerSeries.coeff n (PowerSeries.coeff k f) :=
  PowerSeries.coeff_mk k (fun k => MvPowerSeries.coeff n (PowerSeries.coeff k f))
def sw : PowerSeries (MvPowerSeries σ A) →ₐ[K] MvPowerSeries σ (PowerSeries A) where
  toFun := swF A σ
  map_one' := by
    classical
    ext n k
    rw [coeff_swF]
    by_cases hn : n = 0 <;> by_cases hk : k = 0 <;>
      simp [PowerSeries.coeff_one, MvPowerSeries.coeff_one, hn, hk]
  map_mul' f g := by
    classical
    ext n k
    simp only [coeff_swF, PowerSeries.coeff_mul, MvPowerSeries.coeff_mul, map_sum]
    exact Finset.sum_comm
  map_zero' := by
    ext n k
    simp [coeff_swF]
  map_add' f g := by
    ext n k
    simp [coeff_swF]
  commutes' r := by
    classical
    ext n k
    rw [coeff_swF, PowerSeries.algebraMap_apply, PowerSeries.coeff_C, MvPowerSeries.algebraMap_apply,
      MvPowerSeries.algebraMap_apply (A := PowerSeries A), PowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]
    by_cases hn : n = 0 <;> by_cases hk : k = 0 <;>
      simp [PowerSeries.coeff_C, MvPowerSeries.coeff_C, hn, hk]
end swap
section tens
variable (O O' : Type) [CommRing O] [CommRing O'] [Algebra O O'] (R : Type) [CommRing R] [Algebra O R] (σ : Type)
def ph : O' ⊗[O] MvPowerSeries σ R →ₐ[O'] MvPowerSeries σ (O' ⊗[O] R) :=
  Algebra.TensorProduct.lift (Algebra.ofId O' _)
    (MvPowerSeries.mapAlgHom (Algebra.TensorProduct.includeRight : R →ₐ[O] O' ⊗[O] R)) (fun _ _ => Commute.all _ _)
def cf (n : σ →₀ ℕ) : O' ⊗[O] MvPowerSeries σ R →ₗ[O] O' ⊗[O] R :=
  LinearMap.lTensor O' ((MvPowerSeries.coeff n : MvPowerSeries σ R →ₗ[R] R).restrictScalars O)
def tau0 : Til O O' (MvPowerSeries σ R) →ₐ[O'] MvPowerSeries σ (Til O O' R) :=
  (sw O' (O' ⊗[O] R) σ).comp (PowerSeries.mapAlgHom (ph O O' R σ))
end tens
end UpperTheory.V.Pa.BC


