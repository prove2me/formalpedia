-- Prove2me | solution 1 for GlobalTheory.TrEll.GamAlg.eq_zero_of_trBase
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:57:56.555337+00:00
-- url     : https://prove2.me/submissions/80cc9703-5fa6-4ebf-b2a2-91c808896cfa

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_32.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TorusElementCharpolyRegularCentralizer
import Definitions.hex_65.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_AdelicUnitaryGroups
import Definitions.hex_d2.hex_28.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_EllipticPartTestData
import Theorems.hex_83.hex_ee.Thm_GlobalTheory_TrEll_GamAlg_bb_apply
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TrEll.GamAlg
section Base
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} (P : PPol σ r)
  (k : Type) [CommRing k] [Algebra F k]
private theorem portHelperf0cebec4a958 (a : k) (e : E) (c : k) (y : Fld P) :
    (a ⊗ₜ[F] e) • (c ⊗ₜ[F] y) = (a * c) ⊗ₜ[F] (e • y) := by
  rw [Algebra.smul_def]
  change (Algebra.TensorProduct.map (AlgHom.id F k) (IsScalarTower.toAlgHom F E (Fld P))) (a ⊗ₜ[F] e) * _ = _
  rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, AlgHom.id_apply,
    IsScalarTower.coe_toAlgHom', ← Algebra.smul_def]
end Base
end GlobalTheory.TrEll.GamAlg
end
end


section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TrEll.GamAlg
section Base
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} (P : PPol σ r)
  (k : Type) [CommRing k] [Algebra F k]
private theorem portHelper32b3382e8b25 (f : Fld P →ₗ[E] E) (a : k ⊗[F] E) (z : k ⊗[F] Fld P) :
    LinearMap.lTensor k (f.restrictScalars F) (a • z) = a * LinearMap.lTensor k (f.restrictScalars F) z := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [add_smul, map_add, ha, hb, add_mul]
  | tmul k1 e1 =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => rw [smul_add, map_add, hz, hw, map_add, mul_add]
    | tmul k2 l =>
      rw [GlobalTheory.TrEll.GamAlg.portHelperf0cebec4a958, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, f.map_smul, smul_eq_mul]
end Base
end GlobalTheory.TrEll.GamAlg
end
end


section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TrEll.GamAlg
section Mat
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} (P : PPol σ r)
  (k : Type) [CommRing k] [Algebra F k]
variable {k} {n : ℕ}
variable (k)
private theorem portHelpere13ea300522f (a : k ⊗[F] E) (z : k ⊗[F] Fld P) : trBase P k (a • z) = a * trBase P k z := GlobalTheory.TrEll.GamAlg.portHelper32b3382e8b25 P k (Algebra.trace E (Fld P)) a z
end Mat
end GlobalTheory.TrEll.GamAlg
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.GamAlg
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} (P : PPol σ r)
  (k : Type) [CommRing k] [Algebra F k]
variable {k} {n : ℕ}
variable (k)

theorem solution [NumberField E] (z : k ⊗[F] Fld P) (hz : ∀ y, trBase P k (z * y) = 0) : z = 0 := by
  classical
  let b := (pb P).basis
  have hnd := traceForm_nondegenerate E (Fld P)
  let d := (Algebra.traceForm E (Fld P)).dualBasis hnd b
  apply (bb P k b).repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  have key : ∀ j, trBase P k ((1 : k) ⊗ₜ[F] (b j * d i)) = if j = i then 1 else 0 := by
    intro j
    have := LinearMap.BilinForm.apply_dualBasis_left hnd b i j
    rw [Algebra.traceForm_apply, mul_comm] at this
    rw [trBase, LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply, this]
    split_ifs <;> simp [Algebra.TensorProduct.one_def]
  have h := hz ((1 : k) ⊗ₜ[F] d i)
  rw [← (bb P k b).sum_repr z, Finset.sum_mul, map_sum] at h
  simp only [smul_mul_assoc, GlobalTheory.TrEll.GamAlg.portHelpere13ea300522f, bb_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, key, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  exact h
