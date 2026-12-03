-- Prove2me | Definitions.hex_3e.hex_99.Def_Formalism_AdmissibleDesigns_H1MapMemLocallyConstant
-- name    : Formalism_AdmissibleDesigns_H1MapMemLocallyConstant
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T18:39:24.675837+00:00
-- url     : https://prove2.me/theorems/3e994e48-5ca4-553a-a396-620f0b0a817b
-- title:
--   H1 Map Mem Locally Constant
-- statement:
--   Definitions and structural lemmas for H1 Map Mem Locally Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/H1MapMemLocallyConstant.lean

import Definitions.hex_d3.hex_3f.Def_Formalism_AdmissibleDesigns_BlockTwistedCyclotomic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Finset IsLocalRing Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.GaloisCohomology
namespace Formalism.MainNotions.N.K.CoefT
open Formalism.MainNotions.N.K.ShaT
section MapX
variable {R S G M M' : Type} [CommRing R] [CommRing S] [Algebra S R] [Group G]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M] [AddCommGroup M'] [Module S M']
  (ρ : Representation R G M) (ρ' : Representation S G M') (φ : M →ₗ[S] M')
  (hφ : ∀ g m, φ (ρ g m) = ρ' g (φ m))
def cocycleMap : coZ1s ρ →ₗ[S] coZ1s ρ' where
  toFun c := ⟨fun g => φ ((c : G → M) g), fun g h => by
    show φ ((c : G → M) (g * h)) = φ ((c : G → M) g) + ρ' g (φ ((c : G → M) h))
    rw [c.2 g h, map_add, hφ]⟩
  map_add' a b := Subtype.ext <| funext fun g => map_add φ ((a : G → M) g) ((b : G → M) g)
  map_smul' r a := Subtype.ext <| funext fun g => map_smul φ r ((a : G → M) g)
def h1MapAlt : H1z ρ →ₗ[S] H1z ρ' :=
  (Submodule.mapQ (((coB1 ρ).comap (coZ1s ρ).subtype).restrictScalars S) ((coB1 ρ').comap (coZ1s ρ').subtype)
    (cocycleMap ρ ρ' φ hφ) (by
      rintro x ⟨v, hv⟩
      refine ⟨φ v, funext fun g => ?_⟩
      have h : ρ g v - v = (x : G → M) g := congrFun hv g
      show ρ' g (φ v) - φ v = φ ((x : G → M) g)
      rw [← h, map_sub, hφ])).comp
    (Submodule.Quotient.restrictScalarsEquiv S ((coB1 ρ).comap (coZ1s ρ).subtype)).symm.toLinearMap
end MapX
section LenX
variable {R S G M M' : Type} [CommRing R] [CommRing S] [Algebra S R] [Group G] [TopologicalSpace G]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M] [AddCommGroup M'] [Module S M']
end LenX
section Ring
variable (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
theorem smul_eq_zero_of_mem_max (hl : ((l : ℕ) : O) = 0) {a : ℤ_[l]} (ha : a ∈ maximalIdeal ℤ_[l]) (x : O) :
    a • x = 0 := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at ha
  obtain ⟨t, rfl⟩ := ha
  rw [Algebra.smul_def, map_mul, map_natCast, hl, mul_zero, zero_mul]
theorem alg_inj : Function.Injective (algebraMap ℤ_[l] O) := by
  by_contra hni
  have hl : ((l : ℕ) : O) = 0 := by
    rw [injective_iff_map_eq_zero] at hni
    push Not at hni
    obtain ⟨a, hfa, ha⟩ := hni
    have h := congrArg (algebraMap ℤ_[l] O) (PadicInt.unitCoeff_spec ha)
    rw [hfa, map_mul, map_pow, map_natCast] at h
    have hu : IsUnit (algebraMap ℤ_[l] O (PadicInt.unitCoeff ha : ℤ_[l])) := (Units.isUnit _).map _
    by_contra hl0
    exact pow_ne_zero _ hl0 ((hu.mul_right_eq_zero).mp h.symm)
  have : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin (R := ℤ_[l]) (M := O)
  have hsurj : Function.Surjective (fun v : Fin k → ZMod l => ∑ i, ((v i).cast : ℤ_[l]) • s i) := by
    intro x
    have hx : x ∈ Submodule.span ℤ_[l] (Set.range s) := hs ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[l]).mp hx
    refine ⟨fun i => PadicInt.toZMod (c i), Finset.sum_congr rfl fun i _ => ?_⟩
    have h := smul_eq_zero_of_mem_max l O hl (PadicInt.toZMod_spec (c i)) (s i)
    rw [sub_smul, sub_eq_zero] at h
    exact h.symm
  have : Finite O := Finite.of_surjective _ hsurj
  exact IsDiscreteValuationRing.not_a_field O
    ((IsLocalRing.isField_iff_maximalIdeal_eq).mp (Finite.isField_of_domain O))
end Ring
section Iso
variable (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
def iotaK : ℚ_[l] →+* FractionRing O :=
  IsFractionRing.lift (A := ℤ_[l]) (K := ℚ_[l])
    (g := (algebraMap O (FractionRing O)).comp (algebraMap ℤ_[l] O))
    ((IsFractionRing.injective O (FractionRing O)).comp (alg_inj l O))
theorem iotaK_alg (a : ℤ_[l]) :
    iotaK l O (algebraMap ℤ_[l] ℚ_[l] a) = algebraMap O (FractionRing O) (algebraMap ℤ_[l] O a) :=
  IsFractionRing.lift_algebraMap _ _
theorem smulK (a : ℤ_[l]) (z : FractionRing O) :
    a • z = algebraMap O (FractionRing O) (algebraMap ℤ_[l] O a) * z := by
  rw [← algebraMap_smul O a z, Algebra.smul_def]
variable {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[l] O)
def psiQ (j : ι) : ℚ_[l] →ₗ[ℤ_[l]] KO O where
  toFun x := Submodule.Quotient.mk (iotaK l O x * algebraMap O (FractionRing O) (b j))
  map_add' x y := by rw [map_add, add_mul, Submodule.Quotient.mk_add]
  map_smul' a x := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, smulK, Algebra.smul_def a x, map_mul, iotaK_alg,
      mul_assoc]
def PsiJ (j : ι) : QZ l →ₗ[ℤ_[l]] KO O :=
  (ZlSub l).liftQ (psiQ l O b j) (by
    rintro x ⟨a, rfl⟩
    rw [LinearMap.mem_ker, Algebra.linearMap_apply]
    show Submodule.Quotient.mk _ = _
    rw [iotaK_alg, ← map_mul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_one.mpr ⟨_, rfl⟩)
def Psi : (ι → QZ l) →ₗ[ℤ_[l]] KO O := ∑ j, (PsiJ l O b j).comp (LinearMap.proj j)
end Iso
end Formalism.MainNotions.N.K.CoefT
end


