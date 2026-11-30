-- Prove2me | Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T06:30:28.433319+00:00
-- url     : https://prove2.me/theorems/69440d94-64cf-4fda-8b56-7d204696b9c9
-- title:
--   PBw Loc Gen
-- statement:
--   Definitions and structural lemmas for PBw Loc Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocGen.lean

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_2a.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StandardLattice
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
open NumberField
open scoped Matrix
def pZ (l : ℕ) : Ideal ℤ := Ideal.span {(l : ℤ)}
variable (l : ℕ) [hl : Fact l.Prime]
instance pZ_isPrime : (pZ l).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast hl.out.ne_zero)).2 (Nat.prime_iff_prime_int.1 hl.out)
theorem mem_pZ_iff (z : ℤ) : z ∈ pZ l ↔ (l : ℤ) ∣ z := Ideal.mem_span_singleton
variable (K : Type) [Field K] [NumberField K]
abbrev Ml : Submonoid (𝓞 K) := Algebra.algebraMapSubmonoid (𝓞 K) (pZ l).primeCompl
abbrev Rl : Type := Localization (Ml l K)
variable {l K}
theorem mem_Ml_iff (s : 𝓞 K) : s ∈ Ml l K ↔ ∃ z : ℤ, ¬ (l : ℤ) ∣ z ∧ algebraMap ℤ (𝓞 K) z = s := by
  unfold Ml Algebra.algebraMapSubmonoid
  rw [Submonoid.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, fun h => hz ((mem_pZ_iff l z).2 h), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, fun h => hz ((mem_pZ_iff l z).1 h), rfl⟩
theorem zero_notMem_Ml : (0 : 𝓞 K) ∉ Ml l K := by
  intro h
  obtain ⟨z, hz, h0⟩ := (mem_Ml_iff _).1 h
  have : z = 0 := (algebraMap ℤ (𝓞 K)).injective_int (h0.trans (map_zero _).symm)
  exact hz (this ▸ dvd_zero _)
variable (l K)
theorem Ml_le : Ml l K ≤ nonZeroDivisors (𝓞 K) := le_nonZeroDivisors_of_noZeroDivisors zero_notMem_Ml
instance Rl_isDomain : IsDomain (Rl l K) := IsLocalization.isDomain_localization (Ml_le l K)
def rlToK : Rl l K →+* K :=
  IsLocalization.lift (M := Ml l K) (g := algebraMap (𝓞 K) K) (fun y => by
    refine IsUnit.mk0 _ ?_
    intro h
    have h0 : (y : 𝓞 K) = 0 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [h, map_zero]
    exact zero_notMem_Ml (h0 ▸ y.2))
instance rlAlgebra : Algebra (Rl l K) K := (rlToK l K).toAlgebra
instance rlTower : IsScalarTower (𝓞 K) (Rl l K) K :=
  IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.lift_eq _ x).symm)
instance rlFrac : IsFractionRing (Rl l K) K :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Ml l K) (Rl l K) K
instance rlDedekind : IsDedekindDomain (Rl l K) :=
  IsLocalization.isDedekindDomain (𝓞 K) (Ml_le l K) (Rl l K)
theorem algebraMap_rl_injective : Function.Injective (algebraMap (Rl l K) K) :=
  IsFractionRing.injective (Rl l K) K
section Mod
variable (V : Type) [AddCommGroup V] [Module K V]
@[reducible] def rlModule : Module (Rl l K) V := Module.compHom V (algebraMap (Rl l K) K)
attribute [local instance] rlModule
instance rlTowerK : IsScalarTower (Rl l K) K V :=
  ⟨fun r a x => by
    show (r • a) • x = algebraMap (Rl l K) K r • (a • x)
    rw [Algebra.smul_def, mul_smul]⟩
instance rlTowerO [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] : IsScalarTower (𝓞 K) (Rl l K) V :=
  ⟨fun r s x => by
    show algebraMap (Rl l K) K (r • s) • x = r • (algebraMap (Rl l K) K s • x)
    rw [Algebra.smul_def, map_mul, mul_smul, ← IsScalarTower.algebraMap_apply, algebraMap_smul]⟩
instance rlTorsionFree : Module.IsTorsionFree (Rl l K) V :=
  Module.IsTorsionFree.of_smul_eq_zero (fun r x h => by
    change algebraMap (Rl l K) K r • x = 0 at h
    rcases smul_eq_zero.1 h with h | h
    · left
      exact algebraMap_rl_injective l K (by rw [h, map_zero])
    · exact Or.inr h)
variable {V} [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
def atL (L : Submodule (𝓞 K) V) : Submodule (Rl l K) V := Submodule.span (Rl l K) (L : Set V)
end Mod
section Vec
variable {n : ℕ}
end Vec
section Bound
open Formalism.L2.DIV Formalism.L2.Col
variable {K} {n : ℕ}
def bnd (d : 𝓞 K) : Submodule (𝓞 K) (Fin n → K) := (colLat (1 : GL (Fin n) K)).comap (d • LinearMap.id)
end Bound
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB


