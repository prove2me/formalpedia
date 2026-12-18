-- Prove2me | Definitions.hex_08.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFirstFromResolutionAndGaga
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFirstFromResolutionAndGaga
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T03:26:15.988203+00:00
-- url     : https://prove2.me/theorems/08a634a5-807c-5934-aa72-99d140820d4c
-- title:
--   Flat First From Resolution And Gaga
-- statement:
--   Definitions and structural lemmas for Flat First From Resolution And Gaga, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFirstFromResolutionAndGaga.lean

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMoritaLatticeQuotientTorsion
import Definitions.hex_0a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLocalResidueTensorInjective
import Definitions.hex_84.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberField
import Definitions.hex_e6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionBySetPowFreeOfCardPowNumberField
import Definitions.hex_d9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIsAlgClosed
import Definitions.hex_a4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumsVanishAtPlaces
import Definitions.hex_82.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyEndCharpolySpec
import Definitions.hex_4e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyDegreeEqCardKernelOfKilledByInvertible
import Definitions.hex_7c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelativeDimensionAbelianVarietyField
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
noncomputable section
namespace GlobalTheory.UPel.HT.PTors
def HasLev {A : Type} [CommRing A] (O : Type) [Ring O] (L M : Type) [AddCommGroup L] [AddCommGroup M]
    [Module O L] [Module O M] [Module A L] [Module A M] (I : Ideal A) : Prop :=
  ∃ l : L →ₗ[O] M, (∀ x, l x = 0 ↔ x ∈ I • (⊤ : Submodule A L)) ∧ ∀ g : M, (∀ c ∈ I, c • g = 0) → ∃ y, l y = g
section Alg
variable {A : Type} [CommRing A] {O : Type} [Ring O] [Algebra A O] {L M : Type} [AddCommGroup L] [AddCommGroup M]
  [Module O L] [Module O M] [Module A L] [Module A M] [IsScalarTower A O L] [IsScalarTower A O M]
end Alg
section Loc
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
def mulLa (c : 𝓞 D.F) : D.La →ₗ[ℤ] D.La :=
  (DistribSMul.toAddMonoidHom D.La (algebraMap (𝓞 D.F) D.O c)).toIntLinearMap
end Loc
end GlobalTheory.UPel.HT.PTors


