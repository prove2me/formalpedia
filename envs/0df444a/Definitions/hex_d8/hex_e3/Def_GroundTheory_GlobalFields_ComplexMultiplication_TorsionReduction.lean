-- Prove2me | Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:49:59.497138+00:00
-- url     : https://prove2.me/theorems/d8e391b1-8855-5299-97a2-52ffe7b67a17
-- title:
--   Torsion Reduction
-- statement:
--   Definitions and structural lemmas for Torsion Reduction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/TorsionReduction.lean

import Mathlib
import Definitions.hex_f7.hex_1b.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNonsingularPoints
import Definitions.hex_a4.hex_66.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SingularCubic
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
noncomputable section
open IsLocalRing GroundTheory.Arith.Abelian
section Scale
variable {R : Type*} [CommRing R]
def scaleCoeffs (W : WeierstrassCurve R) (a : R) : WeierstrassCurve R :=
  ⟨a * W.a₁, a ^ 2 * W.a₂, a ^ 3 * W.a₃, a ^ 4 * W.a₄, a ^ 6 * W.a₆⟩
def scaleVariableChange {F : Type*} [Field F] {c : F} (hc : c ≠ 0) :
    WeierstrassCurve.VariableChange F :=
  ⟨(Units.mk0 c hc)⁻¹, 0, 0, 0⟩
end Scale
section Torsion
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  [(W.map (algebraMap 𝒪 K)).IsElliptic] [DecidableEq K] [DecidableEq (ResidueField 𝒪)]
local notation "ι" => algebraMap 𝒪 K
local notation "ρ" => residue 𝒪
end Torsion
section Good
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  [W.IsElliptic] [DecidableEq K] [DecidableEq (ResidueField 𝒪)]
def reductionTorsionHom (n : ℕ) :
    AddSubgroup.torsionBy (curveK K W).Point n →+ AddSubgroup.torsionBy (curveRed W).Point n :=
  ((reductionHom K W).comp (AddSubgroup.torsionBy (curveK K W).Point n).subtype).codRestrict _
    fun P => by
      rw [AddSubgroup.torsionBy.nsmul_iff, AddMonoidHom.comp_apply, ← map_nsmul,
        AddSubgroup.subtype_apply, AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero]
end Good
section Localization
open IsDedekindDomain
variable {R : Type*} [CommRing R] [IsDedekindDomain R] {F : Type*} [Field F] [Algebra R F]
  [IsFractionRing R F] (v : HeightOneSpectrum R)
instance isDiscreteValuationRing_valuationSubringAtPrime :
    IsDiscreteValuationRing (v.valuationSubringAtPrime F) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v.ne_bot _
end Localization
section NumberField
open NumberField IsDedekindDomain
variable {F : Type*} [Field F] [NumberField F] (𝔮 : HeightOneSpectrum (𝓞 F))
  (W : WeierstrassCurve (𝔮.valuationSubringAtPrime F)) [W.IsElliptic] [DecidableEq F]
  [DecidableEq (ResidueField (𝔮.valuationSubringAtPrime F))]
end NumberField
end
end GroundTheory.Global


