-- Prove2me | Definitions.hex_73.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevOpenNormalIffDegreeOne_e5bb70bc307b329d
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevOpenNormalIffDegreeOne_e5bb70bc307b329d
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T21:35:14.95279+00:00
-- url     : https://prove2.me/theorems/73451711-08e7-50a3-a023-0a1298369b17
-- title:
--   Chebotarev Open Normal Iff Degree One
-- statement:
--   Definitions and structural lemmas for Chebotarev Open Normal Iff Degree One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ChebotarevOpenNormalIffDegreeOne.lean

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace GlobalTheory.Published
def ChebotarevOpenNormal : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (U : Subgroup (G F Ω)), IsOpen (U : Set (G F Ω)) → U.Normal →
    ∀ (g : G F Ω) (A : Finset (HeightOneSpectrum (𝓞 F))),
      ∃ v : HeightOneSpectrum (𝓞 F), v ∉ A ∧ v.asIdeal.inertiaDeg ℤ = 1 ∧ v.asIdeal.ramificationIdx ℤ = 1 ∧
        ∃ B : ValuationSubring Ω, IsPlaceOver B v ∧ Ine (F := F) B ≤ U ∧
          ∃ σ : G F Ω, IsFrob B (normV v) σ ∧ σ * g⁻¹ ∈ U
end GlobalTheory.Published
end


