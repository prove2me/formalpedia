-- Prove2me | solution 1 for GlobalTheory.LiftSys.mem_smul_top_equiv
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T21:13:13.254712+00:00
-- url     : https://prove2.me/submissions/db9b2619-9b74-4dde-ab24-528b9579128f

import Mathlib
import Definitions.hex_67.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SurjectiveOfIsPullbackSqZero
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_bb.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianLiftReductionStandardFacts
import Definitions.hex_5e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummandDualAnnihilatorReductionProjectiveStatement
import Definitions.hex_6e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeCrystalReducesToDeRhamSqZeroStatement
import Definitions.hex_8a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianHodgeDeRhamOfCrystallineLift
import Definitions.hex_b8.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleDeRhamHomologySummandsCrystal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.LiftSys GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LiftSys
variable {S : Type*} [CommRing S] {M N : Type*} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
theorem solution (e : M ≃ₗ[S] N) (J : Ideal S) (x : M) :
    e x ∈ J • (⊤ : Submodule S N) ↔ x ∈ J • (⊤ : Submodule S M) := by
  have h1 : (J • (⊤ : Submodule S M)).map (e : M →ₗ[S] N) = J • ⊤ := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
  rw [← h1, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
