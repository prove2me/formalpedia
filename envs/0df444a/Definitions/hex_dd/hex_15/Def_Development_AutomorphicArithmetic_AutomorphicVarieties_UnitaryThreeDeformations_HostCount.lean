-- Prove2me | Definitions.hex_dd.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostCount
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostCount
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-03T19:18:14.738873+00:00
-- url     : https://prove2.me/theorems/dd1592b3-3864-5600-8f8e-a13c1c696d1b
-- title:
--   Host Count
-- statement:
--   Definitions and structural lemmas for Host Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/HostCount.lean

import Definitions.hex_8e.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsHostFrame
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_7f.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostOk
import Definitions.hex_ef.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_DyadicCharacterPowerNeOne
import Definitions.hex_b0.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostLocVan
import Definitions.hex_26.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_SelmerComplexFiniteAndEulerCharacteristic
import Definitions.hex_db.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FinrankUnramifiedCocyclesEqFinrankInvariants
import Definitions.hex_8c.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_GlobalEulerCharacteristicRationalsOddPrime_P2Mc
import Definitions.hex_53.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocalEulerCharacteristicRationals
import Definitions.hex_79.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_GlobalCohomologyFiniteSet
import Definitions.hex_4b.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsAbsGaloisFixingSqrtNegOneCyclotomicNeOne
import Definitions.hex_de.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FinrankGradedPieceAndComplexConjugationInvariant
import Definitions.hex_c5.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HcAvg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia Module
section Abs
variable {k D M : Type} [Field k] [Group D] [TopologicalSpace D] [AddCommGroup M] [Module k M] [Module.Finite k M]
  [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation k D M)
end Abs
section Fr
variable {O : Type} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] {G Γ ι : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {F : Frame O G Γ ι}
end Fr


