-- Prove2me | Definitions.hex_46.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PropagationTheoremGL3
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PropagationTheoremGL3
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T18:19:35.186152+00:00
-- url     : https://prove2.me/theorems/46a0fa94-63b2-5d52-a6cf-ae145fc6f278
-- title:
--   Propagation Theorem GL3
-- statement:
--   Definitions and structural lemmas for Propagation Theorem GL3, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/PropagationTheoremGL3.lean

import Definitions.hex_85.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PropagationTheoremGL2
import Definitions.hex_e5.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_NicePrimeEx
import Definitions.hex_e0.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ExistsNicePrimeAboveOfLargeDim
import Definitions.hex_2b.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_LocProp
import Definitions.hex_4f.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_GlobProp
import Definitions.hex_47.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ChartOfFlat
import Definitions.hex_99.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_GlobOfCharts
import Definitions.hex_0f.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_IsInternalCongr
import Definitions.hex_48.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_MinHom
import Definitions.hex_0f.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_MonMemPow
import Definitions.hex_26.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FibreClosed
import Definitions.hex_d2.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ResEqOf
import Definitions.hex_d7.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LocFlat
import Definitions.hex_65.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LocRho
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ExistsNonzeroLowCocycle
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_KrullDimLtOfNotLeTriangular
import Definitions.hex_72.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_QuotientHomNonvanishingBound
import Definitions.hex_a5.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ChainedOfComap
import Definitions.hex_4f.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Seedpt
import Definitions.hex_b5.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_HasObs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.Fr
namespace UpperTheory.V.Pr
set_option linter.overlappingInstances false
noncomputable section
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O]
  {F : Frame l (ResidueField O)} {C₀ : ℕ}
def gd (S : Space O F 3) (M : Ideal S.B) : GlobData (PrimeSpectrum S.A) where
  TI := {p | S.u.TI p.asIdeal}
  Good := {p | M ≤ S.π p.asIdeal}
  Core := S.BB
  Cl := {p | p ∈ S.BB ∧ p.asIdeal.IsMaximal}
  EE := {p | S.u.ee ≤ p.asIdeal}
def ld {S : Space O F 3} (M : Ideal S.B) {x : Ideal S.A} (L : S.Loc x) (I : Ideal L.R) : LocData L.R where
  D1 := 3 * F.d + 1
  TI := {p | L.ρ.TI p.asIdeal}
  TE := {p | L.ρ.TE p.asIdeal}
  Good := {p | M ≤ L.π p.asIdeal}
  Nice := {p | Nice L.ρ p.asIdeal}
  Thick := {p | Thick L.ρ p.asIdeal}
  sharp := I
end
end UpperTheory.V.Pr


