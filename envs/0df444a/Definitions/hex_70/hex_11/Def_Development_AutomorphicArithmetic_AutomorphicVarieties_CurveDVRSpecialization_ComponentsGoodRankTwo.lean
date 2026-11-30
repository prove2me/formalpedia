-- Prove2me | Definitions.hex_70.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ComponentsGoodRankTwo
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ComponentsGoodRankTwo
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:35:40.497141+00:00
-- url     : https://prove2.me/theorems/70115423-dba1-5987-816d-c1228d7afacd
-- title:
--   Components Good Rank Two
-- statement:
--   Definitions and structural lemmas for Components Good Rank Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ComponentsGoodRankTwo.lean

import Definitions.hex_85.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PropagationTheoremGL2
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
import Definitions.hex_de.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PreconnectedRankTwo
import Definitions.hex_18.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ChainedBot
import Definitions.hex_4f.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Seedpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.Fr UpperTheory.V.Pr
set_option linter.overlappingInstances false
noncomputable section
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O]
  {F : Frame l (ResidueField O)} {C₀ : ℕ}
def gd (S : Space O F 2) (M : Ideal S.B) : GlobData (PrimeSpectrum S.A) where
  TI := {p | S.u.TI p.asIdeal}
  Good := {p | M ≤ S.π p.asIdeal}
  Core := S.BB
  Cl := {p | p ∈ S.BB ∧ p.asIdeal.IsMaximal}
  EE := ∅
def ld {S : Space O F 2} (M : Ideal S.B) {x : Ideal S.A} (L : S.Loc x) : LocData L.R where
  D1 := 2 * F.d + 1
  TI := {p | L.ρ.TI p.asIdeal}
  TE := ∅
  Good := {p | M ≤ L.π p.asIdeal}
  Nice := {p | Nice L.ρ p.asIdeal}
  Thick := ∅
  sharp := ⊥
end


