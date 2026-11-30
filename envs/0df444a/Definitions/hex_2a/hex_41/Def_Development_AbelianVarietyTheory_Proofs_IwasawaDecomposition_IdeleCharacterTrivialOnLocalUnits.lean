-- Prove2me | Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T07:24:11.895245+00:00
-- url     : https://prove2.me/theorems/2a41eaff-9d16-46f2-80d1-71c35c615230
-- title:
--   Idele Character Trivial On Local Units
-- statement:
--   Definitions and structural lemmas for Idele Character Trivial On Local Units, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IdeleCharacterTrivialOnLocalUnits.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_1c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoOfForallIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Filter Topology
namespace GlobalTheory.Mem.LocTriv
variable {L : Type} [Field L] [NumberField L]
def ev (v : HeightOneSpectrum (𝓞 L)) : AdeleRing (𝓞 L) L →* v.adicCompletion L where
  toFun a := a.2 v
  map_one' := rfl
  map_mul' _ _ := rfl
def part (a : Ideles L) (S : Finset (HeightOneSpectrum (𝓞 L))) : Ideles L :=
  ∏ v ∈ S, localIdele L v (Units.map (ev v) a)
end GlobalTheory.Mem.LocTriv


