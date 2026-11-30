-- Prove2me | Definitions.hex_5c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BocksteinReductionCommutesWithRestriction
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_BocksteinReductionCommutesWithRestriction
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T00:38:01.937327+00:00
-- url     : https://prove2.me/theorems/5c7ac229-4a69-5927-9b13-7d23ec4d9df2
-- title:
--   Bockstein Reduction Commutes With Restriction
-- statement:
--   Definitions and structural lemmas for Bockstein Reduction Commutes With Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BocksteinReductionCommutesWithRestriction.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_48.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LeftNondeg
import Definitions.hex_ea.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsConn
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_86.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonSecOfSubsingleton
import Definitions.hex_9b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdPropertiesStatement
import Definitions.hex_33.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BocksteinReductionIsRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
noncomputable section
namespace GlobalTheory.EtC.BockRed
open GlobalTheory.EtC
def comp {S R T : Type} [CommRing S] [CommRing R] [CommRing T] {I : Cx S} {J : Cx R} {K : Cx T}
    (ρ : SemiMap I J) (σ : SemiMap J K) : SemiMap I K where
  app U s := (σ.app U s).comp (ρ.app U s)
  nat g s a := by
    change Sec.res g (σ.app _ s (ρ.app _ s a)) = σ.app _ s (ρ.app _ s (Sec.res g a))
    rw [σ.nat, ρ.nat]
  comm U s t a := by
    change Sec.map _ (σ.app U s (ρ.app U s a)) = σ.app U t (ρ.app U t (Sec.map _ a))
    rw [σ.comm, ρ.comm]
end GlobalTheory.EtC.BockRed
end


