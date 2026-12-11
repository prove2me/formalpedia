-- Prove2me | Definitions.hex_5b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCountableCompleteDvrExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCountableCompleteDvrExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:36:33.744841+00:00
-- url     : https://prove2.me/theorems/5b1249d2-7b41-5658-be95-ab8fb82c2d4b
-- title:
--   Exists Countable Complete Dvr Extension
-- statement:
--   Definitions and structural lemmas for Exists Countable Complete Dvr Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCountableCompleteDvrExtension.lean

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_1c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCdvrMkLeContinuum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj
namespace GlobalTheory.SmallDVR
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
def traceSubring (K₀ : Subfield (FractionRing V)) : Subring V :=
  K₀.toSubring.comap (algebraMap V (FractionRing V))
end GlobalTheory.SmallDVR
namespace GlobalTheory.SmallDVR
end GlobalTheory.SmallDVR


