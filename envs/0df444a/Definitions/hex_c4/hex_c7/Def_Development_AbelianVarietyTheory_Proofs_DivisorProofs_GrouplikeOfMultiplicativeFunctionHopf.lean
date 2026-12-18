-- Prove2me | Definitions.hex_c4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrouplikeOfMultiplicativeFunctionHopf
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrouplikeOfMultiplicativeFunctionHopf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:41:51.656531+00:00
-- url     : https://prove2.me/theorems/c4c731a3-f31b-5e61-aafd-fffa86b97403
-- title:
--   Grouplike Of Multiplicative Function Hopf
-- statement:
--   Definitions and structural lemmas for Grouplike Of Multiplicative Function Hopf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrouplikeOfMultiplicativeFunctionHopf.lean

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_de.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDenominatorFiniteAlgebra
import Definitions.hex_06.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHopfPointsSeparate
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomCompEq
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HopfPoints
end GlobalTheory.HopfPoints


