-- Prove2me | Definitions.hex_88.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenbasisSignatureExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenbasisSignatureExists
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T09:53:45.929191+00:00
-- url     : https://prove2.me/theorems/888dd896-a5cf-5934-99e9-66fa3b01b515
-- title:
--   Eigenbasis Signature Exists
-- statement:
--   Definitions and structural lemmas for Eigenbasis Signature Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenbasisSignatureExists.lean

import Mathlib
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecMulMapEqZero
import Definitions.hex_4a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LieMultIffFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare
namespace GlobalTheory.EigBasisExist
end GlobalTheory.EigBasisExist


