-- Prove2me | Definitions.hex_d3.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitExpansionScalarRescaleDegreeOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitExpansionScalarRescaleDegreeOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:15:24.153876+00:00
-- url     : https://prove2.me/theorems/d31071eb-4981-568a-8843-a628ba1b7e5c
-- title:
--   Trait Expansion Scalar Rescale Degree One
-- statement:
--   Definitions and structural lemmas for Trait Expansion Scalar Rescale Degree One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraitExpansionScalarRescaleDegreeOne.lean

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_36.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SecMoveK
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CstDvdOfCstMulEqZero
import Definitions.hex_13.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointFlatOfModificationOfDomainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum.Rescale
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {D : DegData R (maximalIdeal R)}
end GlobalTheory.Mum.Rescale
namespace GlobalTheory.Mum.Rescale
end GlobalTheory.Mum.Rescale


