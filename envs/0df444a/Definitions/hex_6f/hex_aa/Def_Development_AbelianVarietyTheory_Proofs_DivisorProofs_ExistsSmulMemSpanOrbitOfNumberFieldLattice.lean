-- Prove2me | Definitions.hex_6f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulMemSpanOrbitOfNumberFieldLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulMemSpanOrbitOfNumberFieldLattice
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T11:00:55.512481+00:00
-- url     : https://prove2.me/theorems/6faa750f-90f1-5e72-a027-b75c59735c8f
-- title:
--   Exists Smul Mem Span Orbit Of Number Field Lattice
-- statement:
--   Definitions and structural lemmas for Exists Smul Mem Span Orbit Of Number Field Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulMemSpanOrbitOfNumberFieldLattice.lean

import Mathlib
import Definitions.hex_14.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearIndependentIteratesOfLinearIndepende
import Definitions.hex_3f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowLinearIndependentOfIsFractionRing
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open scoped Matrix
namespace GlobalTheory.CyclicLattice
end GlobalTheory.CyclicLattice


