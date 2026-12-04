-- Prove2me | Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemClosureIffMapMemMatrixHomLatticeCompletion
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemClosureIffMapMemMatrixHomLatticeCompletion
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:32:40.921793+00:00
-- url     : https://prove2.me/theorems/96c9b364-636a-5e2c-bff0-de64e8107f19
-- title:
--   Mem Closure Iff Map Mem Matrix Hom Lattice Completion
-- statement:
--   Definitions and structural lemmas for Mem Closure Iff Map Mem Matrix Hom Lattice Completion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemClosureIffMapMemMatrixHomLatticeCompletion.lean

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.VolAt
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix
namespace ClosureLat
section Denominators
variable {W Qq : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq]
  [IsFractionRing W Qq]
end Denominators
section Approximation
variable {E : Type} [Field E] [NumberField E] {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
end Approximation
section Neighbourhoods
variable {X : Type} [TopologicalSpace X]
end Neighbourhoods
end ClosureLat
end GlobalTheory.VolAt


