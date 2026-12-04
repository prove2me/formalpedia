-- Prove2me | Definitions.hex_31.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanPrimitiveSublatticesGenusDefiniteLattice
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanPrimitiveSublatticesGenusDefiniteLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:57:04.483863+00:00
-- url     : https://prove2.me/theorems/3108b84b-222f-5e4e-886b-c87642494aa9
-- title:
--   Mean Primitive Sublattices Genus Definite Lattice
-- statement:
--   Definitions and structural lemmas for Mean Primitive Sublattices Genus Definite Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeanPrimitiveSublatticesGenusDefiniteLattice.lean

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_02.hex_3c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassTelescope
import Definitions.hex_20.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianGenusMassEqOrbitStabilizerMassStatement
import Definitions.hex_64.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBoundedBasis
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CyclicDiscriminantLatticesFormOneGenusStatement
import Definitions.hex_ff.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassGenusCyclicDiscriminantSplitPrimeStatement
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimitiveSublatticeMeanCountBoundStatement
import Definitions.hex_24.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularHermitianMassMulLeMassStatement
import Definitions.hex_60.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.DegCnt.PrimGenus
section
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
end
end GlobalTheory.DegCnt.PrimGenus


