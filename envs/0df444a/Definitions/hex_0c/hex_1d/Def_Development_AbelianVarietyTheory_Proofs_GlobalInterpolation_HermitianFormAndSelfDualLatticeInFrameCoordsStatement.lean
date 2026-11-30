-- Prove2me | Definitions.hex_0c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormAndSelfDualLatticeInFrameCoordsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormAndSelfDualLatticeInFrameCoordsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T21:49:00.666346+00:00
-- url     : https://prove2.me/theorems/0c1d7a12-4959-576d-b222-88b088bac0eb
-- title:
--   Hermitian Form And Self Dual Lattice In Frame Coords Statement
-- statement:
--   Definitions and structural lemmas for Hermitian Form And Self Dual Lattice In Frame Coords Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HermitianFormAndSelfDualLatticeInFrameCoordsStatement.lean

import Mathlib
import Definitions.hex_6f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormAndSelfDualLatticeInFrameCoords
import Mathlib
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InfiniteCoordinateUnfold
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_b4.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StabilizerLattices
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FundamentalDomainNeZero
import Definitions.hex_5b.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FrameTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice GlobalTheory.IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeStabilizers GlobalTheory.Mem.Vol GlobalTheory.Mem.VolExists
open scoped ENNReal TensorProduct


