-- Prove2me | Definitions.hex_43.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteClassesLatticesFixedFramePartBoundedScale
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteClassesLatticesFixedFramePartBoundedScale
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:57:42.950313+00:00
-- url     : https://prove2.me/theorems/43e3ca71-2955-564c-977e-5c3afaf362c7
-- title:
--   Finite Classes Lattices Fixed Frame Part Bounded Scale
-- statement:
--   Definitions and structural lemmas for Finite Classes Lattices Fixed Frame Part Bounded Scale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteClassesLatticesFixedFramePartBoundedScale.lean

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_d0.hex_0e.Def_Formalism_HermitianLattices_HermitianLatticesProofs_ClassSetAssembly
import Definitions.hex_d7.hex_aa.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusCovolBound
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteIsometryClassesDefiniteHermitianBoundedScaStatement
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteLatticesBetweenOfSmulLeStatement
import Definitions.hex_19.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsComplHermitianOrthogonalOfTotallyPositiveStatement
import Definitions.hex_f8.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryExtendOrthogonalByIdentityStatement
import Definitions.hex_7d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeComapSubspaceRingOfIntegersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LatClassFin
end GlobalTheory.LatClassFin


