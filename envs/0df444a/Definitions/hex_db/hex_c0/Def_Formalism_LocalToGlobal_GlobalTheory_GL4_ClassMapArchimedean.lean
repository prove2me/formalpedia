-- Prove2me | Definitions.hex_db.hex_c0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ClassMapArchimedean
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_ClassMapArchimedean
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:08:53.090587+00:00
-- url     : https://prove2.me/theorems/dbc095af-2abd-52c5-ad00-dd4e7bd3ae00
-- title:
--   Class Map Archimedean
-- statement:
--   Definitions and structural lemmas for Class Map Archimedean, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ClassMapArchimedean.lean

import Definitions.hex_f4.hex_cb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PacketOfFrameDegree
import Definitions.hex_27.hex_e9.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PTenFrames
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain MvPolynomial
open scoped Matrix
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col Formalism.BasicNotions.SkeletonIndexLemmas
open Formalism.LFunctionChainParameters.slopeLatticeData (FinPl)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section GramSelf
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end GramSelf
section F
variable {D : D7} {u : D.what₂.Word} (CV : ColVal D u)
end F
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


