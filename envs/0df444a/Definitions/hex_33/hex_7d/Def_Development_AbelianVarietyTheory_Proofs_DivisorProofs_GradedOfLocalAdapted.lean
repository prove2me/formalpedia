-- Prove2me | Definitions.hex_33.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedOfLocalAdapted
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedOfLocalAdapted
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-17T23:15:46.392084+00:00
-- url     : https://prove2.me/theorems/337d573c-8088-56e6-b427-d0ca1e064648
-- title:
--   Graded Of Local Adapted
-- statement:
--   Definitions and structural lemmas for Graded Of Local Adapted, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedOfLocalAdapted.lean

import Mathlib
import Definitions.hex_2c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameCokernelP
import Definitions.hex_a3.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameImageSpansGenericStalkStatement
import Definitions.hex_45.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFramesFiltrationGenericStatement
import Definitions.hex_83.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericSpanSubmoduleSectionSumStatement
import Definitions.hex_4e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationGradedProjectionExistsStatement
import Definitions.hex_7f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationLiftProjectionCompStatement
import Definitions.hex_d9.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationGradedShortExactStatement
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
open NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt GlobalTheory.GrFilt
open GlobalTheory.Twist (resM)
namespace GlobalTheory.GrFilt
end GlobalTheory.GrFilt
end


