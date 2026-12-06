-- Prove2me | Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameConjugatePrincipalCongruenceMemLatticeCongr
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameConjugatePrincipalCongruenceMemLatticeCongr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:53:23.370503+00:00
-- url     : https://prove2.me/theorems/bd346397-cefd-5e8a-b453-cba2f26d5588
-- title:
--   Frame Conjugate Principal Congruence Mem Lattice Congr
-- statement:
--   Definitions and structural lemmas for Frame Conjugate Principal Congruence Mem Lattice Congr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameConjugatePrincipalCongruenceMemLatticeCongr.lean

import Definitions.hex_14.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrConjApply
import Definitions.hex_36.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleModelsIsoMemIntegralOfOhEStatement
import Definitions.hex_6e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedColumnLatticeIntegralFrameCoordsStatement
import Definitions.hex_a3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMulVecCompletedIdealMemCompletedIdealLatticStatement
import Definitions.hex_d4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedLatticeMapIdealMulTransportStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.ClassCount
open GlobalTheory.FrameTransport
noncomputable section
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.FrameTransport.Cong
variable {D : D7}
end GlobalTheory.FrameTransport.Cong


