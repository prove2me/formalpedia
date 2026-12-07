-- Prove2me | Definitions.hex_fc.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftIntertwinesLiftsSmoothVectors
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftIntertwinesLiftsSmoothVectors
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:14:28.880484+00:00
-- url     : https://prove2.me/theorems/fcc3675f-779e-57f1-8efb-bb0831132166
-- title:
--   Theta Lift Intertwines Lifts Smooth Vectors
-- statement:
--   Definitions and structural lemmas for Theta Lift Intertwines Lifts Smooth Vectors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftIntertwinesLiftsSmoothVectors.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Definitions.hex_7c.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftIntertwinesLevelLiftsLowestKTypeStatement
import Definitions.hex_66.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultValueLeftContLevel
import Definitions.hex_bf.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActionPreservesPrincipalFlagMultiplic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ThetaShiftSmooth
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
end GlobalTheory.ThetaShiftSmooth
end


