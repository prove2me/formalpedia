-- Prove2me | Definitions.hex_11.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFiresIffThetaMultExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFiresIffThetaMultExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T04:38:20.537505+00:00
-- url     : https://prove2.me/theorems/11916c90-3bf8-51ef-9696-b3ed7f799f0a
-- title:
--   Theta Fires Iff Theta Mult Exists
-- statement:
--   Definitions and structural lemmas for Theta Fires Iff Theta Mult Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFiresIffThetaMultExists.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_fc.hex_fe.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ThetaKernelFiring
import Definitions.hex_b6.hex_64.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaMultiplicity
import Definitions.hex_05.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsThetaPrimeMultOfFiresAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct
namespace GlobalTheory.ThetaFiresOfMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaKernelFiring GlobalTheory.IndefiniteRowSideFullHecke.ThetaMultiplicity
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
end GlobalTheory.ThetaFiresOfMult
end


