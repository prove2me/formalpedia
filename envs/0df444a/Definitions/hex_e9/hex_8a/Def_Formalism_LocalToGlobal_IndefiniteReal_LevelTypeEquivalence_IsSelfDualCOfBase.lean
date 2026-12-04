-- Prove2me | Definitions.hex_e9.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IsSelfDualCOfBase
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IsSelfDualCOfBase
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:07:33.143004+00:00
-- url     : https://prove2.me/theorems/e98ab35a-8fe7-5d8f-b3aa-67c6ce148dd1
-- title:
--   Is Self Dual COf Base
-- statement:
--   Definitions and structural lemmas for Is Self Dual COf Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IsSelfDualCOfBase.lean

import Definitions.hex_3a.hex_2c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_VecDiagYOf
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NatCastKPZero
import Definitions.hex_24.hex_37.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SelfDualLatticeIsSelfDual
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum
namespace Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section R
open Formalism.IndefR.Links Formalism.IndefR.Links.RealDat
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
end R
end Formalism.IndefR.Eqv.KerDiag
end


