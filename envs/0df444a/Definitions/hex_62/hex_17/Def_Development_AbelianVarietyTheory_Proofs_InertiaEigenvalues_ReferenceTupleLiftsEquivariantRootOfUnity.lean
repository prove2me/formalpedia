-- Prove2me | Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReferenceTupleLiftsEquivariantRootOfUnity
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReferenceTupleLiftsEquivariantRootOfUnity
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T08:20:44.92297+00:00
-- url     : https://prove2.me/theorems/6217d484-78f9-5c31-9feb-8b424d2ad9c5
-- title:
--   Reference Tuple Lifts Equivariant Root Of Unity
-- statement:
--   Definitions and structural lemmas for Reference Tuple Lifts Equivariant Root Of Unity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ReferenceTupleLiftsEquivariantRootOfUnity.lean

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_eb.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneMapEveryNormalisedFamilyAtCoreConstantsStatement
import Definitions.hex_bf.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormReadingGaloisConjExpansionStatement
import Definitions.hex_ce.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientMapCommutesFieldAutomorphismStatement
import Definitions.hex_89.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormClassSumNormalisedData
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaOneMapBaseTupleOfCharacterisationExtremalStatement
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ConjTwist GlobalTheory.GalTw ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
set_option autoImplicit false
namespace GlobalTheory.ConjRefLift
section Scale
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m} {T : CoreJ D}
  [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {i : Fin D.R.m} {Tp : Type} {tup : Tp → T0}
end Scale
end GlobalTheory.ConjRefLift


