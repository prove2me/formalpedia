-- Prove2me | Definitions.hex_de.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIndependentAdmissibleCocyclesResidue
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIndependentAdmissibleCocyclesResidue
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:59:25.369056+00:00
-- url     : https://prove2.me/theorems/de6e74bd-3d32-520a-a29f-6da83a3295d0
-- title:
--   Exists Independent Admissible Cocycles Residue
-- statement:
--   Definitions and structural lemmas for Exists Independent Admissible Cocycles Residue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIndependentAdmissibleCocyclesResidue.lean

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleCocyclesCardLeSumDimsStatement
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open ReciprocityTheory.Def (Z1 H1)
namespace GlobalTheory.ResidueBound
variable {O G k : Type} [CommRing O] [Group G] [Field k] [Algebra O k] {lam : O}
variable [TopologicalSpace G]
end GlobalTheory.ResidueBound


