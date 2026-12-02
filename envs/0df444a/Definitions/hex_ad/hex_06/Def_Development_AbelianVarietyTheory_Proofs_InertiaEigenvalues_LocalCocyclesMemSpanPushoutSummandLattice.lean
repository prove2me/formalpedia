-- Prove2me | Definitions.hex_ad.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCocyclesMemSpanPushoutSummandLattice
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCocyclesMemSpanPushoutSummandLattice
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T09:45:52.057427+00:00
-- url     : https://prove2.me/theorems/ad067faf-9f80-5afa-bc1e-440b778ce23a
-- title:
--   Local Cocycles Mem Span Pushout Summand Lattice
-- statement:
--   Definitions and structural lemmas for Local Cocycles Mem Span Pushout Summand Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalCocyclesMemSpanPushoutSummandLattice.lean

import Mathlib
import Definitions.hex_04.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLStable
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitOfClosure
import Definitions.hex_c4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutCocFinsetCommon
import Definitions.hex_4e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStableComplActK
import Definitions.hex_aa.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSpanVecSLe
import Definitions.hex_86.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalIntegerSpanOfImageIsStableLatticeStatement
import Definitions.hex_0b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTopRingLL
import Definitions.hex_79.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EOsurjOneX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition GlobalTheory.Pass.LocDual GlobalTheory.Pass.LocDual.OneX
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.Pass.LocDual.OneX
end GlobalTheory.Pass.LocDual.OneX


