-- Prove2me | solution 1 for GlobalTheory.WachRankOne.dvd_one_sub_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:42:42.771265+00:00
-- url     : https://prove2.me/submissions/cfa3590c-ed59-458e-aff8-c0b726f8f139

import Mathlib
import Definitions.hex_1a.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Saturated
import Definitions.hex_38.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_LettersFreeOfRank
import Definitions.hex_e5.hex_53.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PointRingCommRing
import Definitions.hex_13.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_WachModuleUniqueness
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_41.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubstInvariants
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_f2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNoetherianRingOL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.WachUse Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.SenLines
open GlobalTheory GlobalTheory.WachRankOne
namespace GlobalTheory.WachRankOne
theorem _root_.solution {O : Type} [CommRing O] (x : O) (u : Oˣ) (hu : (u : O) = 1 + x) (a : ℤ) :
    x ∣ 1 - ((u ^ a : Oˣ) : O) := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  have h : Units.map (Ideal.Quotient.mk (Ideal.span {x}) : O →* O ⧸ Ideal.span {x}) u = 1 := by
    apply Units.ext
    change Ideal.Quotient.mk (Ideal.span {x}) (u : O) = 1
    rw [hu, map_add, map_one, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self x), add_zero]
  have h2 := congrArg Units.val (map_zpow
    (Units.map (Ideal.Quotient.mk (Ideal.span {x}) : O →* O ⧸ Ideal.span {x})) u a)
  rw [h, one_zpow] at h2
  rw [map_one]
  exact h2.symm
end GlobalTheory.WachRankOne
