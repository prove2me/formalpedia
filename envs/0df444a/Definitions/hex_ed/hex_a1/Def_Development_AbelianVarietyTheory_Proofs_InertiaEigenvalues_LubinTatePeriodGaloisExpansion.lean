-- Prove2me | Definitions.hex_ed.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodGaloisExpansion
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodGaloisExpansion
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:21:34.321925+00:00
-- url     : https://prove2.me/theorems/eda163e0-9db0-5a90-bf8b-6b53ce0efb73
-- title:
--   Lubin Tate Period Galois Expansion
-- statement:
--   Definitions and structural lemmas for Lubin Tate Period Galois Expansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTatePeriodGaloisExpansion.lean

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_d7.hex_59.Thm_GlobalTheory_AinfK_frobq_bijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LTOmega
section General
open GlobalTheory.Per.AinfComplete
variable {A : Type} [CommRing A] {P : A} {l f : ℕ} [Fact l.Prime]
end General
section Series
open PowerSeries
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
end Series
section Core
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Prism GlobalTheory.AinfK GlobalTheory.LTTilt GlobalTheory.PZ GlobalTheory.Per.AinfComplete
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} {π : ↥(OL K)}
def frobE (K : FinExt l) : AK K ≃+* AK K := RingEquiv.ofBijective (frobq K).toRingHom (frobq_bijective K)
end Core
end GlobalTheory.LTOmega


