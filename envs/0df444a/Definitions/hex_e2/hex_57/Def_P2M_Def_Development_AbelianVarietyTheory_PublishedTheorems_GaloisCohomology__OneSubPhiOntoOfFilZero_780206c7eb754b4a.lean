-- Prove2me | Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T09:48:59.072163+00:00
-- url     : https://prove2.me/theorems/e257d3c3-4d4d-577e-af23-4a55a3e145aa
-- title:
--   One Sub Phi Onto Of Fil Zero
-- statement:
--   Definitions and structural lemmas for One Sub Phi Onto Of Fil Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/OneSubPhiOntoOfFilZero.lean

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_6b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLaws
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
import Definitions.hex_3f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisOneSubFrobeniusSurjective
import Theorems.hex_17.hex_bd.Thm_GlobalTheory_MemLoc_nonempty_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
namespace GlobalTheory.Published
def PhiSubOneOntoFilZero {l : ℕ} [Fact l.Prime] (C : Core l) : Prop :=
  ∀ y : Per.Bcris l, ∃ x : Per.Bcris l, C.ι x ∈ Per.FilD l 0 ∧ Per.φB l x - x = y
def FontaineBcris : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Core l),
    C.TensorInj ∧ C.PhiInj ∧ C.IotaInj ∧ C.Fund ∧ PhiSubOneOntoFilZero C ∧ C.FundOnto ∧ C.Regular
namespace FontaineBcris
variable {l : ℕ} [Fact l.Prime]
example (l : ℕ) [Fact l.Prime] : Nonempty (Core l) := nonempty_core l
end FontaineBcris
end GlobalTheory.Published


