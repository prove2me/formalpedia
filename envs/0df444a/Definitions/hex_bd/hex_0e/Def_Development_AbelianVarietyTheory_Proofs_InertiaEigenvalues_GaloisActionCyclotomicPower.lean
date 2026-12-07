-- Prove2me | Definitions.hex_bd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisActionCyclotomicPower
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisActionCyclotomicPower
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T11:16:13.520508+00:00
-- url     : https://prove2.me/theorems/bd0ee346-e1cc-5148-8093-8484aa7f29f0
-- title:
--   Galois Action Cyclotomic Power
-- statement:
--   Definitions and structural lemmas for Galois Action Cyclotomic Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisActionCyclotomicPower.lean

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomEqPowFrob
import Theorems.hex_89.hex_78.Thm_GlobalTheory_BKReal_mem_resSub
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
namespace GlobalTheory.BKReal
variable (l : ℕ) [hl : Fact l.Prime] (a : ℕ) [NeZero a]
def galFq (g : GQ l) : Fq l a →+* Fq l a :=
  ((Per.σF g).comp (Fq.val l a)).codRestrict (resSub l a) fun x => by
    rw [mem_resSub, RingHom.comp_apply, ← map_pow]
    exact congrArg (Per.σF g) (mem_resSub.1 x.2)
end GlobalTheory.BKReal


