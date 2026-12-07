-- Prove2me | Definitions.hex_c1.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisEqMulKisinInfTameSemidirect
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisEqMulKisinInfTameSemidirect
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:13:12.117478+00:00
-- url     : https://prove2.me/theorems/c1db5395-18af-5f0c-83b7-4d0428868592
-- title:
--   Galois Eq Mul Kisin Inf Tame Semidirect
-- statement:
--   Definitions and structural lemmas for Galois Eq Mul Kisin Inf Tame Semidirect, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisEqMulKisinInfTameSemidirect.lean

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_b8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisQlEqGaloisKPrimeMulGaloisKinftyStatement
import Definitions.hex_b9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisPowFrobeniusStatement
import Definitions.hex_59.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoversOfActionStatement
import Definitions.hex_41.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoversActionStatement
import Definitions.hex_cb.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemKummerTowerUnramifiedOfCoversOneStatement
import Definitions.hex_ac.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixingKunrMemInertiaModFieldInfStatement
import Definitions.hex_97.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisPrescribedUnramifiedKummerStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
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
namespace GlobalTheory.TameCover
section
variable {l : ℕ} [Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e] (ϖ : PiSys l e) (LL : FinExt l)
  [HasUnr a LL] [TameDescentExponentData ↥LL.1 l e a]
def actA (γ : TameGal ↥LL.1 l e a) (f : ZMod a → A ↥(OL LL) ↥LL.1) : ZMod a → A ↥(OL LL) ↥LL.1 :=
  fun τ => ⟨ringAct γ (fun σ => (f σ : PowerSeries ↥LL.1)) τ, Rot.ringAct_mem rot_A γ (fun σ => (f σ).2) τ⟩
end
end GlobalTheory.TameCover
end
namespace GlobalTheory.TameCover
end GlobalTheory.TameCover


