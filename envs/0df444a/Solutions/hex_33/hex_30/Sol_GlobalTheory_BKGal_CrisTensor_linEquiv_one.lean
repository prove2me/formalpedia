-- Prove2me | solution 1 for GlobalTheory.BKGal.CrisTensor.linEquiv_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:40:56.200096+00:00
-- url     : https://prove2.me/submissions/c2d6f3ee-9bdc-4f05-b5ea-1c3a952009f3

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_56.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSmulMem
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinEquivApply
import Theorems.hex_6b.hex_af.Thm_GlobalTheory_BKGal_CrisTensor_linEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 10000000
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.CrisTensor
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
variable {Pl : LocPrime l}
namespace GlobalTheory.BKGal.CrisTensor
theorem _root_.solution (T : QLat LL) (eB : Pl.R.B ≃+* Per.Bcris l)
    (hz : ∀ z : ℤ_[l], eB (algebraMap ℚ_[l] Pl.R.B (z : ℚ_[l])) = algebraMap ℤ_[l] (Per.Bcris l) z)
    (x : ↥T.L.T) :
    linEquiv T eB hz ((1 : OB l ↥(OL LL)) ⊗ₜ[↥(OL LL)] x) = (x : T.V) ⊗ₜ[ℚ_[l]] (1 : Pl.R.B) := by
  rw [linEquiv_apply, Algebra.TensorProduct.one_def, addEquiv_tmul, one_smul, map_one]
end GlobalTheory.BKGal.CrisTensor
