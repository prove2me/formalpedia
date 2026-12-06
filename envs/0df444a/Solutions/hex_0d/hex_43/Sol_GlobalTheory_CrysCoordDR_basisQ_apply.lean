-- Prove2me | solution 1 for GlobalTheory.CrysCoordDR.basisQ_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:46:30.336737+00:00
-- url     : https://prove2.me/submissions/19970ca8-84ed-4709-be68-afe260d7a8e7

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_d5.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineFilteredDeRhamComparisonStatement
import Definitions.hex_87.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrysLatticeBasisMemSumDeRhamFiltration

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.CrysCoordDR
variable {l : ℕ} [Fact l.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[l] V] [Module ℤ_[l] V]
  [IsScalarTower ℤ_[l] ℚ_[l] V]
namespace GlobalTheory.CrysCoordDR
theorem _root_.solution (T : Submodule ℤ_[l] V) (hT : Submodule.span ℚ_[l] (T : Set V) = ⊤) {d : ℕ}
    (b : Module.Basis (Fin d) ℤ_[l] T) (i : Fin d) : basisQ T hT b i = (b i : V) := by
  unfold basisQ
  exact Module.Basis.mk_apply _ _ _
end GlobalTheory.CrysCoordDR
