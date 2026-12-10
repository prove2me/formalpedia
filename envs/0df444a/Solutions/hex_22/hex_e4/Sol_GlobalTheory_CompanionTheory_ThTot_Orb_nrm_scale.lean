-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThTot.Orb.nrm_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:14:01.303607+00:00
-- url     : https://prove2.me/submissions/28a9c869-1e80-4a36-bfed-3a16f95528c7

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_64.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceConjTransposeMulSelf
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HypsSatisfiable
import Definitions.hex_a9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianIsSchwartzFunction
import Definitions.hex_19.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsClopenCompactNbhdZero
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatHatOpenAndContinuous
import Definitions.hex_d0.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitMajorant
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn GlobalTheory.CompanionTheory.ThTot
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTot GlobalTheory.CompanionTheory.ThTot.Orb
variable {D : D7}
namespace GlobalTheory.CompanionTheory.ThTot.Orb
theorem _root_.solution {m n : ℕ} (l : D.what₂.Tau → ℝ) (c : ℝ) (hc : 0 < c) (z : D.what₂.Tau → Matrix (Fin m) (Fin n) ℂ) :
    nrm (fun τ => l τ / c) z = nrm l z / c := by
  unfold nrm
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [abs_div, abs_of_pos hc]
  ring
end GlobalTheory.CompanionTheory.ThTot.Orb
