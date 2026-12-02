-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.Tset_ne_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T17:25:39.668816+00:00
-- url     : https://prove2.me/submissions/c8bff995-a9c7-4a82-b79b-2ca9ad2d85a0

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_92.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CombinatorialCechAcyclic
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_95.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetSystemInjectiveExtensionStatement
import Definitions.hex_09.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetSystemScalarTowerExtStatement
import Definitions.hex_ec.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PmExactnessOfExPStatement
import Definitions.hex_c6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExPOfCompatibleEquivStatement
import Definitions.hex_a6.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormsBasisStatement
import Definitions.hex_58.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeFormsMapInjectiveStatement
import Definitions.hex_f9.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpanStatement
import Definitions.hex_60.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormInRelativeImageStatement
import Definitions.hex_2b.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartEmptyBaseChangeStatement
import Definitions.hex_b3.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartSingletonBaseChangeStatement
import Definitions.hex_1a.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartExtendBaseChangeStatement
import Definitions.hex_1a.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartBaseChangeMapUniqueStatement
import Definitions.hex_45.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartFormsBaseChangeStatement
import Definitions.hex_52.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTheta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4
theorem _root_.solution (g : Gam n d) (D : Finset (E n d)) (h : good g D) : Tset g D ≠ Finset.univ := by
  intro hu
  have hneg : ∀ j, g (Sum.inr j) ≤ 0 := fun j => by
    have : j ∈ Tset g D := hu ▸ Finset.mem_univ j
    rcases (Finset.mem_filter.1 this).2 with h | h
    · exact h.le
    · exact h.1.le
  have : tdeg g ≤ 0 := Finset.sum_nonpos fun j _ => hneg j
  have := h.2
  omega
end GlobalTheory.CompanionTheory.SurjectionOntoH4
