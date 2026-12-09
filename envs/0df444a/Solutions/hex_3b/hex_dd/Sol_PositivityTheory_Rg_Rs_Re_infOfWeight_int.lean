-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.Re.infOfWeight_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:39:33.912405+00:00
-- url     : https://prove2.me/submissions/9e4b97a1-c4b2-42be-be5b-7aba32555add

import Definitions.hex_c4.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_TwistedSlicesSquareIntegrable
import Definitions.hex_6e.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_Development
import Definitions.hex_dc.hex_0e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_CuspDiscrete
import Definitions.hex_c3.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BaseChangeSpehOfDiscreteSeries
import Definitions.hex_d2.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_ExhaustionRegularFiniteClause
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.Re
open GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.Rs.Re
theorem _root_.solution {n : ℕ} (lam : Formalism.BasicNotions.DomWeight n) :
    ∀ x ∈ infOfWeight lam, ∀ y ∈ infOfWeight lam, ∃ k : ℤ, x - y = k := by
  have key : ∀ z ∈ infOfWeight lam, ∃ k : ℤ, z = ((n : ℂ) - 1) / 2 + k := fun z hz => by
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨lam.w k - (k : ℕ), by push_cast; ring⟩
  intro x hx y hy
  obtain ⟨k, rfl⟩ := key x hx
  obtain ⟨l, rfl⟩ := key y hy
  exact ⟨k - l, by push_cast; ring⟩
end PositivityTheory.Rg.Rs.Re
