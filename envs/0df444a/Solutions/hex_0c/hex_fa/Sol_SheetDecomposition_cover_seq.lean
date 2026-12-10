-- Prove2me | solution 1 for SheetDecomposition.cover_seq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T15:18:37.538966+00:00
-- url     : https://prove2.me/submissions/365d433d-c537-427e-9d45-ad24c4c387a9

import Definitions.hex_d5.hex_93.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBr
import Definitions.hex_3a.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUnique
import Definitions.hex_ef.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalSchemeCoordsInjectiveStatement
import Definitions.hex_35.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RingOfIntegersHomInjective
import Definitions.hex_4b.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConstantsValueOverPointStatement
import Definitions.hex_81.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicCoordsOfGenericPointStatement
import Definitions.hex_c8.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibreLatticeBaseChangeConjStatement
import Definitions.hex_60.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeLimitStatement
import Definitions.hex_1d.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultiprojectivePointsNonemptyStatement
import Definitions.hex_aa.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsGroupDictionaryStatement
import Definitions.hex_1c.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFundamentalSetStatement
import Definitions.hex_9b.hex_e8.Def_Development_WeilBound_CoreStatements_VolumeEquality_Pieces
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Limits NumberField MeasureTheory Filter Topology Polynomial Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ComplexOrder
namespace SheetDecomposition
theorem _root_.solution {α : Type} [TopologicalSpace α] [SecondCountableTopology α] (T : Set α) (P : Set α → Prop) (h0 : P ∅)
    (h : ∀ t ∈ T, ∃ V, IsOpen V ∧ t ∈ V ∧ P V) : ∃ W : ℕ → Set α, (∀ m, IsOpen (W m) ∧ P (W m)) ∧ T ⊆ ⋃ m, W m := by
  obtain ⟨S, hc, hs, he⟩ := TopologicalSpace.isOpen_sUnion_countable {V | IsOpen V ∧ P V} fun _ hV => hV.1
  obtain ⟨W, hW⟩ := (hc.insert ∅).exists_eq_range (Set.insert_nonempty _ _)
  refine ⟨W, fun m => ?_, fun t ht => ?_⟩
  · rcases (hW ▸ Set.mem_range_self m : W m ∈ insert ∅ S) with e | e
    · exact e ▸ ⟨isOpen_empty, h0⟩
    · exact hs e
  · obtain ⟨V, h1, h2, h3⟩ := h t ht
    obtain ⟨V', hV', ht'⟩ : t ∈ ⋃₀ S := he ▸ ⟨V, ⟨h1, h3⟩, h2⟩
    obtain ⟨m, rfl⟩ : V' ∈ Set.range W := hW ▸ Set.mem_insert_of_mem _ hV'
    exact Set.mem_iUnion.2 ⟨m, ht'⟩
end SheetDecomposition
