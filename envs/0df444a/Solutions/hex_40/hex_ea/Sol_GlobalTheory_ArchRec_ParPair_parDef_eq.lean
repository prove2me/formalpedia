-- Prove2me | solution 1 for GlobalTheory.ArchRec.ParPair.parDef_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:05:17.944501+00:00
-- url     : https://prove2.me/submissions/feeb7071-3f35-40cd-90c3-a507dc818b91

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_76.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteSourcePairCentredBlockParameters
import Theorems.hex_c2.hex_b7.Thm_GlobalTheory_ArchRec_ParPair_mem_al_or_de
import Theorems.hex_46.hex_a0.Thm_GlobalTheory_ArchRec_ParPair_mem_block
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
open Formalism.L2.NTheta
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.ParPair
theorem solution (D : D7) (i : Fin D.R.m) (τ : D.what₂.Tau) :
    parDef D i τ = signed (al (D.hc τ) i ++ block D.R.t ++ de (D.hc τ) i) ([] ++ []) (-(D.hc τ).e i - 1 / 2) := by
  ext ⟨x, s⟩
  simp only [parDef, signed, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
    List.mem_toFinset, List.mem_map, List.append_nil, List.mem_append, Prod.mk.injEq, List.map_nil, List.not_mem_nil,
    or_false, TPar.block, mem_block, Finset.mem_range, or_right_comm (c := _ ∈ de (D.hc τ) i), mem_al_or_de]
  constructor
  · rintro ⟨_, (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, ha, rfl⟩, rfl, rfl⟩
    · exact ⟨_, Or.inl (Or.inl ⟨a, rfl⟩), by ring, rfl⟩
    · exact ⟨_, Or.inl (Or.inr ⟨a, rfl⟩), by ring, rfl⟩
    · exact ⟨_, Or.inr ⟨a, ha, rfl⟩, by ring, rfl⟩
  · rintro ⟨_, (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, ha, rfl⟩, rfl, rfl⟩
    · exact ⟨_, Or.inl (Or.inl ⟨a, rfl⟩), by ring, rfl⟩
    · exact ⟨_, Or.inl (Or.inr ⟨a, rfl⟩), by ring, rfl⟩
    · exact ⟨_, Or.inr ⟨a, ha, rfl⟩, by ring, rfl⟩
