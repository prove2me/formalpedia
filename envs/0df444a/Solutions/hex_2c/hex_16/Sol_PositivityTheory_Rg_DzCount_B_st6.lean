-- Prove2me | solution 1 for PositivityTheory.Rg.DzCount.B.st6
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:53:52.551912+00:00
-- url     : https://prove2.me/submissions/003da394-a3b1-4120-b934-1d3d6e880fa6

import Mathlib
import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_65.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCommensuratedKO
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_2e.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_ConjTorusSubApply
import Theorems.hex_cf.hex_89.Thm_GlobalTheory_DepthZeroJac_isCompact_KOne
import Theorems.hex_cf.hex_fc.Thm_GlobalTheory_IwahoriInj_eq_zero_of_fixed
import Theorems.hex_d4.hex_ba.Thm_PositivityTheory_Rg_DzCount_B_TorusConjugationFixed_apply_mem_sup
import Theorems.hex_e3.hex_69.Thm_PositivityTheory_Rg_DzCount_B_TorusConjugationFixed_range_le_fixed
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.DzCount PositivityTheory.Rg.DzCount.B
open TorusConjugationFixed
theorem solution : St6 := by
  intro k W _ _ _ _ _ _ _ n τ hτ π ω hω j hj
  refine le_antisymm ?_ (range_le_fixed hj)
  let S : Submodule ℂ π.V := Submodule.span ℂ {x | ∃ g w, x = π.ρ g (j w)}
  have hS : ∀ g, ∀ x ∈ S, π.ρ g x ∈ S := by
    intro g x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, w, rfl⟩ := hx
      refine Submodule.subset_span ⟨g * h, w, ?_⟩
      rw [map_mul, Module.End.mul_apply]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  let U : Subrepresentation π.ρ := ⟨S, fun g _ hx => hS g _ hx⟩
  obtain ⟨w0, hw0⟩ := exists_ne (0 : W)
  have hj0 : j w0 ∈ S := Submodule.subset_span ⟨1, w0, by rw [map_one, Module.End.one_apply]⟩
  haveI := π.irr
  have hU : U = ⊤ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top U with h | h
    · exfalso
      have h0 : j w0 ∈ U.toSubmodule := hj0
      rw [h] at h0
      have h0' : j w0 = 0 := (Submodule.mem_bot ℂ).1 h0
      exact hw0 (hj.1 (by rw [h0', map_zero]))
    · exact h
  have hle : S ≤ LinearMap.range j ⊔ twKer π.ρ (KOne k (Fin n)) 1 :=
    Submodule.span_le.2 (by rintro _ ⟨g, w, rfl⟩; exact apply_mem_sup hτ hω hj g w)
  intro v hv
  have hvS : v ∈ S := by
    have h0 : v ∈ U.toSubmodule := by rw [hU]; exact Submodule.mem_top
    exact h0
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hle hvS)
  obtain ⟨w, rfl⟩ := hy
  have hzf : z ∈ fixed π.ρ (KOne k (Fin n)) := by
    have := sub_mem hv (range_le_fixed hj ⟨w, rfl⟩)
    simpa using this
  have h0 := GlobalTheory.IwahoriInj.eq_zero_of_fixed π.smooth GlobalTheory.DepthZeroJac.isCompact_KOne hzf hz
  subst h0
  rw [add_zero]
  exact ⟨w, rfl⟩
