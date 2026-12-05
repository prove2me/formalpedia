-- Prove2me | solution 1 for PositivityTheory.Rg.DzCount.depth_zero_count_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:00:01.057664+00:00
-- url     : https://prove2.me/submissions/79b9b619-2ede-47b4-90f8-96d415c4ba23

import Definitions.hex_ed.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_LabFinite
import Definitions.hex_32.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_EquivariantPartsOfFiniteType
import Definitions.hex_a1.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_PairingFactorsThroughPeriods
import Definitions.hex_0c.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_MemOfTameGeneratorFrobenius
import Definitions.hex_f4.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_LeviInductionForms
import Definitions.hex_95.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsUnitRho
import Definitions.hex_1a.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_ExistsMaximalStableAvoiding
import Definitions.hex_e9.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_ExistsLiftUnipotentRadical
import Definitions.hex_2e.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_ConjTorusSubApply
import Definitions.hex_5c.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_FiniteCuspidalOfIsCuspidal
import Definitions.hex_a6.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_HasCentralCharOfEquiv
import Definitions.hex_54.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_DepthZeroIntermediateHolds
import Definitions.hex_65.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCommensuratedKO
import Theorems.hex_cb.hex_68.Thm_GlobalTheory_DepthZeroJac_apply_mem_twKer_of_normalizer
import Theorems.hex_cf.hex_89.Thm_GlobalTheory_DepthZeroJac_isCompact_KOne
import Theorems.hex_c7.hex_a3.Thm_GlobalTheory_DepthZeroJac_mem_normalizer_KOne
import Theorems.hex_cf.hex_fc.Thm_GlobalTheory_IwahoriInj_eq_zero_of_fixed
import Theorems.hex_27.hex_e6.Thm_GlobalTheory_LocGL_exists_uniformizer
import Theorems.hex_e3.hex_69.Thm_PositivityTheory_Rg_DzCount_B_TorusConjugationFixed_range_le_fixed
import Theorems.hex_d5.hex_87.Thm_PositivityTheory_Rg_DzCount_B_TorusConjugationFixed_torusElt_const
import Theorems.hex_04.hex_b1.Thm_PositivityTheory_Rg_DzCount_B_TorusConjugationFixed_torus_mem_twKer
import Theorems.hex_02.hex_68.Thm_PositivityTheory_Rg_DzCount_st4
import Theorems.hex_07.hex_cf.Thm_PositivityTheory_Rg_DzCount_st5
import Theorems.hex_26.hex_bd.Thm_PositivityTheory_Rg_DzCount_st7
import Theorems.hex_c3.hex_aa.Thm_PositivityTheory_Rg_DzCount_st8a
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.DzCount.B
namespace TorusConjugationFixed
open GlobalTheory.IwahoriInj GlobalTheory.DepthZeroJac
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
theorem apply_mem_sup {τ : Representation ℂ (GL (Fin n) 𝓀[k]) W} (hτ : FinCusp τ)
    {π : Representation ℂ (GL (Fin n) k) V} {ω : kˣ →* ℂˣ} (hω : HasCentralChar π ω) {j : W →ₗ[ℂ] V}
    (hj : IsTypeMap τ π j) (g : GL (Fin n) k) (w : W) :
    π g (j w) ∈ LinearMap.range j ⊔ twKer π (KOne k (Fin n)) 1 := by
  classical
  obtain ⟨ϖ, hϖ⟩ := exists_uniformizer k
  obtain ⟨⟨a, _ha⟩, hg⟩ := GlobalTheory.UnramDoublingProof.exists_cell hϖ g
  obtain ⟨k1, h1, k2, h2, hg'⟩ := DoubleCoset.mem_doubleCoset.1 hg
  rw [hg', map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ← hj.2 ⟨k2, h2⟩]
  set w' := τ (redK k (Fin n) ⟨k2, h2⟩) w
  have hmid : π (GlobalTheory.GLDoubling.torusElt k (Fin n) ϖ a) (j w') ∈
      LinearMap.range j ⊔ twKer π (KOne k (Fin n)) 1 := by
    by_cases ha : ∃ i l, a i ≠ a l
    · exact Submodule.mem_sup_right (torus_mem_twKer hτ hj hϖ a ha w')
    · push_neg at ha
      obtain ⟨c, hc⟩ : ∃ c, a = fun _ => c := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn; exact ⟨0, funext fun i => i.elim0⟩
        · exact ⟨a ⟨0, hn⟩, funext fun i => ha i _⟩
      rw [hc, torusElt_const, hω]
      exact Submodule.mem_sup_left (Submodule.smul_mem _ _ ⟨w', rfl⟩)
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hmid
  rw [← hyz, map_add]
  obtain ⟨w'', rfl⟩ := hy
  refine add_mem (Submodule.mem_sup_left ⟨_, hj.2 ⟨k1, h1⟩ w''⟩) (Submodule.mem_sup_right ?_)
  exact apply_mem_twKer_of_normalizer (mem_normalizer_KOne h1) hz
end TorusConjugationFixed
end PositivityTheory.Rg.DzCount.B
end
end
section
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.DzCount.B
open TorusConjugationFixed
theorem st6 : St6 := by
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
end PositivityTheory.Rg.DzCount.B
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.DzCount
theorem solution : St8a := by
  exact st8a st4 st5 B.st6 st7
