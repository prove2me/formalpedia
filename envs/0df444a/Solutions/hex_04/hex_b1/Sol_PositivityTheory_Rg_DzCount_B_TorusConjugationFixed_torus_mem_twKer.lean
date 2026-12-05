-- Prove2me | solution 1 for PositivityTheory.Rg.DzCount.B.TorusConjugationFixed.torus_mem_twKer
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:10:32.059407+00:00
-- url     : https://prove2.me/submissions/b4d64c06-e590-4498-8fa3-80d4d4f80408

import Mathlib
import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_65.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCommensuratedKO
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_2e.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_ConjTorusSubApply
import Theorems.hex_6d.hex_cd.Thm_GlobalTheory_DepthZeroJac_deep_sub_one_of_intM
import Theorems.hex_be.hex_66.Thm_GlobalTheory_DepthZeroJac_exists_lift
import Theorems.hex_c7.hex_b7.Thm_GlobalTheory_DepthZeroJac_intM_incl
import Theorems.hex_05.hex_c7.Thm_GlobalTheory_IwahoriInj_deep_one_iff
import Theorems.hex_0c.hex_98.Thm_GlobalTheory_IwahoriInj_sub_mem_twKer
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_3e.hex_07.Thm_GlobalTheory_SmGL_CuspMax_mem_unipRad_iff_entries
import Theorems.hex_56.hex_a6.Thm_GlobalTheory_SmGL_CuspMax_unipRad_ne_bot_iff
import Theorems.hex_30.hex_b8.Thm_GlobalTheory_StepData_mem_KOne
import Theorems.hex_77.hex_df.Thm_PositivityTheory_Rg_DzCount_B_TorusConjugationFixed_blk_lt_iff
import Theorems.hex_c1.hex_c9.Thm_PositivityTheory_Rg_DzCount_B_TorusConjugationFixed_conj_torus_sub_apply
import Theorems.hex_0c.hex_0b.Thm_PositivityTheory_Rg_DzCount_B_TorusConjugationFixed_deep_inv_zpow
import Theorems.hex_fa.hex_a8.Thm_PositivityTheory_Rg_DzCount_B_TorusConjugationFixed_deep_zpow
import Theorems.hex_1f.hex_cf.Thm_PositivityTheory_Rg_DzCount_B_TorusConjugationFixed_redK_incl
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
namespace GlobalTheory.DepthZeroJac
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.StepData GlobalTheory.IwahoriInj ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
section Red
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
private theorem portHelperbd877761c15b (a : GL (Fin n) 𝒪[k]) : incl k n a ∈ KO k (Fin n) := ⟨a, rfl⟩
end Red
end GlobalTheory.DepthZeroJac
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
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.DzCount PositivityTheory.Rg.DzCount.B
open PositivityTheory.Rg.DzCount.B.TorusConjugationFixed
open GlobalTheory.IwahoriInj GlobalTheory.DepthZeroJac
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem solution {τ : Representation ℂ (GL (Fin n) 𝓀[k]) W} (hτ : FinCusp τ)
    {π : Representation ℂ (GL (Fin n) k) V} {j : W →ₗ[ℂ] V} (hj : IsTypeMap τ π j)
    {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k) (a : Fin n → ℤ) (ha : ∃ i l, a i ≠ a l) (w : W) :
    π (GlobalTheory.GLDoubling.torusElt k (Fin n) ϖ a) (j w) ∈ twKer π (KOne k (Fin n)) 1 := by
  classical
  set t := GlobalTheory.GLDoubling.torusElt k (Fin n) ϖ a with ht
  set e := bl a
  obtain ⟨i1, l1, h1⟩ := ha
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ a ⟨i1, Finset.mem_univ _⟩
  have hmax : ∀ x, a x ≤ a i0 := fun x => hi0 x (Finset.mem_univ _)
  have hj0 : ∃ l0, ¬ ∀ x, a x ≤ a l0 := by
    rcases lt_or_gt_of_ne h1 with h | h
    · exact ⟨i1, fun hh => absurd (hh l1) (not_le.2 h)⟩
    · exact ⟨l1, fun hh => absurd (hh i1) (not_le.2 h)⟩
  obtain ⟨l0, hl0⟩ := hj0
  have hne : unipRad 𝓀[k] e ≠ ⊥ :=
    GlobalTheory.SmGL.CuspMax.unipRad_ne_bot_iff.2 ⟨i0, l0, (blk_lt_iff a i0 l0).2 ⟨hmax, hl0⟩⟩
  haveI := Fintype.ofFinite (unipRad 𝓀[k] e)

  have hsum : ∑ u : unipRad 𝓀[k] e, τ u w = 0 := by
    refine hτ 2 _ e hne _ fun x hx => ?_
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (⟨x, hx⟩ : unipRad 𝓀[k] e)) _ _ fun u => ?_
    rw [Equiv.coe_mulLeft]
    show _ = τ (x * (u : GL (Fin n) 𝓀[k])) w
    rw [map_mul, Module.End.mul_apply]

  have hterm : ∀ u : unipRad 𝓀[k] e, π t (j w) - π t (j (τ u w)) ∈ twKer π (KOne k (Fin n)) 1 := by
    intro u
    obtain ⟨b, hb, hb1, -⟩ := exists_lift (k := k) (Z := fun i l => (∀ x, a x ≤ a i) ∧ ¬ ∀ x, a x ≤ a l)
      (fun i m l h1 h2 => h1.2 h2.1) (u : GL (Fin n) 𝓀[k]) (fun i l h => by
        have := (GlobalTheory.SmGL.CuspMax.mem_unipRad_iff_entries.1 u.2) i l (fun h' => h ((blk_lt_iff a i l).1 h'))
        rw [Matrix.sub_apply, this, sub_self])
    have hred : τ u w = τ (redK k (Fin n) ⟨incl k n b, GlobalTheory.DepthZeroJac.portHelperbd877761c15b b⟩) w := by rw [redK_incl, hb]
    rw [hred, hj.2]
    have hK : t * incl k n b * t⁻¹ ∈ KOne k (Fin n) := by
      refine GlobalTheory.StepData.mem_KOne.2 fun i l => ?_
      rw [conj_torus_sub_apply]
      by_cases hZ : (∀ x, a x ≤ a i) ∧ ¬ ∀ x, a x ≤ a l
      · have hil : a l < a i := by
          obtain ⟨x, hx⟩ := not_forall.1 hZ.2
          exact lt_of_lt_of_le (not_le.1 hx) (hZ.1 x)
        have hint : Deep 0 (((incl k n b).val - 1) i l) := deep_sub_one_of_intM (intM_incl b) i l
        have := ((deep_zpow hϖ (a i)).mul hint).mul (deep_inv_zpow hϖ (a l))
        exact deep_one_iff.1 (this.mono (by omega))
      · rw [hb1 i l hZ]
        simp
    have : π t (π (incl k n b) (j w)) = π (t * incl k n b * t⁻¹) (π t (j w)) := by
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
    rw [this, ← neg_sub]
    exact neg_mem (sub_mem_twKer hK _)
  have hcard : (Fintype.card (unipRad 𝓀[k] e) : ℂ) • π t (j w) ∈ twKer π (KOne k (Fin n)) 1 := by
    have h2 := Submodule.sum_mem (twKer π (KOne k (Fin n)) 1) fun u (_ : u ∈ Finset.univ) => hterm u
    have h3 : ∑ u : unipRad 𝓀[k] e, π t (j (τ u w)) = 0 := by
      rw [← map_sum (π t), ← map_sum j, hsum, map_zero, map_zero]
    rw [Finset.sum_sub_distrib, h3, sub_zero, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ] at h2
    exact h2
  have hc : (Fintype.card (unipRad 𝓀[k] e) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have := Submodule.smul_mem _ (Fintype.card (unipRad 𝓀[k] e) : ℂ)⁻¹ hcard
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
