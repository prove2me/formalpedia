-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg.degree_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:49:28.109202+00:00
-- url     : https://prove2.me/submissions/25cac950-c795-4127-b0cd-b7cceeb1f01d

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_8a.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FieldIntersectionLinearDegreeOne
import Theorems.hex_f7.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_LinDeg_X_notMem_lin
import Theorems.hex_34.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_LinDeg_single_notMem
import Theorems.hex_46.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_LinDeg_lin_sup
import Theorems.hex_88.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_LinDeg_finrank_quot_succ
import Theorems.hex_47.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_LinDeg_lin_dim
import Theorems.hex_c4.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_LinDeg_homog_linForm
import Theorems.hex_32.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_LinDeg_ptDeg_eq_one
import Theorems.hex_72.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_LinDeg_exists_single_notMem
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_70.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_cycEval_single
import Theorems.hex_80.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_divCycle_one
import Theorems.hex_41.hex_b0.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_divCycle_prime
import Theorems.hex_41.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_homog_X
import Theorems.hex_89.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_homog_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
variable {F : Type*} [Field F] {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg
theorem _root_.solution (k₀ : K) (hK : ∀ a : K, a = k₀) (J : IFamily F ι) (hJ : IsFieldIntersection J) :
    ∀ (r : ℕ) (U : Submodule F ((Σ k, ι k) → F)), IsProjVarF (lin U) r →
      J (lin U) r (fun _ _ => 1) = 1 := by
  classical
  have hcard : Fintype.card K = 1 := Fintype.card_eq_one_iff.2 ⟨k₀, hK⟩
  have hdim : ∀ (r : ℕ) (U : Submodule F ((Σ k, ι k) → F)), IsProjVarF (lin U) r →
      Module.finrank F (((Σ k, ι k) → F) ⧸ U) = r + 1 := by
    intro r U hV
    have h := hV.2
    rw [lin_dim, hcard] at h
    exact_mod_cast h
  intro r
  induction r with
  | zero =>
    intro U hV
    have hd := hdim 0 U hV
    choose i hi using hV.1.2.2
    rw [hJ.1 (lin U) _ i hV hi, ptDeg_eq_one k₀ hK U (by simpa using hd) i hi]
    rfl
  | succ r ih =>
    intro U hV
    have hd := hdim (r + 1) U hV
    obtain ⟨i0, hi0⟩ := hV.1.2.2 k₀
    set p : Σ k, ι k := ⟨k₀, i0⟩ with hp
    have he : (Pi.single p (1 : F) : (Σ k, ι k) → F) ∉ U := single_notMem hi0
    set U' := U ⊔ Submodule.span F {(Pi.single p (1 : F) : (Σ k, ι k) → F)} with hU'
    have hd' : Module.finrank F (((Σ k, ι k) → F) ⧸ U') = r + 1 := by
      have h1 : Module.finrank F (((Σ k, ι k) → F) ⧸ U') + 1 = _ := finrank_quot_succ U he
      omega
    have hsup : lin U ⊔ Ideal.span {(X p : MRingOver F ι)} = lin U' := (lin_sup U p).symm
    have hrel : IsRelevant (lin U') := by
      obtain ⟨q, hq⟩ := exists_single_notMem U' (by omega)
      obtain ⟨k', j⟩ := q
      intro k
      have hk : k = k' := (hK k).trans (hK k').symm
      subst hk
      exact ⟨j, X_notMem_lin hq⟩
    have hV' : IsProjVarF (lin U') r := by
      refine ⟨⟨inferInstance, ⟨_, ?_, rfl⟩, hrel⟩, ?_⟩
      · rintro _ ⟨c, -, rfl⟩
        exact ⟨_, homog_linForm k₀ hK c⟩
      · rw [lin_dim, hd', hcard]
    have hrat : IsRatSection (lin U) (fun _ => 1) (X p) 1 := by
      refine ⟨fun _ => 1, 0, ?_, inh_homog_one, hi0, ?_, fun k => by simp⟩
      · have := inh_homog_X (F := F) p
        have h1 : (Pi.single p.1 1 : K → ℕ) = fun _ => 1 := by
          ext k
          rw [(hK k).trans (hK p.1).symm]
          simp
        rwa [h1] at this
      · exact (Ideal.ne_top_iff_one _).1 hV.1.1.ne_top
    have hb := hJ.2 (lin U) r (fun _ _ => 1) (fun _ => 1) (X p) 1 hV hrat
    have hsn : Fin.snoc (α := fun _ => K → ℤ) (fun _ _ => (1 : ℤ)) (fun _ => 1) =
        fun (_ : Fin (r + 1)) _ => 1 := by
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
    rw [hsn] at hb
    rw [hb, ratDiv, inh_divCycle_prime (lin U) (X p) (lin U') hsup hrel, inh_divCycle_one]
    simp [Finsupp.mapRange_single, inh_cycEval_single, ih U' hV']
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg
