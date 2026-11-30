-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg.ptDeg_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:36:07.952124+00:00
-- url     : https://prove2.me/submissions/a9ed7610-e5e3-41e4-b0eb-0123441bd482

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_8a.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FieldIntersectionLinearDegreeOne
import Theorems.hex_15.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_LinDeg_lin_le_ker
import Theorems.hex_34.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_LinDeg_single_notMem
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_a3.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_finrank_quot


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
theorem _root_.solution [DecidableEq (Σ k, ι k)] (k₀ : K) (hK : ∀ a : K, a = k₀)
    (U : Submodule F ((Σ k, ι k) → F))
    (hd : Module.finrank F (((Σ k, ι k) → F) ⧸ U) = 1) (i : ∀ k, ι k) (hi : IsChart (lin U) i) :
    ptDeg (lin U) i = 1 := by
  set p0 : Σ k, ι k := ⟨k₀, i k₀⟩ with hp0
  set e0 : (Σ k, ι k) → F := Pi.single p0 1 with he0
  have h0 : e0 ∉ U := single_notMem (hi k₀)
  obtain ⟨l, hl, hU⟩ := Submodule.exists_le_ker_of_notMem h0
  set l' : ((Σ k, ι k) → F) →ₗ[F] F := (l e0)⁻¹ • l with hl'
  have hl1 : l' e0 = 1 := by simp [hl', inv_mul_cancel₀ hl]
  have hU' : U ≤ LinearMap.ker l' := fun u hu => by
    have : l u = 0 := hU hu
    simp [hl', this]
  have hne : U.mkQ e0 ≠ 0 := by simpa using h0
  have hq : ∀ q : Σ k, ι k, ∃ c : F, c • e0 - Pi.single q 1 ∈ U := by
    intro q
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hd (U.mkQ (Pi.single q 1))
    refine ⟨c, (Submodule.Quotient.eq U).1 ?_⟩
    change U.mkQ _ = U.mkQ _
    rw [map_smul, hc]
  have hrange : (X p0 - 1 : MRingOver F ι) ∈ chartIdeal (lin U) i :=
    Ideal.mem_sup_right (Ideal.subset_span ⟨k₀, rfl⟩)
  refine inh_finrank_quot (chartIdeal (lin U) i) (fun q => l' (Pi.single q 1)) ?_ ?_
  · refine sup_le (lin_le_ker l' hU') (Ideal.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    have hk := hK k
    subst hk
    change eval _ _ = 0
    simpa [map_sub, eval_X] using sub_eq_zero.2 hl1
  · intro q
    obtain ⟨c, hc⟩ := hq q
    have hlc : l' (Pi.single q 1) = c := by
      have : l' (c • e0 - Pi.single q 1) = 0 := hU' hc
      rw [map_sub, map_smul, hl1, smul_eq_mul, mul_one, sub_eq_zero] at this
      exact this.symm
    rw [hlc]
    have hmem : (linForm (c • e0 - Pi.single q 1) : MRingOver F ι) ∈ chartIdeal (lin U) i :=
      Ideal.mem_sup_left (linForm_mem hc)
    have heq : (X q - C c : MRingOver F ι) =
        C c * (X p0 - 1) - linForm (c • e0 - Pi.single q 1) := by
      rw [map_sub, map_smul, linForm_single, linForm_single, smul_eq_C_mul]
      ring
    rw [heq]
    exact sub_mem (Ideal.mul_mem_left _ _ hrange) hmem
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg
