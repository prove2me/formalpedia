-- Prove2me | solution 1 for GlobalTheory.CommonScale.scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:26:44.53548+00:00
-- url     : https://prove2.me/submissions/7f0f0ece-c599-41c1-a9a3-6c86a4620b33

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_0d.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualComap
import Definitions.hex_3b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCommonScaleLatticePairsSplitPrime
import Theorems.hex_d6.hex_d4.Thm_GlobalTheory_CommonScale_conj_star
import Theorems.hex_30.hex_49.Thm_GlobalTheory_CommonScale_exists_split_one
import Theorems.hex_43.hex_81.Thm_Formalism_DivisionValues_ReductionFirst_cO_cO
import Theorems.hex_55.hex_c9.Thm_Formalism_DivisionValues_ValuationRepresentative_cO_cO
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_5a.hex_7a.Thm_PI_KLW_Unimod_add_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open Formalism.L2.Th1.H Formalism.L2.KerInert.RepComb
noncomputable section
open GlobalTheory GlobalTheory.CommonScale
namespace GlobalTheory.CommonScale
theorem _root_.solution : letI := fun D : D7 => D.host.cmStar; ∀ (D : D7) (P : HeightOneSpectrum (𝓞 D.host.E)) (SS : Finset (HeightOneSpectrum (𝓞 D.host.E))) (cl : ℕ), P ∉ SS → Formalism.L2.Col.conjPrime₂ P ∉ SS → ((cl : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal → ∀ (ι : Type) [Fintype ι] (a b : ℕ) (N : ι → Submodule (𝓞 D.host.E) (Fin a → D.host.E)) (N₀ : Submodule (𝓞 D.host.E) (Fin a → D.host.E)) (N' : ι → Submodule (𝓞 D.host.E) (Fin b → D.host.E)) (N₀' : Submodule (𝓞 D.host.E) (Fin b → D.host.E)), (∀ i, GL3Theta.EqOff D P (N i) N₀ ∧ GL3Theta.EqOff D P (N' i) N₀') → ∃ g : 𝓞 D.host.E, (∃ k : 𝓞 D.host.E, g = 1 + (cl : 𝓞 D.host.E) * k) ∧ (∀ Q ∈ SS, g ∉ Q.asIdeal) ∧ ∀ i, ((∀ x ∈ N i, g • x ∈ N₀) ∧ ∀ x ∈ N₀, g • x ∈ N i) ∧ ((∀ x ∈ N' i, g • x ∈ N₀') ∧ ∀ x ∈ N₀', g • x ∈ N' i) := by
  intro D P SS cl hP hPc hcl ι _ na nb N N₀ N' N₀' h
  choose m₁ hm₁ using fun i => (h i).1
  choose m₂ hm₂ using fun i => (h i).2
  have hle₁ : ∀ i, m₁ i ≤ ∑ i, (m₁ i + m₂ i) := fun i =>
    le_trans (Nat.le_add_right _ _) (Finset.single_le_sum (f := fun i => m₁ i + m₂ i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hle₂ : ∀ i, m₂ i ≤ ∑ i, (m₁ i + m₂ i) := fun i =>
    le_trans (Nat.le_add_left _ _) (Finset.single_le_sum (f := fun i => m₁ i + m₂ i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have cc : ∀ Q : HeightOneSpectrum (𝓞 D.host.E), Formalism.L2.Col.conjPrime₂ (Formalism.L2.Col.conjPrime₂ Q) = Q := by
    intro Q
    apply HeightOneSpectrum.ext
    ext r
    rw [Formalism.L2.Col.mem_conjP, Formalism.L2.Col.mem_conjP, Formalism.L2.Col.cO_cO]
  obtain ⟨x, hx, j, hxj, hjcl, hjQ, hjQ'⟩ := exists_split_one P.asIdeal P.isMaximal _ hcl SS
    (fun Q => Q.asIdeal) (fun Q => (Formalism.L2.Col.conjPrime₂ Q).asIdeal)
    (fun Q hQ => ⟨Q.isMaximal, fun e => hP (HeightOneSpectrum.ext e ▸ hQ)⟩)
    (fun Q hQ => ⟨(Formalism.L2.Col.conjPrime₂ Q).isMaximal, fun e => hPc (by rw [HeightOneSpectrum.ext e, cc]; exact hQ)⟩)
    (∑ i, (m₁ i + m₂ i))
  have hxQ : ∀ Q : HeightOneSpectrum (𝓞 D.host.E), j ∈ Q.asIdeal → x ∉ Q.asIdeal := fun Q hj' hx' =>
    Q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by rw [← hxj]; exact Q.asIdeal.add_mem hx' hj'))
  have hy : ((Formalism.L2.Col.cO D.host.E x : 𝓞 D.host.E) : D.host.E) = D.host.conj (x : D.host.E) :=
    conj_star D (x : D.host.E)
  refine ⟨x * Formalism.L2.Col.cO D.host.E x, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 hjcl
    have hx1 : x = 1 - (cl : 𝓞 D.host.E) * t := by rw [← ht, ← hxj]; ring
    refine ⟨-t - Formalism.L2.Col.cO D.host.E t + (cl : 𝓞 D.host.E) * t * Formalism.L2.Col.cO D.host.E t, ?_⟩
    rw [hx1, map_sub, map_one, map_mul, map_natCast]; ring
  · intro Q hQ hg
    rcases Q.isPrime.mem_or_mem hg with h1 | h1
    · exact hxQ Q (hjQ Q hQ) h1
    · exact hxQ (Formalism.L2.Col.conjPrime₂ Q) (hjQ' Q hQ) ((Formalism.L2.Col.mem_conjP Q x).2 h1)
  · intro i
    exact ⟨hm₁ i x _ hy (Ideal.pow_le_pow_right (hle₁ i) hx), hm₂ i x _ hy (Ideal.pow_le_pow_right (hle₂ i) hx)⟩
end GlobalTheory.CommonScale
