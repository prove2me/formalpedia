-- Prove2me | solution 1 for Formalism.L2.Ker.rf_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:28:35.046478+00:00
-- url     : https://prove2.me/submissions/11cf095e-43d0-43f4-a822-a0d4c92c2c5e

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_07.hex_6b.Thm_Formalism_L2_Ker_mem_of_mem_twisted_both
import Theorems.hex_58.hex_d1.Thm_Formalism_L2_Ker_twisted_mem_of_divides
import Theorems.hex_21.hex_35.Thm_Formalism_L2_Ker_exists_twisted_approximant
import Theorems.hex_67.hex_48.Thm_Formalism_L2_Ker_twisted_decomposition_sum
import Theorems.hex_75.hex_5f.Thm_Formalism_L2_Ker_rf_mem_laV
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ι : Type} [Fintype ι] [Nonempty ι] {a b : ℕ}
namespace Formalism.L2.Ker
theorem _root_.solution (emb : ι → E →+* ℂ) {δ : ℂ} (hδ : δ ≠ 0) (AA0 : Submodule (𝓞 E) E) (SS : Finset (HeightOneSpectrum (𝓞 E)))
    (hSS : ∀ P ∈ SS, conjPrime₂ P ∉ SS) (N : Submodule (𝓞 E) (Sp E a)) (N' : Submodule (𝓞 E) (Sp E b)) {c D : ℕ} (hc : 0 < c) (hD : 0 < D)
    (hcD : c ∣ D) :
    AC emb δ AA0 SS N N' D ⊓ BC emb δ AA0 SS N N' c ≤ LamC emb δ AA0 N N' ∧
    BC emb δ AA0 SS N N' c ≤ (AC emb δ AA0 SS N N' D ⊓ BC emb δ AA0 SS N N' c) ⊔ (BC emb δ AA0 SS N N' D ⊓ BC emb δ AA0 SS N N' c) ∧
    LamC emb δ AA0 N N' ⊓ AC emb δ AA0 SS N N' D ≤ AC emb δ AA0 SS N N' c ∧
    ∀ r ∈ LamC emb δ AA0 N N' ⊓ AC emb δ AA0 SS N N' c, ∃ u ∈ LamC emb δ AA0 N N' ⊓ AC emb δ AA0 SS N N' D, u - r ∈ BC emb δ AA0 SS N N' c := by
  unfold AC BC LamC halfAO halfBO
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro v ⟨⟨x, hx, rfl⟩, hv⟩
    exact (rf_mem_laV emb hδ _ x).2 (mem_of_mem_twisted_both SS _ hc hD hx ((rf_mem_laV emb hδ _ x).1 hv))
  · rintro v ⟨y, hy, rfl⟩
    obtain ⟨p, q, h1, h2, h3, h4, rfl⟩ := twisted_decomposition_sum SS hSS _ hc hD hcD hy
    refine AddSubgroup.mem_sup.2 ⟨embH emb δ p, ⟨(rf_mem_laV emb hδ _ p).2 h1, (rf_mem_laV emb hδ _ p).2 h2⟩, embH emb δ q,
      ⟨(rf_mem_laV emb hδ _ q).2 h3, (rf_mem_laV emb hδ _ q).2 h4⟩, (map_add _ _ _).symm⟩
  · rintro v ⟨⟨x, hx, rfl⟩, hv⟩
    exact (rf_mem_laV emb hδ _ x).2 (twisted_mem_of_divides SS _ hD hcD hx ((rf_mem_laV emb hδ _ x).1 hv))
  · rintro v ⟨⟨r, hr, rfl⟩, -⟩
    obtain ⟨u, hu, hu1, hu2⟩ := exists_twisted_approximant SS hSS _ hc hD hcD hr
    refine ⟨embH emb δ u, ⟨(rf_mem_laV emb hδ _ u).2 hu, (rf_mem_laV emb hδ _ u).2 hu1⟩, ?_⟩
    rw [← map_sub]
    exact (rf_mem_laV emb hδ _ _).2 hu2
end Formalism.L2.Ker
