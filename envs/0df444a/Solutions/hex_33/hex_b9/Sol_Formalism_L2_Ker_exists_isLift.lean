-- Prove2me | solution 1 for Formalism.L2.Ker.exists_isLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:00:46.837511+00:00
-- url     : https://prove2.me/submissions/8433343e-df2a-4248-b081-dc0a0ba44152

import Mathlib
import Definitions.hex_b0.hex_10.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkThind
import Definitions.hex_33.hex_e6.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_MemHalfBOEquiv
import Definitions.hex_81.hex_ee.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_MLConjTranspose
import Definitions.hex_e1.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualFourfoldCurveIdealLattice
import Definitions.hex_64.hex_66.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleEighthProof
import Definitions.hex_79.hex_9a.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkThindEq
import Theorems.hex_e5.hex_ff.Thm_Formalism_L2_Ker_homE_zero_of_aa_bot
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_b7.hex_9e.Thm_Formalism_L2_Ker_lf_exists_liftS
import Theorems.hex_fa.hex_3f.Thm_Formalism_L2_Ker_lf_isLift_of_liftS
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H
variable {X : Fields} (A : Amb X) {a b : ℕ} (S : Finset (HeightOneSpectrum (𝓞 X.E)))
  (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b))
namespace Formalism.L2.Ker
theorem _root_.solution (hLa : A.LaHyp a b S) (hN : IsSdLat N) (hN' : IsSdLat N') {c D : ℕ} (hD : 0 < D) (hcD : c ∣ D) {x : HomE X.E a b}
    (hx : x ∈ divLat D (homAt S N N')) : ∃ s, A.IsLift S N N' c x s := by
  by_cases hAA0 : A.AA = ⊥
  · refine ⟨0, ⟨⟨1, one_pos, zero_mem _⟩, ?_⟩⟩
    rw [homE_zero_of_aa_bot A S N N' hLa hN hN' hAA0 x, sub_zero]
    exact zero_mem _
  · obtain ⟨s, hs⟩ := lf_exists_liftS A S hLa.2.2.2.1 hAA0 N N' hN hN' hD hx
    exact ⟨s, lf_isLift_of_liftS A S hLa.2.2.2.1 N N' hD hcD hs⟩
end Formalism.L2.Ker
