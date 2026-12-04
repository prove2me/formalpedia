-- Prove2me | solution 1 for Formalism.L2.Ker.lf_halfB_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:28:14.255306+00:00
-- url     : https://prove2.me/submissions/7693fd5d-4a88-4300-8095-9deb30e24aca

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_a6.hex_68.Thm_Formalism_L2_Ker_lf_halfB
import Theorems.hex_04.hex_22.Thm_Formalism_L2_Ker_lf_mulLat
import Theorems.hex_6e.hex_82.Thm_Formalism_L2_Ker_localization_perO_le_homAt
import Theorems.hex_7c.hex_f1.Thm_Formalism_L2_Ker_mem_twO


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
variable {X : Fields} (A : Amb X) (a b : ℕ) (Sall : Finset (HeightOneSpectrum (𝓞 X.E)))
variable {a b}
namespace Formalism.L2.Ker
theorem _root_.solution (hAA : A.AAUnit Sall) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (hN : N.FG) {c g : ℕ} (hc : 0 < c)
    (hg : 0 < g) {w : HomE X.E a b} (hw : w ∈ halfAO Sall (perO A.AA N N') g) :
    w ∈ halfBO Sall (perO A.AA N N') c ↔ w ∈ mulLat c (homAt Sall N N') := by
  have hcE : (c : X.E) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  constructor
  · intro h
    have h' := (mem_twO _ _ _ _).1 h
    have hh : (c : X.E)⁻¹ • w ∈ homAt Sall N N' := by
      intro P hP
      have e1 : expS Sall P = 1 := by unfold expS; rw [if_pos hP]
      have h2 := h' P
      rw [e1, zpow_one] at h2
      exact localization_perO_le_homAt A.AA N N' (hAA P hP) h2
    refine ⟨(c : X.E)⁻¹ • w, hh, ?_⟩
    rw [LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul X.E, smul_smul, mul_inv_cancel₀ hcE, one_smul]
  · intro h
    exact lf_halfB Sall _ g c hg hw fun Q hQ => (lf_mulLat Sall A.AA N N' hN hAA c hc h Q hQ).1
end Formalism.L2.Ker
