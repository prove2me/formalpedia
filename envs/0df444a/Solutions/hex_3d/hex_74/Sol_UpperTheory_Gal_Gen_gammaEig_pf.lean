-- Prove2me | solution 1 for UpperTheory.Gal.Gen.gammaEig_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T01:05:46.497481+00:00
-- url     : https://prove2.me/submissions/92bd7527-3663-479d-a93f-6042ff75e802

import Definitions.hex_a8.hex_31.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_StLocB
import Definitions.hex_ca.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationDetEqOne
import Definitions.hex_ed.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_GammaEig
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c1.hex_24.Thm_GlobalTheory_HenQ_ShellOp_central_mem_of_top
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_4b.hex_a3.Thm_GroundTheory_Automorphic_Spherical_eigenSubalgebra_eq_top
import Theorems.hex_b8.hex_8b.Thm_GroundTheory_Automorphic_Spherical_integral_minusculeHecke_mul
import Theorems.hex_99.hex_d1.Thm_GroundTheory_Automorphic_Spherical_sum_zonalSpherical_gMat
import Theorems.hex_96.hex_17.Thm_GroundTheory_Automorphic_Spherical_zonalSpherical_mul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical UpperTheory.Gal.Gen GLnLocal
namespace UpperTheory.Gal.Gen
theorem _root_.solution :
    UpperTheory.Gal.Gen.GammaEig := by
  intro F _ _ _ _ n _ _ μ _ z h g
  have hf : ∀ (g k : GL (Fin n) F), k ∈ integralGL F n →
      zonalSpherical μ z (g * k) = zonalSpherical μ z g :=
    fun g k hk => zonalSpherical_mul_right z g hk
  have hpos : (0 : ℝ) < μ.real ↑(integralGL F n) :=
    HeckeAlgebra.measureReal_compactOpen_pos μ (isCompact_integralGL F n) (isOpen_integralGL F n)
  have hne : ((μ.real ↑(integralGL F n) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  have hmin : ∀ r, minusculeHecke μ r ∈ eigenSubalgebra μ z (zonalSpherical μ z) hf := by
    intro r y
    rw [integral_minusculeHecke_mul hf y r, sum_zonalSpherical_gMat z r y]
    field_simp
  have htop : eigenSubalgebra μ z (zonalSpherical μ z) hf = ⊤ :=
    eigenSubalgebra_eq_top z hf (fun r _ => hmin r)
      (GlobalTheory.HenQ.ShellOp.central_mem_of_top z hf (hmin n))
  have hmem : h ∈ eigenSubalgebra μ z (zonalSpherical μ z) hf := by
    rw [htop]
    exact Algebra.mem_top
  exact hmem g
end UpperTheory.Gal.Gen
