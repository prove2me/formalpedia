-- Prove2me | solution 1 for Formalism.L2.Ker.KS.good_alt_ter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:44:55.642303+00:00
-- url     : https://prove2.me/submissions/66bdbeed-440e-4a35-9e0a-7efa31519e9c

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_67.hex_a4.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_RelIndexNeZeroOfNsmulMem
import Definitions.hex_b7.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_NormLeOneOfRoot
import Definitions.hex_83.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_NsmulRelIdxMem
import Definitions.hex_f8.hex_f8.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapDet
import Theorems.hex_21.hex_54.Thm_Formalism_L2_Ker_KS_good_lat
import Theorems.hex_6f.hex_0c.Thm_Formalism_L2_Ker_KS_relIdx_smul_mem_imgLat_of_mem_stdLat
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_b1.hex_0f.Thm_PI_KerExtCWork_extC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS
open Formalism.MainNotions
open Formalism.L2.Th1.H (stdLat pow4 imgLat relIdx IsIsom IsSelfDual dualLat altE)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
namespace Formalism.L2.Ker.KS
theorem _root_.solution (hsd : IsSelfDual (Formalism.L2.Th1.H.stdH B.L (Ix D)) B.latA) (p : ℕ) [hp : Fact p.Prime] (γ : IsoK D) (hγ : γ.AtP p)
    (u : (Ix D → ℂ) ≃ₗ[ℂ] (Ix D → ℂ))
    (hiso : IsIsom (Formalism.L2.Th1.H.stdH B.L (Ix D)) (Formalism.L2.Th1.H.stdH B.L (Ix D)) (u : (Ix D → ℂ) →ₗ[ℂ] (Ix D → ℂ)))
    (h2 : ¬ p ∣ relIdx (stdLat B.L (Ix D)) (imgLat (u : (Ix D → ℂ) →ₗ[ℂ] (Ix D → ℂ)) B.latA)) :
    ∀ x ∈ stdLat B.L (Ix D), Good p (stdLat B.L (Ix D))
      (extC D ((B.γ₀.g.symm.trans γ.g) : (Ix D → D.host.K) →ₗ[D.host.K] (Ix D → D.host.K)) ∘ₗ (u.symm : (Ix D → ℂ) →ₗ[ℂ] (Ix D → ℂ))) x := by
  intro x hx
  obtain ⟨z, ⟨z', hz', hzz⟩, hzx⟩ := relIdx_smul_mem_imgLat_of_mem_stdLat B hsd u hiso x hx
  obtain ⟨s, hs, hmem⟩ := good_lat B p γ hγ z' hz'
  have e1 : B.gC z' = z := hzz
  have e2 : u z = ((relIdx (stdLat B.L (Ix D)) (imgLat (u : (Ix D → ℂ) →ₗ[ℂ] (Ix D → ℂ)) B.latA) : ℕ) : ℂ) • x := hzx
  have e3 : z = ((relIdx (stdLat B.L (Ix D)) (imgLat (u : (Ix D → ℂ) →ₗ[ℂ] (Ix D → ℂ)) B.latA) : ℕ) : ℂ) • u.symm x := by
    rw [← map_smul, ← e2, LinearEquiv.symm_apply_apply]
  refine ⟨s * relIdx (stdLat B.L (Ix D)) (imgLat (u : (Ix D → ℂ) →ₗ[ℂ] (Ix D → ℂ)) B.latA),
    fun h => (hp.out.dvd_mul.1 h).elim hs h2, ?_⟩
  have e4 : (extC D ((B.γ₀.g.symm.trans γ.g) : (Ix D → D.host.K) →ₗ[D.host.K] (Ix D → D.host.K)) ∘ₗ (B.gC : (Ix D → ℂ) →ₗ[ℂ] (Ix D → ℂ))) z'
      = extC D ((B.γ₀.g.symm.trans γ.g) : (Ix D → D.host.K) →ₗ[D.host.K] (Ix D → D.host.K)) z := by
    rw [← e1]; rfl
  rw [e4, e3, map_smul, smul_smul, ← Nat.cast_mul] at hmem
  exact hmem
end Formalism.L2.Ker.KS
