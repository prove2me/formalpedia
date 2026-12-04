-- Prove2me | solution 1 for GlobalTheory.KernelSeminorm.exists_level_multiple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:15:34.358084+00:00
-- url     : https://prove2.me/submissions/b66b946d-fd52-44bb-9f2a-18baf801739e

import Mathlib
import Definitions.hex_03.hex_8a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaKernelGrowth
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_b2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGrowthOfThetaSquareIntegrable
import Theorems.hex_0a.hex_cf.Thm_GlobalTheory_KernelSeminorm_exists_nsmul_mem
import Theorems.hex_b0.hex_80.Thm_GlobalTheory_KernelSeminorm_exists_compact_denom
import Theorems.hex_5b.hex_2f.Thm_GlobalTheory_KernelSeminorm_absFin_mul_mul_le
import Theorems.hex_a2.hex_44.Thm_GlobalTheory_KernelSeminorm_actO_nsmul
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_55.hex_cc.Thm_GlobalTheory_AdelicMatrixLattice_lattice
import Theorems.hex_5f.hex_75.Thm_GlobalTheory_AdelicU_finite_mulSupport_htFin
import Theorems.hex_ab.hex_bc.Thm_GlobalTheory_AdelicU_height_inv
import Theorems.hex_90.hex_f1.Thm_GlobalTheory_AdelicU_one_le_htOf
import Theorems.hex_fa.hex_2a.Thm_GlobalTheory_SplitScalar_exists_nsmul_mem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open scoped Topology Pointwise ENNReal NNReal TensorProduct
open GlobalTheory GlobalTheory.KernelSeminorm
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis GlobalTheory.ThetaGrowth GlobalTheory.Grow GlobalTheory.Size
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
open GlobalTheory.AdelicU Formalism.UG
namespace GlobalTheory.KernelSeminorm
theorem _root_.solution {U : AddSubgroup (WO S T)} (hU : IsOpen (U : Set (WO S T))) :
    ∃ K₀ ∈ 𝓝 (0 : WO S T), IsCompact K₀ ∧ ∃ m : ℕ, ∀ (g : GA D S) (h : GA D T), ∃ n : ℕ, 0 < n ∧
      (n : ℝ) ≤ m * (height S g * height T h) ∧ ∀ u ∈ K₀, u.map (infPart D) = 0 → actO S T g⁻¹ h⁻¹ (n • u) ∈ U := by
  obtain ⟨i1, i2, -⟩ := GlobalTheory.AdelicMatrixLattice.lattice D T S
  have hev : ∀ᶠ u in 𝓝 (0 : WO S T), ∀ i j v, absFin D.host.F v (compFin D.host.F D.host.E v (u i j)) ≤ 1 :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      ((continuous_id.matrix_elem i j).tendsto' (0 : WO S T) 0 rfl).eventually (eventually_absFin_le_one_nhds D.host.F)
  obtain ⟨K₀, h0, hsub, hK₀⟩ := LocallyCompactSpace.local_compact_nhds (X := WA T S) 0 _ hev
  obtain ⟨C, hC, hden⟩ := exists_compact_denom D.host.F D.host.E
  have hK : IsCompact (X := WA T S) (Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => C) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hC
  obtain ⟨m, hm, hmul⟩ := exists_nsmul_mem (G := WA T S) hU hK
  refine ⟨K₀, h0, hK₀, m, fun g h => ?_⟩
  have f1 := finite_mulSupport_htFin D.host.F (Formalism.L2.Theta.matHom S g)
  have f2 := finite_mulSupport_htFin D.host.F (Formalism.L2.Theta.matHom T h⁻¹)
  obtain ⟨d, hd, hdc, hz⟩ := hden (fun v => htFin D.host.F v (bc (compFin D.host.F D.host.E v) (Formalism.L2.Theta.matHom T h⁻¹)) *
    htFin D.host.F v (bc (compFin D.host.F D.host.E v) (Formalism.L2.Theta.matHom S g)))
    (fun v => one_le_mul_of_one_le_of_one_le (one_le_htOf _ _) (one_le_htOf _ _))
    ((f2.union f1).subset (Function.mulSupport_mul _ _))
  refine ⟨m * d, by positivity, ?_, fun u hu hinf => ?_⟩
  · rw [finprod_mul_distrib f2 f1] at hdc
    have h1 : (d : ℝ≥0) ≤ heightGL D.host.F (Formalism.L2.Theta.matHom T h⁻¹) * heightGL D.host.F (Formalism.L2.Theta.matHom S g) :=
      hdc.trans (mul_le_mul' (le_mul_of_one_le_left' (Finset.one_le_prod' fun _ _ => one_le_htOf _ _))
        (le_mul_of_one_le_left' (Finset.one_le_prod' fun _ _ => one_le_htOf _ _)))
    have h2 : (d : ℝ) ≤ height T h⁻¹ * height S g := by unfold GlobalTheory.Grow.height; exact_mod_cast h1
    rw [GlobalTheory.Grow.height_inv, mul_comm] at h2
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left h2 m.cast_nonneg
  · have e : actO S T g⁻¹ h⁻¹ ((m * d) • u) = m • d • actO S T g⁻¹ h⁻¹ u := by
      rw [actO_nsmul, mul_nsmul']
    rw [e]
    refine hmul _ fun k i _ j _ => hz (actO S T g⁻¹ h⁻¹ u i j) ?_ (fun v => ?_) k
    · have hv : (actO S T g⁻¹ h⁻¹ u).map (infPart D) = 0 := by
        unfold actO
        rw [Matrix.map_mul, Matrix.map_mul, hinf, Matrix.mul_zero, Matrix.zero_mul]
      exact congrFun (congrFun hv i) j
    · unfold actO
      rw [inv_inv]
      exact absFin_mul_mul_le D.host.F D.host.E (Formalism.L2.Theta.matHom T h⁻¹) (Formalism.L2.Theta.matHom S g) u v
        (fun i j => hsub hu i j v) i j
end GlobalTheory.KernelSeminorm
