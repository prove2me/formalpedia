-- Prove2me | solution 1 for Formalism.L2.KerInert.ScalM.scalG_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:42:03.152738+00:00
-- url     : https://prove2.me/submissions/3f1c9202-9a10-4510-a6a3-334cefc8f072

import Definitions.hex_2a.hex_94.Def_Formalism_LocalToGlobal_InertKernelTheory_ScalG
import Definitions.hex_ce.hex_28.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameInt
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_fc.hex_09.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_SameChart
import Definitions.hex_dd.hex_c2.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MInvFdOfCharts
import Theorems.hex_e2.hex_25.Thm_Formalism_L2_KerInert_ScalM_qbar_zpow_mem
import Theorems.hex_54.hex_29.Thm_Formalism_L2_KerInert_ScalM_lamC_mul_mem
import Theorems.hex_f6.hex_70.Thm_Formalism_L2_KerInert_ScalM_lamC_inv_mem
import Theorems.hex_e0.hex_6a.Thm_Formalism_L2_KerInert_ScalM_lamC_zpow_mem
import Theorems.hex_8e.hex_4e.Thm_Formalism_L2_KerInert_ScalM_scalG_mem
import Theorems.hex_7e.hex_dc.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ScalM
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.PairingIndexBounds.F
variable {p : ℕ} [Fact p.Prime] {D : D7} (X : Sys p) (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (fd : FData X D)
  (χ : TaylorLogMetric.IdE D → ℂ) (muT : ℕ → (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)ˣ → ℂ)
  (lam : TaylorLogMetric.Qbar →+* ℂ_[p])
variable {X hfin fd χ muT lam}
namespace Formalism.L2.KerInert.ScalM
theorem _root_.solution (hmu : MuAlg muT) (hχ : ChiAlg χ) (hU : ChiUnitG X hfin fd χ lam) (hB : MuBdG X hfin fd muT lam) :
    KG.ScalG X hfin fd χ muT lam := by
  intro j L0 hL0 La' hLa'
  refine ⟨scalG_mem hmu hχ j L0 La', ?_⟩
  obtain ⟨hu, hu'⟩ := hU j L0 hL0 La' hLa'
  have hm1 := hmu (j + 1) (fd.dt (j + 1) La')
  have hm0 := hmu (j + 1) (fd.dt j L0)
  have ha := hχ (TaylorLogMetric.detId D (StandardLatticesGL3.stdL D _) (fd.kerN j L0))
  have ha' := hχ (TaylorLogMetric.detId D (StandardLatticesGL3.stdL D _) (fd.kerN (j + 1) La'))
  have hcf : Base.chiFac χ _ _ (fd.kerN j L0) (fd.kerN (j + 1) La') ∈ TaylorLogMetric.Qbar := by
    unfold Base.chiFac
    exact TaylorLogMetric.Qbar.mul_mem (qbar_zpow_mem ha _) (qbar_zpow_mem ha' _)
  have hcfn : ‖TaylorLogMetric.lamC lam (Base.chiFac χ _ _ (fd.kerN j L0) (fd.kerN (j + 1) La'))‖ = 1 := by
    unfold Base.chiFac
    rw [lamC_mul_mem lam (qbar_zpow_mem ha _) (qbar_zpow_mem ha' _), lamC_zpow_mem lam ha,
      lamC_zpow_mem lam ha', norm_mul, norm_zpow, norm_zpow, hu, hu', one_zpow, one_zpow, mul_one]
  have hmr : muT (j + 1) (fd.dt (j + 1) La') * (muT (j + 1) (fd.dt j L0))⁻¹ ∈ TaylorLogMetric.Qbar :=
    TaylorLogMetric.Qbar.mul_mem hm1 (TaylorLogMetric.Qbar.inv_mem hm0)
  have hexp : TaylorLogMetric.lamC lam (KG.scalG fd χ muT j L0 La') =
      TaylorLogMetric.lamC lam (muT (j + 1) (fd.dt (j + 1) La') * (muT (j + 1) (fd.dt j L0))⁻¹) *
        (TaylorLogMetric.lamC lam (Base.chiFac χ _ _ (fd.kerN j L0) (fd.kerN (j + 1) La')))⁻¹ *
        TaylorLogMetric.lamC lam (χ (TaylorLogMetric.detId D (StandardLatticesGL3.stdL D _) (fd.kerN j L0))) ^ (-(((j * (X.t + 1) / 2 : ℕ) : ℤ))) *
        TaylorLogMetric.lamC lam (χ (TaylorLogMetric.detId D (StandardLatticesGL3.stdL D _) (fd.kerN (j + 1) La'))) ^ ((((j + 1) * (X.t + 1) / 2 : ℕ) : ℤ)) := by
    unfold KG.scalG
    rw [lamC_mul_mem lam (TaylorLogMetric.Qbar.mul_mem (TaylorLogMetric.Qbar.mul_mem hmr (TaylorLogMetric.Qbar.inv_mem hcf)) (qbar_zpow_mem ha _))
        (qbar_zpow_mem ha' _),
      lamC_mul_mem lam (TaylorLogMetric.Qbar.mul_mem hmr (TaylorLogMetric.Qbar.inv_mem hcf)) (qbar_zpow_mem ha _),
      lamC_mul_mem lam hmr (TaylorLogMetric.Qbar.inv_mem hcf), lamC_inv_mem lam hcf, lamC_zpow_mem lam ha, lamC_zpow_mem lam ha']
  rw [hexp]
  have hB' := hB j L0 hL0 La' hLa'
  calc ‖(p : ℂ_[p]) ^ KG.expG X j L0 La' *
        (TaylorLogMetric.lamC lam (muT (j + 1) (fd.dt (j + 1) La') * (muT (j + 1) (fd.dt j L0))⁻¹) *
          (TaylorLogMetric.lamC lam (Base.chiFac χ _ _ (fd.kerN j L0) (fd.kerN (j + 1) La')))⁻¹ *
          TaylorLogMetric.lamC lam (χ (TaylorLogMetric.detId D (StandardLatticesGL3.stdL D _) (fd.kerN j L0))) ^ (-(((j * (X.t + 1) / 2 : ℕ) : ℤ))) *
          TaylorLogMetric.lamC lam (χ (TaylorLogMetric.detId D (StandardLatticesGL3.stdL D _) (fd.kerN (j + 1) La'))) ^ ((((j + 1) * (X.t + 1) / 2 : ℕ) : ℤ)))‖
      = ‖(p : ℂ_[p]) ^ KG.expG X j L0 La' *
          TaylorLogMetric.lamC lam (muT (j + 1) (fd.dt (j + 1) La') * (muT (j + 1) (fd.dt j L0))⁻¹)‖ := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, norm_mul, norm_mul, norm_mul, norm_inv, norm_zpow, norm_zpow, hcfn, hu, hu',
          one_zpow, one_zpow, inv_one, mul_one, mul_one, mul_one]
    _ ≤ 1 := hB'
end Formalism.L2.KerInert.ScalM
