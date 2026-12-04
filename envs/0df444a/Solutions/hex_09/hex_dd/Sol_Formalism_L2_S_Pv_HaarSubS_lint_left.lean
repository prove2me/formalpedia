-- Prove2me | solution 1 for Formalism.L2.S.Pv.HaarSubS.lint_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:21:31.339818+00:00
-- url     : https://prove2.me/submissions/2f68f5e8-5eeb-4965-bc08-554eae74caf9

import Mathlib
import Definitions.hex_75.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyInst
import Definitions.hex_01.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubS
import Definitions.hex_e9.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HJSpanLtZero
import Definitions.hex_28.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSAsm
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MeasureTheory Measure NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
namespace Formalism.L2.S.Pv.HaarSubS
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.EnergyAbs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Abs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
private theorem lintegral_comp_of_map_eq {μ : Measure G} {φ : G → G} {g : G → ℝ≥0∞} (hφ : Measurable φ) (hμ : μ.map φ = μ)
    (hg : Measurable g) : ∫⁻ x, g (φ x) ∂μ = ∫⁻ x, g x ∂μ := by
  conv_rhs => rw [← hμ]
  rw [lintegral_map hg hφ]
end Abs
section Glob
end Glob
end Formalism.L2.S.Pv.HaarSubS
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Measure NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.HaarSubS
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.EnergyAbs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
namespace Formalism.L2.S.Pv.HaarSubS
theorem _root_.solution {μN μH : Measure G} [SFinite μN] [SFinite μH] {N H : Set G} {n₀ h₀ : G}
    (hn₀ : n₀ ∈ N) (hh₀ : h₀ ∈ H) (hNl : ∀ n ∈ N, μN.map (fun x => n * x) = μN)
    (hHl : ∀ h ∈ H, μH.map (fun x => h * x) = μH)
    (hconj : ∀ h ∈ H, μN.map (fun x => h * x * h⁻¹) = μN)
    (f : G → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ n, ∫⁻ h, f (n₀ * h₀ * (n * h)) ∂μH ∂μN = ∫⁻ n, ∫⁻ h, f (n * h) ∂μH ∂μN := by
  have step1 : ∀ n, ∫⁻ h, f (n₀ * h₀ * (n * h)) ∂μH = ∫⁻ h, f (n₀ * (h₀ * n * h₀⁻¹) * h) ∂μH := by
    intro n
    have e : ∀ h, n₀ * h₀ * (n * h) = n₀ * (h₀ * n * h₀⁻¹) * (h₀ * h) := by
      intro h
      group
    simp_rw [e]
    exact lintegral_comp_of_map_eq (φ := fun x => h₀ * x) (g := fun h => f (n₀ * (h₀ * n * h₀⁻¹) * h))
      (measurable_const_mul h₀) (hHl h₀ hh₀) (hf.comp (measurable_const_mul _))
  have hm1 : Measurable fun n => ∫⁻ h, f (n₀ * n * h) ∂μH := by
    have : Measurable fun p : G × G => f (n₀ * p.1 * p.2) :=
      hf.comp ((measurable_fst.const_mul n₀).mul measurable_snd)
    exact this.lintegral_prod_right'
  have hm2 : Measurable fun n => ∫⁻ h, f (n * h) ∂μH := by
    have : Measurable fun p : G × G => f (p.1 * p.2) := hf.comp (measurable_fst.mul measurable_snd)
    exact this.lintegral_prod_right'
  calc ∫⁻ n, ∫⁻ h, f (n₀ * h₀ * (n * h)) ∂μH ∂μN
      = ∫⁻ n, ∫⁻ h, f (n₀ * (h₀ * n * h₀⁻¹) * h) ∂μH ∂μN := lintegral_congr fun n => step1 n
    _ = ∫⁻ n, ∫⁻ h, f (n₀ * n * h) ∂μH ∂μN :=
        lintegral_comp_of_map_eq (φ := fun x => h₀ * x * h₀⁻¹) (g := fun n => ∫⁻ h, f (n₀ * n * h) ∂μH)
          ((measurable_const_mul h₀).mul_const h₀⁻¹) (hconj h₀ hh₀) hm1
    _ = ∫⁻ n, ∫⁻ h, f (n * h) ∂μH ∂μN :=
        lintegral_comp_of_map_eq (φ := fun x => n₀ * x) (g := fun n => ∫⁻ h, f (n * h) ∂μH)
          (measurable_const_mul n₀) (hNl n₀ hn₀) hm2
end Formalism.L2.S.Pv.HaarSubS
