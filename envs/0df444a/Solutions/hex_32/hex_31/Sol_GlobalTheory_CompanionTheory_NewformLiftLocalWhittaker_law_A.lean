-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker.law_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:05:59.801438+00:00
-- url     : https://prove2.me/submissions/716941e6-a9af-4cb7-8e5e-3d306ba59abc

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_93.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalWhittaker
import Theorems.hex_07.hex_12.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_loc_unique
import Theorems.hex_49.hex_6e.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_loc_mul
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_loc_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker
theorem _root_.solution (hB : B0) {φ : G2 → ℂ} {ω : HeckeCharacter ℚ}
    (hW : ∀ x g, Wh φ (uni2 x * g) = (adelicChar ℚ x : ℂ) * Wh φ g)
    (hZ : ∀ (z : Jd) g, Wh φ (dg2 z z * g) = (ω.toIdele z : ℂ) * Wh φ g)
    {v : Pl} {hh : GL (Fin 2) (Qv v) → G2} (hhl : ∀ x, IsLoc2 v x (hh x)) {g : G2} (hg : finAt v g = 1) :
    Law (localAdelicChar ℚ v) (localChar ω v) (fun y => Wh φ (g * hh y)) := by
  refine ⟨fun x y => ?_, fun z y => ?_⟩
  · obtain ⟨x', a', d', h1, -, h3, -, -⟩ := hB.2.2.2.2.2.2.2 v x 1 1
    have e : hh (uni2 x * y) = uni2 x' * hh y := loc_unique hB (hhl _) (loc_mul h1 (hhl y))
    show Wh φ (g * hh (uni2 x * y)) = _ * Wh φ (g * hh y)
    rw [e, ← mul_assoc, loc_comm hB h1 hg, mul_assoc, hW, h3]
  · obtain ⟨x', a', d', -, h2, -, h4, h5⟩ := hB.2.2.2.2.2.2.2 v 0 z z
    obtain rfl := h4 rfl
    have e : hh (dg2 z z * y) = dg2 a' a' * hh y := loc_unique hB (hhl _) (loc_mul h2 (hhl y))
    show Wh φ (g * hh (dg2 z z * y)) = _ * Wh φ (g * hh y)
    rw [e, ← mul_assoc, loc_comm hB h2 hg, mul_assoc, hZ, (h5 ω).1]
end GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker
