-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeStable.coeff_mul_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:52:45.680764+00:00
-- url     : https://prove2.me/submissions/5838cec2-94d8-4938-b0d9-6c8c870f5c83

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_fb.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipCMemIntegralGL
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeStable
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
attribute [local instance] GlobalTheory.CompanionTheory.SatakeStable.fintypeResidueStable
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin n) F) V}
  {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {v : V}
namespace GlobalTheory.CompanionTheory.SatakeStable
theorem _root_.solution (hU : Unit' ρ B) (hv : ∀ g ∈ integralGL F n, ρ g v = v)
    {a b : GL (Fin n) F} (ha : a ∈ integralGL F n) (hb : b ∈ integralGL F n) (g : GL (Fin n) F) :
    B v (ρ (a * g * b) v) = B v (ρ g v) := by
  have ha' : ρ a v = v := hv a ha
  have hb' : ρ b v = v := hv b hb
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hb']
  calc B v (ρ a (ρ g v)) = B (ρ a v) (ρ a (ρ g v)) := by rw [ha']
    _ = B v (ρ g v) := hU.2.2 a v (ρ g v)
end GlobalTheory.CompanionTheory.SatakeStable
