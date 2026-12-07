-- Prove2me | solution 1 for GlobalTheory.MixPer.Check.splitT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T20:52:04.529549+00:00
-- url     : https://prove2.me/submissions/b47e7804-7d3e-47a1-84ab-18f620e8b8e1

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_7d.hex_87.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SymplecticAdjointInclusionZero
import Theorems.hex_2f.hex_f2.Thm_GlobalTheory_MixModel_HypDec_incAdj_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.Check
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (n : GA D T) (β : Mx D ρ T₀.rank)
  (y : Mx D S.rank ρ)
namespace GlobalTheory.MixPer.Check
theorem _root_.solution (h3 : d.pY ⬝ mt T n⁻¹ = d.pY) :
    mt T n⁻¹ ⬝ d.incAdj S y = d.incX S (xiT d n y) + d.inc0 S (ptT d S y n) + d.incAdj S y := by
  have h : d.pY ⬝ (mt T n⁻¹ ⬝ d.incAdj S y) = incA D (-D.host.xi0⁻¹) • (adj y ⬝ gA S) := by
    rw [cancel₂ h3, d.incAdj_apply, d.incY_apply, cancel₂ d.pY_jY, Matrix.one_mul]
  have h' : d.incAdj S y = d.jY ⬝ (d.pY ⬝ (mt T n⁻¹ ⬝ d.incAdj S y)) := by rw [h]; rfl
  conv_rhs => rw [d.incX_apply, d.wittDecomp_inclAnisotropicHom_apply, xiT, ptT]; arg 2; rw [h']
  rw [← Matrix.mul_assoc d.jX, ← Matrix.mul_assoc d.j0, ← Matrix.mul_assoc d.jY, ← Matrix.add_mul, ← Matrix.add_mul,
    d.sum_eq_one, Matrix.one_mul]
end GlobalTheory.MixPer.Check
