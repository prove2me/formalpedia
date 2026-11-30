-- Prove2me | solution 1 for GlobalTheory.KZ.GaussDom.redA_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:01:45.300291+00:00
-- url     : https://prove2.me/submissions/1a513ebf-8636-4290-8701-fa7b73bab06b

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e6.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderPfA
import Definitions.hex_30.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringGaussModularFunction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.GaussDom
variable {Ω : Type} [Field Ω] (V : ValuationSubring Ω)
variable {K : Type} [Field K] [Algebra Ω K] (e : K →ₐ[Ω] HahnSeries ℚ Ω)
namespace GlobalTheory.KZ.GaussDom
theorem _root_.solution (f : intA V e) (r : ℚ) :
    (redA V e f).coeff r = IsLocalRing.residue V ⟨(e f).coeff r, (mem_intA V e f).1 f.2 r⟩ := by
  have hy : incH V ((eqvH V).symm (e.toRingHom.restrict (intA V e) (incH V).range (fun _ hx => hx) f)) = e f :=
    congrArg Subtype.val ((eqvH V).apply_symm_apply
      (e.toRingHom.restrict (intA V e) (incH V).range (fun _ hx => hx) f))
  show IsLocalRing.residue V (((eqvH V).symm _).coeff r) = _
  congr 1
  apply Subtype.ext
  rw [← incH_coeff, hy]
end GlobalTheory.KZ.GaussDom
