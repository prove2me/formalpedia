-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.indep_scaled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:17:06.331177+00:00
-- url     : https://prove2.me/submissions/38d6f882-9bc6-4887-99c5-95975cc6498a

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_2c.hex_52.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsBlockMapDrop
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_AlgebraicIndependentLinearForms
import Definitions.hex_25.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericFibreLinearEquations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Top.FlDeg
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
theorem _root_.solution {F E D : Type} [Field F] [Field E] [Algebra F E] (y : Option D → E)
    (hy : AlgebraicIndependent F y) (w : F) (hw : w ≠ 0) :
    AlgebraicIndependent F (fun c => y (some c) * y none * algebraMap F E w) := by
  let f : D → MvPolynomial (Option D) F := fun c => X (some c) * X none * C w
  let L : MvPolynomial (Option D) F →ₐ[F] MvPolynomial D F :=
    aeval fun o => o.elim (C w⁻¹) X
  have hL : (L.comp (aeval f)) = AlgHom.id F _ := by
    ext c
    simp [f, L, mul_assoc, ← C_mul, hw]
  have hinj : Function.Injective (aeval f : MvPolynomial D F →ₐ[F] MvPolynomial (Option D) F) :=
    Function.LeftInverse.injective (g := L) fun p => by
      simpa using DFunLike.congr_fun hL p
  rw [algebraicIndependent_iff_injective_aeval]
  have hc : (aeval (fun c => y (some c) * y none * algebraMap F E w) : MvPolynomial D F →ₐ[F] E) =
      (aeval y).comp (aeval f) := by
    ext c
    simp [f]
  rw [hc]
  exact (algebraicIndependent_iff_injective_aeval.1 hy).comp hinj
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
