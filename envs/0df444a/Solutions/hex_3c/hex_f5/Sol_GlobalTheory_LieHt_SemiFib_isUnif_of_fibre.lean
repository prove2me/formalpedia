-- Prove2me | solution 1 for GlobalTheory.LieHt.SemiFib.isUnif_of_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:42:36.598644+00:00
-- url     : https://prove2.me/submissions/13cf2472-0226-4dc3-968a-d58dceb249e0

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_13.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLeastHermLength

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.LieHt GlobalTheory.LieHt.SemiFib
variable {K : Type} [Field K] [NumberField K] (F : SemiFib K)
namespace GlobalTheory.LieHt.SemiFib
theorem _root_.solution {s : K →+* ℂ} {Q : Out.PolAV (Sp ℂ)} {ψ : Q.A.left ⟶ F.P₀.A.left}
    {v' : Fin F.P₀.g → (epsR ℂ ⟶ Q.A)} {g : ℕ} (e : Q.g = g) (u : HolUnif Q.A Q.L g) {Hm : Matrix (Fin g) (Fin g) ℂ}
    {χ : u.Λ → ℂ} {W : Fin F.P₀.g → Fin g → ℂ} (hP : IsPolFibre s F.P₀ Q ψ) (hA : u.IsAH Hm χ)
    (hw : ∀ i, IsVecOver s ψ (F.v i) (v' i) ∧ u.IsDiff (W i) (v' i)) : F.IsUnif s u.Λ Hm W :=
  ⟨Q, e, ψ, v', u, χ, hP, rfl, hA, hw⟩
end GlobalTheory.LieHt.SemiFib
