-- Prove2me | Definitions.hex_a6.hex_92.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_FirstCohomologyBoundOfBoundaryBound
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_FirstCohomologyBoundOfBoundaryBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:14:43.572428+00:00
-- url     : https://prove2.me/theorems/a6928c97-259b-557e-81c0-48a02ee02051
-- title:
--   First Cohomology Bound Of Boundary Bound
-- statement:
--   Definitions and structural lemmas for First Cohomology Bound Of Boundary Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/FirstCohomologyBoundOfBoundaryBound.lean

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_97.hex_59.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_PowComp
import Definitions.hex_91.hex_d2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NmCent
import Definitions.hex_91.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalField
import Definitions.hex_f9.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalExt
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Geo
open Polynomial NumberField IsDedekindDomain UpperTheory.ConvolutionTheory.D
open scoped TensorProduct
namespace UpperTheory.ConvolutionTheory.G
section Abstract
variable {n : ℕ}
def IntGL {R : Type} [CommRing R] (S : Subring R) (g : GL (Fin n) R) : Prop :=
  (∀ i j, g i j ∈ S) ∧ ∀ i j, (g⁻¹ : GL (Fin n) R) i j ∈ S
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
end Abstract
section Concrete
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open PositivityTheory.Rg.Tf.Loc ValuativeRel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (E) in

noncomputable def intOver (v : HeightOneSpectrum (𝓞 F)) : Subring (CompletionsOver E v) :=
  ⨅ w : PlacesOver E v, (𝒪[w.1.adicCompletion E]).comap
    (Pi.evalRingHom (fun w : PlacesOver E v => w.1.adicCompletion E) w)
noncomputable def sigLoc (σ : E ≃ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) :
    CompletionsOver E v ≃ₐ[v.adicCompletion F] CompletionsOver E v :=
  (tensorEquiv E v).symm.trans ((ext (v.adicCompletion F) σ).trans (tensorEquiv E v))
end Concrete
end UpperTheory.ConvolutionTheory.G


