-- Prove2me | solution 1 for GlobalTheory.SmoothForms.wordDer_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:41:43.512217+00:00
-- url     : https://prove2.me/submissions/b2efc208-b382-4c9b-992f-4c2c2c85e6e1

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_cb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSmoothLogNearOneOfIsUnitaryLieExpDataStatement
import Definitions.hex_b6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKindStatement
import Definitions.hex_61.hex_86.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommutingAlgebrasFiniteSpanStatement
import Definitions.hex_d8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLieGeneratorsRepStatement
import Definitions.hex_fb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsEnvelopingAlgHomUnitaryLieAlgebraStatement
import Definitions.hex_50.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EnvelopingMapSurjectiveStatement
import Definitions.hex_09.hex_73.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlacesStatement
import Definitions.hex_09.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryAdelicHeightCosetLeNormInfPowStatement
import Definitions.hex_2b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeightStatement
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProofStatement
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFiniteCosetsAdelicUnitaryBoundedDenominatoStatement
import Definitions.hex_9f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryReductionPolynomialHeightBoundStatement
import Definitions.hex_40.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthogonalAnisotropicFrameBoundedCMStatement
import Definitions.hex_fd.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ShortLatticeVectorBoundedSizeOfOrthogonalFrameStatement
import Definitions.hex_ab.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AnisotropicFiniteLengthsOfShortLatticeVectorStatement
import Definitions.hex_9a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthogonalFrameOfAnisotropicFiniteLengthsStatement
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Theorems.hex_ae.hex_f2.Thm_GlobalTheory_SmoothForms_isExpFam_expInf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.SmoothForms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
variable {D : D7}
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
variable {θ} {V : HSp D}
namespace GlobalTheory.SmoothForms
theorem _root_.solution (R : RealPoints θ V) {φ : GA D V → ℂ} {k : GA D V} (hk : k ∈ GfC V) (h : ∀ g, φ (g * k) = φ g)
    (l : List (LieInf V)) : ∀ g, wordDer V (expInf θ V) l φ (g * k) = wordDer V (expInf θ V) l φ g := by
  induction l with
  | nil => exact h
  | cons X l ih =>
    intro g
    change lieDer V _ X (wordDer V _ l φ) _ = lieDer V _ X (wordDer V _ l φ) _
    unfold lieDer
    congr 1
    funext t
    rw [mul_assoc, ← R.2.2.2.2.2.1 _ (isExpFam_expInf R _).1 k hk, ← mul_assoc, ih]
end GlobalTheory.SmoothForms
