-- Prove2me | solution 1 for GlobalTheory.LFCompare.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:19:22.270879+00:00
-- url     : https://prove2.me/submissions/7e6b324b-b29d-4584-9af7-155f0a320ba2

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CoefficientSpaceWeights
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_8d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqZeroOfMul
import Definitions.hex_da.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIoLFRecIff
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField MvPolynomial Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.CoefficientSpaceWeights
open scoped Matrix
namespace GlobalTheory.LFCompare
theorem _root_.solution {G K V W : Type} [Monoid G] [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (io : V →ₗ[K] W) (hio : Function.Injective io) (R : G →* Module.End K W)
    (hst : ∀ g v, R g (io v) ∈ LinearMap.range io) :
    ∃ φ : G →* Module.End K V, ∀ g v, io (φ g v) = R g (io v) := by
  let f : G → Module.End K V := fun g => (LinearEquiv.ofInjective io hio).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range io) (R g ∘ₗ io) (hst g)
  have hf : ∀ g v, io (f g v) = R g (io v) := fun g v => LinearEquiv.ofInjective_symm_apply (h := hio) io _
  refine ⟨⟨⟨f, ?_⟩, fun g h => ?_⟩, hf⟩
  · ext v
    exact hio (by rw [hf, map_one]; rfl)
  · ext v
    exact hio (by rw [hf, map_mul, Module.End.mul_apply, Module.End.mul_apply, hf, hf])
end GlobalTheory.LFCompare
