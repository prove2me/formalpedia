-- Prove2me | Definitions.hex_35.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HvMemOfInert
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HvMemOfInert
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T14:22:17.306796+00:00
-- url     : https://prove2.me/theorems/35e3e7c0-d20a-59a7-8383-2b676f544928
-- title:
--   Hv Mem Of Inert
-- statement:
--   Definitions and structural lemmas for Hv Mem Of Inert, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HvMemOfInert.lean

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_2e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasProdQuadExtLocalEulerFactorInvInv
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharValuesInNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
namespace GlobalTheory.EtaValues
section General
variable {L : Type} [Field L] [NumberField L]
def hv (χ : HChar L) (v : HeightOneSpectrum (𝓞 L)) : ℂ :=
  ((χ.val v : ℂˣ) : ℂ) * (((Real.sqrt (Ideal.absNorm v.asIdeal : ℝ))⁻¹ : ℝ) : ℂ)
open Classical in

def cnt (a : 𝓞 L) (v : HeightOneSpectrum (𝓞 L)) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a} : Ideal (𝓞 L))).factors
end General
end GlobalTheory.EtaValues
end
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped TensorProduct InnerProductSpace
open GlobalTheory.GalLift
namespace GlobalTheory.EtaValues
open Formalism.L2.Col
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.EtaValues
end


