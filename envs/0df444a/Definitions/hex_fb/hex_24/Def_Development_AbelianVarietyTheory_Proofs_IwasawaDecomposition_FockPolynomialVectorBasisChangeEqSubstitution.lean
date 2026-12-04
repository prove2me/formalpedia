-- Prove2me | Definitions.hex_fb.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorBasisChangeEqSubstitution
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorBasisChangeEqSubstitution
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T11:57:28.848322+00:00
-- url     : https://prove2.me/theorems/fb24ef30-2216-52f2-b0fb-519ba8e900ce
-- title:
--   Fock Polynomial Vector Basis Change Eq Substitution
-- statement:
--   Definitions and structural lemmas for Fock Polynomial Vector Basis Change Eq Substitution, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockPolynomialVectorBasisChangeEqSubstitution.lean

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.CompactHowe Matrix Complex
open scoped TensorProduct Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FockBaseChange
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis GlobalTheory.FockIndep
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
variable (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ)
include hψ hθ
end GlobalTheory.FockBaseChange


