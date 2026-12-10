-- Prove2me | Definitions.hex_72.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockPolynomialJetValueEqJetLinearFormRescaled
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockPolynomialJetValueEqJetLinearFormRescaled
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T11:03:15.637178+00:00
-- url     : https://prove2.me/theorems/7219f7a4-bb7d-562e-9fed-9e2acdbd6c1e
-- title:
--   Fock Polynomial Jet Value Eq Jet Linear Form Rescaled
-- statement:
--   Definitions and structural lemmas for Fock Polynomial Jet Value Eq Jet Linear Form Rescaled, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockPolynomialJetValueEqJetLinearFormRescaled.lean

import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
namespace GlobalTheory.KJInf
end GlobalTheory.KJInf
namespace GlobalTheory.KJInf
end GlobalTheory.KJInf


