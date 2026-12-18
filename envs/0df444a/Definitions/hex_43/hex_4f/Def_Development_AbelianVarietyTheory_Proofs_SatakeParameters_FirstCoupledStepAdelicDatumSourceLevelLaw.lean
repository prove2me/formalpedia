-- Prove2me | Definitions.hex_43.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FirstCoupledStepAdelicDatumSourceLevelLaw
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_FirstCoupledStepAdelicDatumSourceLevelLaw
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T23:25:01.887435+00:00
-- url     : https://prove2.me/theorems/434f435e-0e65-5cfc-8041-6915a0ccb65b
-- title:
--   First Coupled Step Adelic Datum Source Level Law
-- statement:
--   Definitions and structural lemmas for First Coupled Step Adelic Datum Source Level Law, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FirstCoupledStepAdelicDatumSourceLevelLaw.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_3b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FirstCoupledStepLevelLocalElementsValuesStatement
import Definitions.hex_7b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsChartPointFramesMovedByLevelStatement
import Definitions.hex_47.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartBasePointAdelicRightMulLevelStatement
import Definitions.hex_56.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FirstCoupledStepCharacterAtLevelDetMulTameValuesStatement
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
namespace GlobalTheory.LevSrcCpl
section Local
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
end Local
end GlobalTheory.LevSrcCpl
namespace GlobalTheory.LevSrcCpl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.LevSrcCpl


