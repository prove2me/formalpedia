-- Prove2me | Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitVacuumEntireFactorIsThetaFunctionStandard
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitVacuumEntireFactorIsThetaFunctionStandard
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:17:42.246476+00:00
-- url     : https://prove2.me/theorems/88ad8f57-11b1-5172-bdb9-220d09a57bc0
-- title:
--   Unit Vacuum Entire Factor Is Theta Function Standard
-- statement:
--   Definitions and structural lemmas for Unit Vacuum Entire Factor Is Theta Function Standard, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitVacuumEntireFactorIsThetaFunctionStandard.lean

import Mathlib
import Definitions.hex_dc.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramAtPosDef
import Definitions.hex_7f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHermitianFormScaledCoordinateEq
import Definitions.hex_7a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalFrameCoordsOfMemTorusLatticeStatement
import Definitions.hex_77.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePointSignEqThetaLawSemicharacterStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.ThetaLawOF
end GlobalTheory.ThetaLawOF
end


