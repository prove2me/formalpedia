-- Prove2me | Definitions.hex_55.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaOfUnitVacuum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaOfUnitVacuum
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T22:43:26.528481+00:00
-- url     : https://prove2.me/theorems/55cd923e-0ee2-5836-9f8f-75620e2af505
-- title:
--   Theta Of Unit Vacuum
-- statement:
--   Definitions and structural lemmas for Theta Of Unit Vacuum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaOfUnitVacuum.lean

import Mathlib
import Definitions.hex_dc.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramAtPosDef
import Definitions.hex_71.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrT
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_7f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHermitianFormScaledCoordinateEq
import Definitions.hex_65.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalFrameCoordsOfMemTorusLattice
import Definitions.hex_b2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePointSignEqThetaLawSemicharacter
import Definitions.hex_1b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualImageOrthonormalFrameLattice
import Definitions.hex_92.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualLatticeResolutionOfIdentityStatement
import Definitions.hex_d1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitVacuumEntireFactorIsThetaMovedLattices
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
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.VacRead
open GlobalTheory.ThetaLawMoved GlobalTheory.ThetaLawOF
end GlobalTheory.VacRead
end


