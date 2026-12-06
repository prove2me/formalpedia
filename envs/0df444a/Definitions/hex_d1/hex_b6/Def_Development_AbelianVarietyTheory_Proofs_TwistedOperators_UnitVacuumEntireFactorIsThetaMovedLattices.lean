-- Prove2me | Definitions.hex_d1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitVacuumEntireFactorIsThetaMovedLattices
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitVacuumEntireFactorIsThetaMovedLattices
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T21:11:10.560426+00:00
-- url     : https://prove2.me/theorems/d1b6111b-dab6-5aab-93d8-a8bde4c808e2
-- title:
--   Unit Vacuum Entire Factor Is Theta Moved Lattices
-- statement:
--   Definitions and structural lemmas for Unit Vacuum Entire Factor Is Theta Moved Lattices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitVacuumEntireFactorIsThetaMovedLattices.lean

import Mathlib
import Definitions.hex_dc.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramAtPosDef
import Definitions.hex_71.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrT
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_7f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHermitianFormScaledCoordinateEq
import Definitions.hex_65.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalFrameCoordsOfMemTorusLattice
import Definitions.hex_b2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePointSignEqThetaLawSemicharacter
import Definitions.hex_1b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualImageOrthonormalFrameLattice
import Definitions.hex_92.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualLatticeResolutionOfIdentityStatement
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
namespace GlobalTheory.ThetaLawMoved
variable {D : D7}
section
open GlobalTheory.ThetaSignLat
end
section
open GlobalTheory.ThetaLawOF
end
end GlobalTheory.ThetaLawMoved
end


