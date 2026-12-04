-- Prove2me | Definitions.hex_25.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdelicHermitianHyperbolicEAnisotropicEqZero
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdelicHermitianHyperbolicEAnisotropicEqZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T14:14:13.814234+00:00
-- url     : https://prove2.me/theorems/256b3eb5-c352-5975-8e8c-723f08deceb1
-- title:
--   Adelic Hermitian Hyperbolic EAnisotropic Eq Zero
-- statement:
--   Definitions and structural lemmas for Adelic Hermitian Hyperbolic EAnisotropic Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/AdelicHermitianHyperbolicEAnisotropicEqZero.lean

import Mathlib
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
namespace Formalism.L2.SG.Pf.SlabNDensePf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip Formalism.L2.SG.Pf.UnipB PIW.AdelClassFin
attribute [local instance] starRA
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Formalism.L2.SG.Pf.SlabNDensePf


