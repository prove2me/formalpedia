-- Prove2me | Definitions.hex_ef.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeterminantIdealCharacterClassLatticeEq
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeterminantIdealCharacterClassLatticeEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T14:35:29.840488+00:00
-- url     : https://prove2.me/theorems/ef6f0f07-7252-5a81-8bb7-56f08b1d1252
-- title:
--   Determinant Ideal Character Class Lattice Eq
-- statement:
--   Definitions and structural lemmas for Determinant Ideal Character Class Lattice Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeterminantIdealCharacterClassLatticeEq.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TwV
end GlobalTheory.TwV


