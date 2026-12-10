-- Prove2me | Definitions.hex_2a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalChangeIntertwinesRationalIsometries
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalChangeIntertwinesRationalIsometries
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T14:36:42.524061+00:00
-- url     : https://prove2.me/theorems/2a743683-c14a-56e6-a7d0-86335f6e1ec3
-- title:
--   Orthonormal Change Intertwines Rational Isometries
-- statement:
--   Definitions and structural lemmas for Orthonormal Change Intertwines Rational Isometries, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OrthonormalChangeIntertwinesRationalIsometries.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
noncomputable section
namespace GlobalTheory.TwV
open scoped TensorProduct
section Alg
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N : ℕ}
end Alg
end GlobalTheory.TwV
end


