-- Prove2me | Definitions.hex_22.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_LatticeLeSpanPsiImage
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_LatticeLeSpanPsiImage
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T04:08:35.232423+00:00
-- url     : https://prove2.me/theorems/229f802b-c786-5779-a0ab-82e50e211285
-- title:
--   Lattice Le Span Psi Image
-- statement:
--   Definitions and structural lemmas for Lattice Le Span Psi Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/LatticeLeSpanPsiImage.lean

import Definitions.hex_6c.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
section Span
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r]
end Span
section Xi
variable {O : Type} [CommRing O] [IsDomain O]
end Xi
section Gen
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r]
end Gen
end Formalism.MainNotions.ColumnSystems.Pf


