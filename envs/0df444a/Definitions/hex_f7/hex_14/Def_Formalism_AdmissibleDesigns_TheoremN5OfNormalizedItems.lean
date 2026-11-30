-- Prove2me | Definitions.hex_f7.hex_14.Def_Formalism_AdmissibleDesigns_TheoremN5OfNormalizedItems
-- name    : Formalism_AdmissibleDesigns_TheoremN5OfNormalizedItems
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:43:32.335541+00:00
-- url     : https://prove2.me/theorems/f714b767-9833-5289-8c21-10e9a213eed3
-- title:
--   Theorem N5 Of Normalized Items
-- statement:
--   Definitions and structural lemmas for Theorem N5 Of Normalized Items, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/TheoremN5OfNormalizedItems.lean

import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions.N Topology
namespace Formalism.MainNotions.N.K.Norm
section Adic
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
  [IsTopologicalRing O]
end Adic
section Rec
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
end Rec
end Formalism.MainNotions.N.K.Norm


