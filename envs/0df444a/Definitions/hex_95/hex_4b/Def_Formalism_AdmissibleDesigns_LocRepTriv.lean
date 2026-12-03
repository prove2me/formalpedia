-- Prove2me | Definitions.hex_95.hex_4b.Def_Formalism_AdmissibleDesigns_LocRepTriv
-- name    : Formalism_AdmissibleDesigns_LocRepTriv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T18:43:58.313707+00:00
-- url     : https://prove2.me/theorems/954b90b2-5c9f-5224-8805-f218071a410e
-- title:
--   Loc Rep Triv
-- statement:
--   Definitions and structural lemmas for Loc Rep Triv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/LocRepTriv.lean

import Definitions.hex_da.hex_37.Def_Formalism_AdmissibleDesigns_ExistsUnrDec
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism.BasicNotions Classical
namespace Formalism.MainNotions.N.KUnr
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
section Loc
variable {O : Type} [CommRing O] [IsDomain O] {Γ : Type} [Group Γ] {M : Type} [AddCommGroup M] [Module O M]
end Loc
section Rec
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (δO : D.nd.O i)
end Rec
end Formalism.MainNotions.N.KUnr


