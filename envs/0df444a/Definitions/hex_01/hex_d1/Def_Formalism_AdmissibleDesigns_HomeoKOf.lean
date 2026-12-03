-- Prove2me | Definitions.hex_01.hex_d1.Def_Formalism_AdmissibleDesigns_HomeoKOf
-- name    : Formalism_AdmissibleDesigns_HomeoKOf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T18:43:38.196941+00:00
-- url     : https://prove2.me/theorems/01d1e96c-65c4-5553-b74d-70b5bbc471c7
-- title:
--   Homeo KOf
-- statement:
--   Definitions and structural lemmas for Homeo KOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/HomeoKOf.lean

import Definitions.hex_3b.hex_d5.Def_Formalism_AdmissibleDesigns_CycMatchRec
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Classical Topology
namespace Formalism.MainNotions.N.KBKa
open Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf
section HK
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω Gw O) [TopologicalSpace (FractionRing O)] [IsTopologicalAddGroup (FractionRing O)]
end HK
section Final
open NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  [TopologicalSpace (FractionRing (D.nd.O i))] [IsTopologicalAddGroup (FractionRing (D.nd.O i))]
  [ContinuousSMul (D.nd.O i) (FractionRing (D.nd.O i))] [IsDiscreteValuationRing (D.nd.O i)]
end Final
end Formalism.MainNotions.N.KBKa


