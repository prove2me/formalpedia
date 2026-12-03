-- Prove2me | Definitions.hex_b7.hex_b4.Def_Formalism_AdmissibleDesigns_ExistsLx
-- name    : Formalism_AdmissibleDesigns_ExistsLx
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T18:38:41.606132+00:00
-- url     : https://prove2.me/theorems/b7b49be0-e3ce-5638-82cf-f8604d4bc8b0
-- title:
--   Exists Lx
-- statement:
--   Definitions and structural lemmas for Exists Lx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/ExistsLx.lean

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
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
namespace Formalism.MainNotions.N.KHf
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  {X' : Type} {d : Type} [Fintype d] [DecidableEq d]
  {R' : Subalgebra (D.nd.O i) (X' → Matrix d d (FractionRing (D.nd.O i)))} {Tc : Type} [CommRing Tc] [Algebra Tc R']
  (r : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* R') (χ : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* Tcˣ)
end Formalism.MainNotions.N.KHf
end


