-- Prove2me | Definitions.hex_76.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCoboundariesAmongBlockCocyclesLe
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCoboundariesAmongBlockCocyclesLe
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T05:21:02.235787+00:00
-- url     : https://prove2.me/theorems/7661813f-ade4-4157-a89d-6be5277ee08d
-- title:
--   Length Coboundaries Among Block Cocycles Le
-- statement:
--   Definitions and structural lemmas for Length Coboundaries Among Block Cocycles Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthCoboundariesAmongBlockCocyclesLe.lean

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_57.hex_65.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MatKOSmulOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
namespace GlobalTheory.Cut.Cob
section Span
variable {D : D7} {i : D.nd.Loc} {X' : Type} {T' : Subalgebra (D.nd.O i) (X' → D.nd.O i)}
  {rep : X' → (GE D.nd →* MatN D.nd i)}
end Span
variable {D : D7} {i : D.nd.Loc} {r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))}
  {ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))} {π : D.nd.X i} {S : IdempotentChoiceData D.nd i}
end GlobalTheory.Cut.Cob


