-- Prove2me | Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:48:59.860866+00:00
-- url     : https://prove2.me/theorems/2672018d-b8c5-57f3-b094-db73825e1007
-- title:
--   PDet All
-- statement:
--   Definitions and structural lemmas for PDet All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PDetAll.lean

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
section Char
variable (K : Type) [Field K] [CharZero K] {n : ℕ} (χ : GL (Fin n) K →* K)
end Char
section Single
variable (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
def chiAt (lam : ι → DomWeight n) (τ : ι) : GL (Fin n) K →* K :=
  (LinearMap.det : Module.End K (VV K lam) →* K).comp
    ((rhoK lam).comp (MonoidHom.mulSingle (fun _ : ι => GL (Fin n) K) τ))
end Single
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


