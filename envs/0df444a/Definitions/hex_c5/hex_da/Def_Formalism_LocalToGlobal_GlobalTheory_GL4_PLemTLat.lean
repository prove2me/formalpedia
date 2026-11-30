-- Prove2me | Definitions.hex_c5.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTLat
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTLat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T09:54:21.622114+00:00
-- url     : https://prove2.me/theorems/c5da6181-dbd6-5ea4-92eb-573228803213
-- title:
--   PLem TLat
-- statement:
--   Definitions and structural lemmas for PLem TLat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTLat.lean

import Definitions.hex_7f.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTEmb
import Definitions.hex_f9.hex_b5.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTNorm
import Definitions.hex_4d.hex_95.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTGeo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Module
open scoped InnerProductSpace
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]
section Pos
variable (S : HSpace E) (hσ : ∀ (φ : E →+* ℂ) a, φ (star a) = star (φ a)) (hsig : S.SigOK) (hpos : S.IsPosDef)
include hσ hsig hpos
end Pos
section Basis
def GQ (S : HSpace E) (L : Submodule (𝓞 E) S.V) {ι : Type} [Fintype ι] (e : Basis ι ℤ L) : Matrix ι ι ℚ :=
  fun i j ↦ Algebra.trace ℚ E (S.hT (e i : S.V) (e j : S.V))
def GR (S : HSpace E) (L : Submodule (𝓞 E) S.V) {ι : Type} [Fintype ι] (e : Basis ι ℤ L) : Matrix ι ι ℝ :=
  (GQ S L e).map (Rat.castHom ℝ)
end Basis
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT


