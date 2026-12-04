-- Prove2me | Definitions.hex_c6.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_AdmissibleStabilisersOfCompatibleForms
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_AdmissibleStabilisersOfCompatibleForms
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T16:19:46.775286+00:00
-- url     : https://prove2.me/theorems/c6e3c913-316b-5c28-b357-c4f6dce88690
-- title:
--   Admissible Stabilisers Of Compatible Forms
-- statement:
--   Definitions and structural lemmas for Admissible Stabilisers Of Compatible Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/AdmissibleStabilisersOfCompatibleForms.lean

import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
section Loc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {gp : Fin 2 → ℕ}
end Loc
section AdmsGL
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
end AdmsGL
section Loc2
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {gp : Fin 2 → ℕ}
end Loc2
section Tied
variable {D : D7} {u : D.what₂.Word}
end Tied
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0


