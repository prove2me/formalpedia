-- Prove2me | Definitions.hex_11.hex_ff.Def_Formalism_LocalToGlobal_Columns_ReducedMatrixExtensionEntry
-- name    : Formalism_LocalToGlobal_Columns_ReducedMatrixExtensionEntry
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:32:44.633831+00:00
-- url     : https://prove2.me/theorems/11ff60fc-a116-566a-bf6e-bf4a1e62fcd3
-- title:
--   Reduced Matrix Extension Entry
-- statement:
--   Definitions and structural lemmas for Reduced Matrix Extension Entry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReducedMatrixExtensionEntry.lean

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Nat
end Nat
section Ext
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end Ext
section GrpG
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
end GrpG
end Formalism.L2.Col


