-- Prove2me | Definitions.hex_c8.hex_c6.Def_Formalism_LocalToGlobal_Columns_MemLocPOfSmul
-- name    : Formalism_LocalToGlobal_Columns_MemLocPOfSmul
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:51:58.312312+00:00
-- url     : https://prove2.me/theorems/c8c624ce-1636-51d4-9f1f-4135cc80b55c
-- title:
--   Mem Loc POf Smul
-- statement:
--   Definitions and structural lemmas for Mem Loc POf Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MemLocPOfSmul.lean

import Mathlib
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
namespace DetChrL
open Formalism.BasicNotions Formalism.L2.DIV
section L3
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
end L3
section Mat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
def matA (f : Sp E n ≃ₗ[E] Sp E n) : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F) :=
  (iA F E).mapMatrix (LinearMap.toMatrix' (f : Sp E n →ₗ[E] Sp E n))
end Mat
section Unit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
end Unit
section Bwd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
end Bwd
section Cong
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
end Cong
end DetChrL
end Formalism.L2.Col


