-- Prove2me | Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_NatTr0Sum
-- name    : Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_NatTr0Sum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:57:49.881853+00:00
-- url     : https://prove2.me/theorems/62ef533c-4786-5e1f-912f-e11a7637d026
-- title:
--   Nat Tr0 Sum
-- statement:
--   Definitions and structural lemmas for Nat Tr0 Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/NatTr0Sum.lean

import Definitions.hex_06.hex_cd.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_HeckeRamifiedZeroOfMatchingsAndDu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
def kU (T : Forms0 D u) (κ : T.cls0.lev.U) :
    UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) :=
  ⟨κ.1, ((T.cls0.lev.U_eq _).1 κ.2).1⟩
def hcomp (T : Forms0 D u)
    (η : UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (κ : T.cls0.lev.U)
    (μ : UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) :
    UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) :=
  η * kU T κ * μ * (kU T κ)⁻¹
end Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
end


