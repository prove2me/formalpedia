-- Prove2me | Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
-- name    : Formalism_LocalToGlobal_GroupLattices_Joint0
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T10:40:07.157708+00:00
-- url     : https://prove2.me/theorems/ded2d420-fdea-5a7b-9e45-a3275faa1b04
-- title:
--   Joint0
-- statement:
--   Definitions and structural lemmas for Joint0, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/Joint0.lean

import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Theorems.hex_21.hex_95.Thm_Formalism_L2_Forms_Joint_to0
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
namespace Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def FormsTiedSym.to0 {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
    (T : FormsTiedSym D u Ch chOf) : Forms0 D u where
  atT := T.atT
  cls0 := T.cls 0 (Nat.zero_le _) (Or.inl rfl)
  val0 := T.val 0 (Nat.zero_le _) (Or.inl rfl)
  gl := T.gl
  gl_K := T.gl_K
  glev0 := T.glev0
  lv0 := T.lv 0 (Nat.zero_le _)
  fMe0 := T.fMe 0 (Nat.zero_le _) (Or.inl rfl)
  fv0 := T.fv 0 (Nat.zero_le _) (Or.inl rfl)
  up_natural_level_zero := T.upN 0 (Nat.zero_le _) (Or.inl rfl)
  down_natural_level_zero := T.dnN 0 (Nat.zero_le _) (Or.inl rfl)
  norm0 := T.norm 0 (Nat.zero_le _) (Or.inl rfl)
  bw0 := T.bw 0 (Nat.zero_le _) (Or.inl rfl)
end Formalism.L2.Forms


