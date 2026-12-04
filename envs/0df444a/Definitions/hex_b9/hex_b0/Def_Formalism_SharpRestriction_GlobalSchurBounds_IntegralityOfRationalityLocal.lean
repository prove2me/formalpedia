-- Prove2me | Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:22:22.172652+00:00
-- url     : https://prove2.me/theorems/b9b0553f-c99d-5294-a9fc-9d514dfb0d7b
-- title:
--   Integrality Of Rationality Local
-- statement:
--   Definitions and structural lemmas for Integrality Of Rationality Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegralityOfRationalityLocal.lean

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_fc.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondCommDistinctPlaces
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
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
namespace Formalism.MainNotions.RT
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.GlobalTheoryTheory
variable (D : D7) (u : D.what₂.Word)
variable {D u} in

def ChiFin0 {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i} (T : Formalism.L2.Forms.FormsTiedSym D u Ch chOf) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ x : (T.cls 0 (Nat.zero_le _) (Or.inl rfl)).lev.U,
    ((((T.cls 0 (Nat.zero_le _) (Or.inl rfl)).lev.chi x : ℂˣ) : ℂ)) ^ n = 1 ∧
      ∃ r : D.what₂.LL, D.what₂.embLL r = (((T.cls 0 (Nat.zero_le _) (Or.inl rfl)).lev.chi x : ℂˣ) : ℂ)
def FormsTwistCompatibilityFamily : Prop :=
  ∃ (Ch : ℕ → Type) (chOf : ∀ i, (D.mem u).C.cls i → Ch i) (T : Formalism.L2.Forms.FormsTiedSym D u Ch chOf), ChiFin0 T
def FiSt0 : Prop :=
  ∀ v, ∀ φ ∈ (D.fm u).Fi 0, Uop D u 0 v φ ∈ (D.fm u).Fi 0 ∧ Dop D u 0 v φ ∈ (D.fm u).Fi 0
def CrossDia0 : Prop :=
  ∀ v v', v ≠ v' → ∀ φ ∈ (D.fm u).Fi 0, ∀ a,
    dia D u 0 v' a (Uop D u 0 v φ) = Uop D u 0 v (dia D u 0 v' a φ) ∧
    dia D u 0 v' a (Dop D u 0 v φ) = Dop D u 0 v (dia D u 0 v' a φ)
def UnfAll0 : Prop := ∀ v, Nonempty (Unf D u 0 v)
def FiSt0T : Prop := FormsTwistCompatibilityFamily D u → admS D u → HidaSetting D u → FiSt0 D u
def CrossDia0T : Prop := FormsTwistCompatibilityFamily D u → admS D u → HidaSetting D u → CrossDia0 D u
def UnfAll0T : Prop := FormsTwistCompatibilityFamily D u → admS D u → HidaSetting D u → UnfAll0 D u
def IntegralityLevelZeroUnderForms : Prop := FormsTwistCompatibilityFamily D u → admS D u → HidaSetting D u → LocalLatticeBases.HeckeIntegralLevelZero D u
variable {D u}
variable {eps : ℝ}
end Formalism.MainNotions.RT
end


