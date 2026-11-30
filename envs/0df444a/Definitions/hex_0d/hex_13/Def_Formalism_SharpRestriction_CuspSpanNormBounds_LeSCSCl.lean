-- Prove2me | Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T05:58:26.211082+00:00
-- url     : https://prove2.me/theorems/0d13ca07-6584-41bf-be36-cac56c4cb330
-- title:
--   Le SCSCl
-- statement:
--   Definitions and structural lemmas for Le SCSCl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LeSCSCl.lean

import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.S
open Formalism.MainNotions
variable {eps : ℝ}
def sC' (Fm : FamP eps) : ℝ := Fm.CkLow
def sCl (Fm : FamP eps) : ℝ :=
  min Fm.CfL (min Fm.Cw (min Fm.CDel (min Fm.CCount (min Fm.Ch0r Fm.Cgap))))
def sCg (Fm : FamP eps) : ℝ := Fm.CYL + 1
def sCb : ℝ := 1 / 4
def sCu : ℝ := 3
def scT : ℝ := 1 / 2
def sCT (Fm : FamP eps) : ℝ := Fm.CTu
def OwnEv (Fm : FamP eps) (P : ℝ → ℝ → ∀ x, Fm.Ix x → Prop) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, P (sC' Fm) (sCl Fm) x i
def LargeEv (Fm : FamP eps) (P : ℝ → ℝ → ∀ x, Fm.Ix x → Prop) : Prop :=
  ∃ C'₀ Cl₀ x0 : ℝ, ∀ C' ≥ C'₀, ∀ Cl ≥ Cl₀, ∀ x ≥ x0, ∀ i : Fm.Ix x, P C' Cl x i
end Formalism.MainNotions.S


