-- Prove2me | Definitions.hex_e7.hex_99.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepRec
-- name    : Formalism_LocalToGlobal_InertKernelTheory_DefsRepRec
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T06:13:35.712223+00:00
-- url     : https://prove2.me/theorems/e799893f-2ec1-5c50-a6c1-fde522238e42
-- title:
--   Defs Rep Rec
-- statement:
--   Definitions and structural lemmas for Defs Rep Rec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/DefsRepRec.lean

import Definitions.hex_bb.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert.RepRec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker
def DataRec {p : ℕ} [Fact p.Prime] (X : Formalism.MainNotions.FormalGroupSystem.Sys p) (D : D7) (cl : ℕ)
    (Ξ : ∀ j, X.Lt j → X.Lt (j + 1) → Formalism.L2.Col.HomE D.host.E ((X.Pj j).m + 1) ((X.Pj (j + 1)).m + 1) → ℂ) : Prop :=
  ∃ S : Finset ℕ, SNum S cl ∧ p ∉ S ∧ ∀ j La La' y, IntOff S (Ξ j La La' y)
def ClAway (p cl : ℕ) : Prop := 0 < cl ∧ ¬ p ∣ cl
def XiAway {p : ℕ} [Fact p.Prime] (X : Formalism.MainNotions.FormalGroupSystem.Sys p) (D : D7)
    (Ξ : ∀ j, X.Lt j → X.Lt (j + 1) → Formalism.L2.Col.HomE D.host.E ((X.Pj j).m + 1) ((X.Pj (j + 1)).m + 1) → ℂ) : Prop :=
  ∃ S₀ : Finset ℕ, p ∉ S₀ ∧ ∀ j La La' y, IntOff S₀ (Ξ j La La' y)
end Formalism.L2.KerInert.RepRec


