-- Prove2me | Definitions.hex_56.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_Adm3OfExtension
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_Adm3OfExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T20:33:10.224139+00:00
-- url     : https://prove2.me/theorems/56aa286d-5f7f-5024-84fa-ad1ba800af04
-- title:
--   Adm3 Of Extension
-- statement:
--   Definitions and structural lemmas for Adm3 Of Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/Adm3OfExtension.lean

import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j) (i : ℕ)
  (η : (recB h.toLawsCore).Cusp j (wEt D j i))
def EtCusp : Prop := η ≠ 0 ∧ (recPJ h j hj).NonZeroComp _ η
def EtVal : Prop :=
  ∀ la (y : (recPJ h j hj).Pt la),
    ((2 * i * (recPJ h j hj).phiC la y : ℝ) : EReal) ≤ (recPJ h j hj).vAt la y ((recPJ h j hj).inc _ η)
def EtSup (P : ℝ) : Prop := ∀ σ, Real.log ((recB h.toLawsCore).supN j _ σ η) / i ≤ P
variable (P : ℝ) (Arch : ∀ j i, (recB h.toLawsCore).Cusp j (wEt D j i) → Prop)
def ETEx : Prop :=
  ∀ j (h1 : 1 ≤ j) (h2 : j < D.R.m), ∃ i : ℕ, 0 < i ∧ ∃ η : (recB h.toLawsCore).Cusp j (wEt D j i),
    EtCusp h j ⟨h1, h2.le⟩ i η ∧ EtVal h j ⟨h1, h2.le⟩ i η ∧ EtSup h j i η P ∧ Arch j i η
variable {h P Arch}
def etI (e : ETEx h P Arch) (j : ℕ) (h1 : 1 ≤ j) (h2 : j < D.R.m) : ℕ := (e j h1 h2).choose
def etF (e : ETEx h P Arch) (j : ℕ) (h1 : 1 ≤ j) (h2 : j < D.R.m) :
    (recB h.toLawsCore).Cusp j (wEt D j (etI e j h1 h2)) :=
  (e j h1 h2).choose_spec.2.choose
end Formalism.L2.Pj


