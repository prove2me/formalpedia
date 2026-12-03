-- Prove2me | Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
-- name    : Formalism_LocalToGlobal_Columns_BaseLemmas
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T05:28:03.574163+00:00
-- url     : https://prove2.me/theorems/9fd87ef1-dc09-51b7-9427-6b8b2b04577b
-- title:
--   Base Lemmas
-- statement:
--   Definitions and structural lemmas for Base Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply


set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions
namespace RowPar
variable {R : Ranks} (P : HCParam R)
end RowPar
namespace RowPar
variable {R : Ranks} (P : HCParam R)
def sh (R : Ranks) : ℚ := ((R.m : ℚ) * ((R.t : ℚ) + 1)) / 2
end RowPar
namespace RowPar
variable {R : Ranks} (P : HCParam R)
def hcV (S : RowPar R) (j n : ℕ) : ℚ :=
  if n < pOf R j then S.vb n
  else if n < pOf R j + R.t then -S.eAt (j - 1) + ((R.t : ℚ) - 1) / 2 - ((n - pOf R j : ℕ) : ℚ)
  else -S.bAt (j + (n - (pOf R j + R.t)))
end RowPar
namespace Wts
variable {X : Fields} {Word : Type} {R : Ranks} (W : Wts X Word R)
variable {W}
end Wts
namespace RowPar
variable {R : Ranks} (P : HCParam R)
end RowPar
namespace Wts
variable {X : Fields} {Word : Type} {R : Ranks} (W : Wts X Word R)
end Wts
namespace Fields
variable (X : Fields)
theorem conjO_invol (x : 𝓞 X.E) : X.conjO (X.conjO x) = x := by
  apply RingOfIntegers.ext
  simp [Fields.conjO]
def conjOEquiv : 𝓞 X.E ≃+* 𝓞 X.E :=
  RingEquiv.ofRingHom X.conjO X.conjO (RingHom.ext X.conjO_invol) (RingHom.ext X.conjO_invol)
variable {X}
end Fields
namespace Primes
variable {X : Fields} {Pr : Primes X}
end Primes
end Formalism.L2.Col


