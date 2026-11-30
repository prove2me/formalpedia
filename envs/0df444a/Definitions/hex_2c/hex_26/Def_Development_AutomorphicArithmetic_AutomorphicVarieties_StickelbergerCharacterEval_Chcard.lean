-- Prove2me | Definitions.hex_2c.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_Chcard
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_Chcard
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:26:50.038323+00:00
-- url     : https://prove2.me/theorems/2c26ac60-6bce-458a-9f4f-66970ddb8e6d
-- title:
--   Chcard
-- statement:
--   Definitions and structural lemmas for Chcard, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/Chcard.lean

import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single


set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5
def chOne {Ω : Type} [Field Ω] {Γ : Type} [CommGroup Γ] (c : Γ) :
    Ch Ω c 1 ≃ ((Γ ⧸ Subgroup.zpowers c) →* Ωˣ) where
  toFun χ := QuotientGroup.lift (Subgroup.zpowers c) χ.1 (by
    have h : χ.1 c = 1 := Units.ext (by simpa using χ.2)
    rintro _ ⟨n, rfl⟩
    simp [h])
  invFun ψ := ⟨ψ.comp (QuotientGroup.mk' _), by
    have h : (QuotientGroup.mk c : Γ ⧸ Subgroup.zpowers c) = 1 :=
      (QuotientGroup.eq_one_iff c).2 (Subgroup.mem_zpowers c)
    simp [h]⟩
  left_inv χ := Subtype.ext (MonoidHom.ext fun g => rfl)
  right_inv ψ := MonoidHom.ext fun g => by
    induction g using QuotientGroup.induction_on with
    | H g => rfl
def chMul {Ω : Type} [Field Ω] {Γ : Type} [CommGroup Γ] (c : Γ) (ε : ℤ) (χ₀ : Ch Ω c ε) :
    Ch Ω c 1 ≃ Ch Ω c ε where
  toFun χ := ⟨χ₀.1 * χ.1, by simp [χ₀.2, χ.2]⟩
  invFun χ := ⟨χ₀.1⁻¹ * χ.1, by
    have h : χ.1 c = χ₀.1 c := Units.ext (χ.2.trans χ₀.2.symm)
    simp [h]⟩
  left_inv χ := Subtype.ext (inv_mul_cancel_left _ _)
  right_inv χ := Subtype.ext (mul_inv_cancel_left _ _)


