-- Prove2me | Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
-- name    : Formalism_LocalToGlobal_Columns_RecLevelLocT
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T08:17:46.43178+00:00
-- url     : https://prove2.me/theorems/687fd1ae-8e37-5991-bec8-09545c9a4663
-- title:
--   Rec Level Loc T
-- statement:
--   Definitions and structural lemmas for Rec Level Loc T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLocT.lean

import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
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
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
section Princ
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
end Princ
section DLat
variable {E : Type} [Field E] [NumberField E] (n : ℕ) [NeZero n]
def rll_dLat (c : E) : Submodule (𝓞 E) (Fin n → E) where
  carrier := {x | (∀ i, i ≠ lastIdx n → x i ∈ intOE E) ∧ c * x (lastIdx n) ∈ intOE E}
  zero_mem' := ⟨fun _ _ => zero_mem _, by rw [Pi.zero_apply, mul_zero]; exact zero_mem _⟩
  add_mem' := fun {a b} ha hb => ⟨fun i hi => add_mem (ha.1 i hi) (hb.1 i hi), by
    rw [Pi.add_apply, mul_add]; exact add_mem ha.2 hb.2⟩
  smul_mem' := fun s a ha => ⟨fun i hi => by
    rw [Pi.smul_apply, Algebra.smul_def]; exact mul_mem ⟨s, rfl⟩ (ha.1 i hi), by
    rw [Pi.smul_apply, Algebra.smul_def, mul_left_comm]; exact mul_mem ⟨s, rfl⟩ ha.2⟩
variable {F : Type} [Field F] [NumberField F] [Algebra F E]
end DLat
section Pi
variable {E : Type} [Field E] [NumberField E] [StarRing E] (n : ℕ) [NeZero n] (ST : Finset (Pl E))
structure BasePi (π : 𝓞 E) : Prop where
  dvd : ∀ r : 𝓞 E, (∀ P ∈ ST, r ∈ P.asIdeal) ↔ π ∣ r
  cop : IsCoprime π (cO E π)
variable {ST} {π : 𝓞 E}
end Pi
section Pi2
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E}
end Pi2
end Formalism.L2.Col


