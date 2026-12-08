-- Prove2me | Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
-- name    : Formalism_LocalToGlobal_Columns_MtHeckeKv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T06:42:39.652924+00:00
-- url     : https://prove2.me/theorems/766ad14b-ed36-585f-b981-18cf1e3ced5b
-- title:
--   Mt Hecke Kv
-- statement:
--   Definitions and structural lemmas for Mt Hecke Kv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeKv.lean

import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt)
section Kv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n]
def mhlKv (v : HeightOneSpectrum (𝓞 F)) : Subgroup (UAd hc n) where
  carrier := {η | (∀ w : HeightOneSpectrum (𝓞 F), w ≠ v →
      bc (prV (E := E) w) (η : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = 1) ∧
    bc (prV (E := E) v) (η : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) ∈ stabGL (Formalism.L2.Herm.locL v (stdLat E n))}
  one_mem' := ⟨fun w _ => by rw [OneMemClass.coe_one, map_one], by rw [OneMemClass.coe_one, map_one]; exact one_mem _⟩
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨fun w hw => ?_, ?_⟩
    · rw [Subgroup.coe_mul, map_mul, ha1 w hw, hb1 w hw, mul_one]
    · rw [Subgroup.coe_mul, map_mul]; exact mul_mem ha2 hb2
  inv_mem' := by
    rintro a ⟨ha1, ha2⟩
    refine ⟨fun w hw => ?_, ?_⟩
    · rw [InvMemClass.coe_inv, map_inv, ha1 w hw, inv_one]
    · rw [InvMemClass.coe_inv, map_inv]; exact inv_mem ha2
variable {hc n}
variable (ST SG : Finset (Pl E))
end Kv
end Formalism.L2.Col


