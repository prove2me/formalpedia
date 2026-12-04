-- Prove2me | Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
-- name    : Formalism_LocalToGlobal_Columns_RecLevelLocF
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:28:39.41624+00:00
-- url     : https://prove2.me/theorems/58a81538-cb53-5ff4-b877-8073dd94c8a5
-- title:
--   Rec Level Loc F
-- statement:
--   Definitions and structural lemmas for Rec Level Loc F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLocF.lean

import Definitions.hex_f5.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelLocK
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_c2.Thm_Formalism_L2_Col_BasePi_star_ne_zero
import Theorems.hex_6e.hex_a2.Thm_Formalism_L2_Col_rll_dualV_eq
import Theorems.hex_44.hex_8f.Thm_Formalism_L2_Col_rll_mem_loc_dLat
import Theorems.hex_dd.hex_fe.Thm_Formalism_UG_P_afsplit_IE_int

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
section Fun
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h
end Fun
section Card
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
def rll_rho (P : Pl E) : 𝒪v →+ kP P where
  toFun s := resS F P ⟨afsplitIE v s.1, afsplit_IE_int v _ s.2⟩
  map_zero' := by
    have : (⟨afsplitIE v ((0 : 𝒪v) : Rv), afsplit_IE_int v _ (0 : 𝒪v).2⟩ : Formalism.L2.Herm.intAf F E) = 0 :=
      Subtype.ext (map_zero _)
    rw [this, map_zero]
  map_add' a b := by
    have : (⟨afsplitIE v ((a + b : 𝒪v) : Rv), afsplit_IE_int v _ (a + b).2⟩ : Formalism.L2.Herm.intAf F E) =
        ⟨afsplitIE v a.1, afsplit_IE_int v _ a.2⟩ + ⟨afsplitIE v b.1, afsplit_IE_int v _ b.2⟩ :=
      Subtype.ext (map_add _ _ _)
    rw [this, map_add]
variable (h : BasePi ST π)
include h
theorem rll_last_mem (x : baseDualV hc n ST v) : ιv (star pE) * x.1 (lastIdx n) ∈ 𝒪v := by
  have hx : x.1 ∈ Formalism.L2.Herm.locL v (rll_dLat n (star pE)) := by
    rw [← rll_dualV_eq hc n v h]; exact x.2
  exact ((rll_mem_loc_dLat n v _ h.star_ne_zero _).1 hx).2
def rll_psi (P : Pl E) : baseDualV hc n ST v →+ kP P where
  toFun x := rll_rho v P ⟨_, rll_last_mem hc n v h x⟩
  map_zero' := by
    have : (⟨_, rll_last_mem hc n v h 0⟩ : 𝒪v) = 0 := Subtype.ext (mul_zero _)
    rw [this, map_zero]
  map_add' a b := by
    have : (⟨_, rll_last_mem hc n v h (a + b)⟩ : 𝒪v) = ⟨_, rll_last_mem hc n v h a⟩ + ⟨_, rll_last_mem hc n v h b⟩ :=
      Subtype.ext (mul_add _ _ _)
    rw [this, map_add]
end Card
end Formalism.L2.Col


