-- Prove2me | Definitions.hex_37.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:44:27.277444+00:00
-- url     : https://prove2.me/theorems/37f5c0c5-8ed4-57b0-b3c7-e92af0456016
-- title:
--   Smul Mem Lat Of
-- statement:
--   Definitions and structural lemmas for Smul Mem Lat Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SmulMemLatOf.lean

import Definitions.hex_3f.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IsLatticeBetween
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}
def red (F : Type) [Field F] [Algebra W F] (n : ℕ) : (Fin n → W) →ₗ[W] (Fin n → F) :=
  (Algebra.linearMap W F).compLeft (Fin n)
structure Res (π : W) (F : Type) [Field F] [Algebra W F] : Prop where
  surj : Function.Surjective (algebraMap W F)
  ker : ∀ w, algebraMap W F w = 0 ↔ π ∣ w
  ne : π ≠ 0
variable {π : W}
def toF (h : Res π F) (T : Submodule W (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := T
  add_mem' := T.add_mem
  zero_mem' := T.zero_mem
  smul_mem' := by
    intro c x hx
    obtain ⟨w, rfl⟩ := h.surj c
    rw [algebraMap_smul]
    exact T.smul_mem w hx
def LatOf (g : Matrix (Fin n) (Fin n) Qq) (U : Submodule F (Fin n → F)) : Submodule W (Fin n → Qq) :=
  (Submodule.comap (red F n) (U.restrictScalars W)).map (psi g)
variable [IsDomain W] [IsPrincipalIdealRing W] [IsFractionRing W Qq]
end Formalism.MainNotions.FormalGroupSystem.Pf.Cnt


