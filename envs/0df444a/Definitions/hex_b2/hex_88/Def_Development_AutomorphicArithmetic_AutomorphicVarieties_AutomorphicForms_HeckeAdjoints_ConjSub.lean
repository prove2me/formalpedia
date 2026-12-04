-- Prove2me | Definitions.hex_b2.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_ConjSub
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_ConjSub
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T20:18:12.196547+00:00
-- url     : https://prove2.me/theorems/b288f274-46c8-5eb5-b9f7-32d55d694b62
-- title:
--   Conj Sub
-- statement:
--   Definitions and structural lemmas for Conj Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HeckeAdjoints/ConjSub.lean

import Definitions.hex_9a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_HasPairingOfHerm
import Definitions.hex_52.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_ConjCusp
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_53.hex_4f.Thm_UpperTheory_V_Af_Gk_act_conjFn
import Theorems.hex_a6.hex_02.Thm_UpperTheory_V_Af_Gk_conjCusp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Host UpperTheory.V UpperTheory.V.TR UpperTheory.V.Af.Gk
noncomputable section
namespace UpperTheory.V.Af.Gk
variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {a : ℕ}
def conjRep (π : TR.CuspSub E a) : TR.CuspSub E a where
  V := π.V.map (conjFn E a).toLinearMap
  cusp := by rintro _ ⟨φ, hφ, rfl⟩; exact conjCusp E a φ (π.cusp φ hφ)
  stable := by
    rintro o _ ⟨φ, hφ, rfl⟩
    exact ⟨_, π.stable o φ hφ, (act_conjFn o φ).symm⟩
  ne_bot h := π.ne_bot ((Submodule.map_eq_bot_iff (e := conjFn E a)).1 h)
  irred W hW hs := by
    have h := π.irred (W.comap (conjFn E a).toLinearMap) (fun φ hφ => by
      obtain ⟨ψ, h1, h2⟩ := hW hφ
      rwa [← (conjFn E a).injective h2]) fun o φ hφ => by
      have h1 := hs o _ hφ
      change act _ (conjFn E a φ) ∈ W at h1
      rw [act_conjFn] at h1
      exact h1
    have e := Submodule.map_comap_eq_of_surjective (f := (conjFn E a).toLinearMap) (conjFn E a).surjective W
    exact h.imp (fun h => by rw [← e, h, Submodule.map_bot]) fun h => by rw [← e, h]
end UpperTheory.V.Af.Gk


