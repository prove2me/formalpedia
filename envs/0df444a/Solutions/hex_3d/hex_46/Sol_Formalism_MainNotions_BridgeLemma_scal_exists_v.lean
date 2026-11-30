-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.scal_exists_v
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:35:28.689134+00:00
-- url     : https://prove2.me/submissions/b39d408b-e04c-404d-8879-c3e5d3b5e486

import Definitions.hex_18.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_UnitriangularFrameLift
import Definitions.hex_52.hex_b0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdScal
import Theorems.hex_52.hex_13.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_finrank_orth_ge
import Theorems.hex_ae.hex_3d.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_finrank_orth_le
import Theorems.hex_9e.hex_71.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_mem_orth
import Theorems.hex_4b.hex_12.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_symm_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Formalism.BasicNotions Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (U : Submodule E S.V) (f : S.V) (hf : f ∉ U) :
    ∃ v, (∀ x ∈ U, S.hT v x = 0) ∧ S.hT v f ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hle : orth S U ≤ orth S (U ⊔ Submodule.span E {f}) := by
    intro v hv
    rw [p_mem_orth] at hv ⊢
    have hvf := hcon v (fun x hx => p_symm_zero S (hv x hx))
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    rw [map_add, LinearMap.add_apply, hv a ha, map_smulₛₗ, LinearMap.smul_apply, p_symm_zero S hvf, smul_zero,
      add_zero]
  have h1 := Submodule.finrank_mono hle
  have h2 := c_finrank_orth_ge U
  have h3 := c_finrank_orth_le (U ⊔ Submodule.span E {f})
  have h4 : finrank E U < finrank E (U ⊔ Submodule.span E {f} : Submodule E S.V) := by
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left ?_)
    intro h
    apply hf
    rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self f)
  omega
end Formalism.MainNotions.BridgeLemma
