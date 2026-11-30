-- Prove2me | Definitions.hex_a6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsIsomComp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsIsomComp
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T08:22:10.941908+00:00
-- url     : https://prove2.me/theorems/a67d26fa-4378-5ab0-912f-8e440283d98b
-- title:
--   Exists Is Isom Comp
-- statement:
--   Definitions and structural lemmas for Exists Is Isom Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsIsomComp.lean

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonical
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Theorems.hex_18.hex_1a.Thm_GlobalTheory_PadicComplexHost_mem_iff_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
namespace GlobalTheory.EmbConj
open GlobalTheory.PadicComplexHost
noncomputable def stdInt (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* 𝓞_ℂ_[p] :=
  ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (algebraMap ℤ_[p] (PadicAlgCl p))).codRestrict
    (𝓞_ℂ_[p]).toSubring (fun x => by
      change _ ∈ 𝓞_ℂ_[p]
      rw [mem_iff_norm, RingHom.comp_apply, ← PadicComplex.coe_eq, PadicComplex.norm_extends,
        IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p), norm_algebraMap']
      exact x.norm_le_one)
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.EmbConj


