-- Prove2me | solution 1 for GlobalTheory.LFun.IsSatVecU.of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T10:01:20.713278+00:00
-- url     : https://prove2.me/submissions/ad115a32-4fe5-4566-ac5f-96618e4b35b9

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_82.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumDosetIndSmul
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_07.hex_fc.Thm_Formalism_UG_P_isCommensurated_integral_unitary_of_unramified
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {ϖ ϖ' : L} {q : ℕ} {ρ : Representation ℂ (GU σ n) V} {x : V} {α : Fin (n / 2) → ℂˣ}
namespace GlobalTheory.LFun
namespace IsSatVecU
theorem _root_.solution (hU : IsUnramInv ϖ σ q) {ρ' : Representation ℂ (GU σ n) W}
    (f : V →ₗ[ℂ] W) (hf : ∀ g y, f (ρ g y) = ρ' g (f y)) (hi : Function.Injective f)
    (h : IsSatVecU ϖ q ρ' (f x) α) : IsSatVecU ϖ q ρ x α :=
  ⟨fun h0 => h.1 (by rw [h0, map_zero]),
    GlobalTheory.LGrp.mem_fixed.2 fun k hk => hi (by rw [hf, GlobalTheory.LGrp.mem_fixed.1 h.2.1 k hk]), fun t ht => hi (by
    rw [map_heckeVec (P.isCommensurated_integral_unitary_of_unramified hU n) ht f hf, h.2.2 t ht, map_smul])⟩
end IsSatVecU
end GlobalTheory.LFun
