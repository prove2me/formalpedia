-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKeyRes.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:51:13.301204+00:00
-- url     : https://prove2.me/submissions/61142483-acfa-461b-b71d-bb20c36b7862

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_5d.hex_2a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyRes2
import Theorems.hex_87.hex_c5.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyRes_fixed_nat
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyRes
open RowTiePKey
variable {k : Type} [Field k]
namespace Formalism.L2.FormalSeriesBounds.RowTiePKeyRes
theorem _root_.solution (p : ℕ) [Fact p.Prime] [CharP k p] (Q : k[X]) (hQ : ∀ i, Q.coeff i ^ p = Q.coeff i) :
    ∃ μ : ℤ[X], μ.map (Int.castRingHom k) = Q := by
  classical
  choose f hf using fun i => fixed_nat p (Q.coeff i) (hQ i)
  refine ⟨∑ i ∈ Q.support, Polynomial.monomial i ((f i : ℕ) : ℤ), ?_⟩
  rw [Polynomial.map_sum]
  conv_rhs => rw [Q.as_sum_support]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_monomial, hf i]
  simp
end Formalism.L2.FormalSeriesBounds.RowTiePKeyRes
