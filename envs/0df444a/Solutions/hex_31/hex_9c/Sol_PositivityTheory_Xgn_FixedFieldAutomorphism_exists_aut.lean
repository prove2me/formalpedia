-- Prove2me | solution 1 for PositivityTheory.Xgn.FixedFieldAutomorphism.exists_aut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:36:12.126502+00:00
-- url     : https://prove2.me/submissions/05298835-4095-4312-9524-f03763bcd4a3

import Mathlib
import Mathlib
import Definitions.hex_11.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MemOfFixedByAutomorphisms
import Theorems.hex_29.hex_3e.Thm_PositivityTheory_Xgn_FixedFieldAutomorphism_exists_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.FixedFieldAutomorphism
open scoped Cardinal
namespace PositivityTheory.Xgn.FixedFieldAutomorphism
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] (hR : #R ≤ ℵ₀) (i j : R →+* ℂ)
    (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ g : ℂ ≃+* ℂ, ∀ r, g (i r) = j r := by
  have hC : ℵ₀ < #ℂ := by
    rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  exact @exists_equiv R ℂ ℂ _ _ _ _ _ _ i.toAlgebra j.toAlgebra
    ((@faithfulSMul_iff_algebraMap_injective R ℂ _ _ i.toAlgebra).2 hi)
    ((@faithfulSMul_iff_algebraMap_injective R ℂ _ _ j.toAlgebra).2 hj) hR hC rfl
end PositivityTheory.Xgn.FixedFieldAutomorphism
