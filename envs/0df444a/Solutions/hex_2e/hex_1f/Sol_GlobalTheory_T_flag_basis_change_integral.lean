-- Prove2me | solution 1 for GlobalTheory.T.flag_basis_change_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:31:46.248226+00:00
-- url     : https://prove2.me/submissions/047fc0b5-8d55-4d4a-bb2f-189bac86764e

import Mathlib
import Definitions.hex_ff.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagBasisChangeIntegral
import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_de.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagBasisChangeIntegralStatement
import Theorems.hex_f6.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Adapted_exists_adapted


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (R : Subring K) [IsLocalRing R] (r : ℕ) (g : Fin r → Fin r → K), (∀ k : Fin r, ∃ D Ee : Fin ((k : ℕ) + 1) → Fin r → K, (∀ l i, D l i ∈ R) ∧ (∀ l i, Ee l i ∈ R) ∧ (∀ l l', ∑ i, Ee l i * D l' i = if l = l' then 1 else 0) ∧ ∀ l, D l ∈ flagStep K g ((k : ℕ) + 1)) → ∃ P : Matrix (Fin r) (Fin r) K, (∀ a b, P a b ∈ R) ∧ P.det ≠ 0 ∧ P.det⁻¹ ∈ R ∧ ∀ i, flagStep K (fun k a => P a k) i = flagStep K g i := by
  first | exact @GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted.exists_adapted | exact GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted.exists_adapted | (intros; apply GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted.exists_adapted <;> assumption)
end _root_.GlobalTheory.T
