-- Prove2me | solution 1 for GlobalTheory.T.exists_unitary_lie_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:39:19.928135+00:00
-- url     : https://prove2.me/submissions/df5b3c97-caf5-401d-8c1e-88e4eab7cb7a

import Mathlib
import Definitions.hex_5f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryLieBasis
import Mathlib
import Definitions.hex_3a.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EmbGLMemRealSU_dd53fabb718cd1c0
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_d3.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryLieBasisStatement
import Theorems.hex_a1.hex_cf.Thm_GlobalTheory_suLie_finrank_ge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (G : Matrix (Fin r) (Fin r) E), (∀ a b, cc (G a b) = G b a) → G.det ≠ 0 → ∃ e : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) E, (∀ i, (e i).trace = 0 ∧ ∀ x y, herm G (e i *ᵥ x) y + herm G x (e i *ᵥ y) = 0) ∧ LinearIndependent (maximalRealSubfield E) e := by
  first | exact @GlobalTheory.suLie_finrank_ge | exact GlobalTheory.suLie_finrank_ge | (intros; apply GlobalTheory.suLie_finrank_ge <;> assumption)
end _root_.GlobalTheory.T
