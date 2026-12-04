-- Prove2me | solution 1 for GlobalTheory.T.family_gives_conjugate_lie_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:16:10.439135+00:00
-- url     : https://prove2.me/submissions/a77edc65-7193-4259-83aa-d0d58fca88aa

import Mathlib
import Definitions.hex_57.hex_02.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FamilyGivesConjugateLieData
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_f4.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FamilyGivesConjugateLieDataStatement
import Theorems.hex_e4.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Fam_family_conj
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (C : ACurve K) (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (F : Family C p d O), Nonempty C.I → ∃ D : ConjData C p O d, (∀ a, D.ρ a = rho F.B a) ∧ ∀ i u, u ∈ D.lie i ↔ ∀ j, C.v i ((lin (F.ψ i) 1).mulVec u j) ≤ 1 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Conj.Fam.family_conj | exact GlobalTheory.CompanionTheory.Ar.Conj.Fam.family_conj | (intros; apply GlobalTheory.CompanionTheory.Ar.Conj.Fam.family_conj <;> assumption)
end _root_.GlobalTheory.T
