-- Prove2me | solution 1 for GlobalTheory.T.twisted_vanishing_sections_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:15:51.937933+00:00
-- url     : https://prove2.me/submissions/ff2573f9-ce08-40e2-aa05-b0ba555adebc

import Mathlib
import Definitions.hex_68.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedVanishingSectionsSpan
import Mathlib
import Definitions.hex_4d.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerSCShortExact
import Definitions.hex_23.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedVanishingSectionsSpanStatement
import Theorems.hex_06.hex_85.Thm_GlobalTheory_CompanionTheory_GE_span_range_twist_eq_top
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Scheme.{0}} (L : ReciprocityTheory.ChartRestriction.G.Semi.LB X), L.IsLB → ∀ {k : ℕ} {P : Fin k → X.Modules} {Q K : X.Modules} (f : ∀ i, P i ⟶ Q) (ι : K ⟶ ⨁ P) (w : ι ≫ biproduct.desc f = 0), (ShortComplex.mk ι (biproduct.desc f) w).ShortExact → Subsingleton (GlobalTheory.coh (GlobalTheory.twist K L) 1) → Submodule.span Γ(X, ⊤) (⋃ i, Set.range ((GlobalTheory.Twist.map L (f i)).app ⊤)) = ⊤ := by
  first | exact @GlobalTheory.CompanionTheory.GE.span_range_twist_eq_top | exact GlobalTheory.CompanionTheory.GE.span_range_twist_eq_top | (intros; apply GlobalTheory.CompanionTheory.GE.span_range_twist_eq_top <;> assumption)
end _root_.GlobalTheory.T
