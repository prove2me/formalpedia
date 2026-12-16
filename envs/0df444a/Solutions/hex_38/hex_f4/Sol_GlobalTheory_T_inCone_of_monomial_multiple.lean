-- Prove2me | solution 1 for GlobalTheory.T.inCone_of_monomial_multiple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:28:55.7561+00:00
-- url     : https://prove2.me/submissions/83590af5-70c8-4926-b917-f49ffd72c412

import Mathlib
import Definitions.hex_16.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InConeOfMonomialMultiple
import Mathlib
import Definitions.hex_c2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasConesIff
import Definitions.hex_b1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InConeOfMonomialMultipleStatement
import Theorems.hex_7f.hex_89.Thm_GlobalTheory_GenFan_inCone_of_isMonomial_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] [IsDomain R] (Dg : DegPre R) {m : ℕ} (t : Fin m → R) (γ δ : Fin m → LinearMap.BilinForm ℤ Dg.X) (N : ℕ), 0 < N → (∀ i, γ i = (N : ℤ) • δ i) → (∀ i y z, δ i y z = δ i z y) → (∀ i, δ i ≠ 0) → IsMonomial Dg t γ → InCone Dg δ := by
  first | exact @GlobalTheory.GenFan.inCone_of_isMonomial_smul | exact GlobalTheory.GenFan.inCone_of_isMonomial_smul | (intros; apply GlobalTheory.GenFan.inCone_of_isMonomial_smul <;> assumption)
end _root_.GlobalTheory.T
