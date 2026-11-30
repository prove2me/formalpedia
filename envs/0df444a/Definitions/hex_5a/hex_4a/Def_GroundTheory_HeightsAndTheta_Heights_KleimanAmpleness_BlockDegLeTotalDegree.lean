-- Prove2me | Definitions.hex_5a.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_BlockDegLeTotalDegree
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_BlockDegLeTotalDegree
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T00:55:33.826438+00:00
-- url     : https://prove2.me/theorems/5a4a887c-02d2-56e8-94ab-461139094af4
-- title:
--   Block Deg Le Total Degree
-- statement:
--   Definitions and structural lemmas for Block Deg Le Total Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/BlockDegLeTotalDegree.lean

import Mathlib
import Definitions.hex_97.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerFurther
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver)
noncomputable section
namespace ChartKernel
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type}
abbrev blockDeg (e : (Σ k, ι k) →₀ ℕ) : K →₀ ℕ := e.mapDomain Sigma.fst
def homog (c : ∀ k, ι k) (D : ℕ) (g : MvPolynomial (Σ k, ι k) S) : MvPolynomial (Σ k, ι k) S :=
  ∑ e ∈ g.support, monomial e (coeff e g) * ∏ k, X ⟨k, c k⟩ ^ (D - blockDeg e k)
variable {Ω : Type} [Field Ω] [Algebra S Ω]
end ChartKernel
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


