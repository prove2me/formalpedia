-- Prove2me | Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T07:29:57.925461+00:00
-- url     : https://prove2.me/theorems/085b3002-8a2a-4663-88db-2789de83de6e
-- title:
--   PIop Norm
-- statement:
--   Definitions and structural lemmas for PIop Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PIopNorm.lean

import Mathlib
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_e3.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EpEqOneIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory
open scoped Pointwise ENNReal Function
variable {D : D7} {N N' : ℕ}
def unionFd (M La : AddSubgroup (VC D N N')) (s : Set (VC D N N')) : Set (VC D N N') :=
  ⋃ q : La ⧸ M.addSubgroupOf La, (Quotient.out q : La) +ᵥ s
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open scoped Pointwise ENNReal Function
variable {D : D7} {N N' : ℕ}
def crD (T : Tor D) (A B : VC D N N' → ℂ) (z : VC D N N') : ℂ :=
  A z * starRingEnd ℂ (B z) * (Real.exp (-Real.pi * (Hf D T z z).re) : ℂ)
def ep (T : Tor D) (x y : VC D N N') : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Hf D T x y).im : ℂ))
def trm (T : Tor D) (G : VC D N N' → ℂ) (x : VC D N N') : VC D N N' → ℂ :=
  fun z => al D T x * U D T x G z
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open scoped Pointwise ENNReal Function
variable {D : D7} {N N' : ℕ}
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
def HfIntRec : Prop :=
  ∀ D : D7, ∀ cc : Ideal (𝓞 D.host.K), IsCurveIdeal D cc → ∀ δ : ℂ, IsDiscriminantTwelfthRootOfIdealLattice D cc δ → δ ≠ 0 →
    ∀ N N' (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
      (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), admitted D N N' L L' →
      HfInt (tor0 D cc δ) (La D (tor0 D cc δ) L L')
def SelfDualRec : Prop :=
  ∀ D : D7, ∀ cc : Ideal (𝓞 D.host.K), IsCurveIdeal D cc → ∀ δ : ℂ, IsDiscriminantTwelfthRootOfIdealLattice D cc δ → δ ≠ 0 →
    ∀ N N' (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
      (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), admitted D N N' L L' →
      ∀ v : VC D N N', (∀ y ∈ La D (tor0 D cc δ) L L', ∃ b : ℤ, (Hf D (tor0 D cc δ) v y).im = b) →
        v ∈ La D (tor0 D cc δ) L L'
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
end


