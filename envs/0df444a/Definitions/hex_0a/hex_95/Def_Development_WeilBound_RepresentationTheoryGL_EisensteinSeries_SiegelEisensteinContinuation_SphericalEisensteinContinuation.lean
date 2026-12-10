-- Prove2me | Definitions.hex_0a.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_SphericalEisensteinContinuation
-- name    : Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_SphericalEisensteinContinuation
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T06:56:13.116112+00:00
-- url     : https://prove2.me/theorems/0a9530ea-e16f-5bf2-93d7-f87d84593db7
-- title:
--   Spherical Eisenstein Continuation
-- statement:
--   Definitions and structural lemmas for Spherical Eisenstein Continuation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinContinuation/SphericalEisensteinContinuation.lean

import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EisensteinSeriesContinuationModuli
import Definitions.hex_d2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledSpaceMaximalLevelLattice
import Definitions.hex_62.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__ExistsNotEisContinues_c582e5c24844cc0f
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal Matrix TensorProduct Topology
open Filter NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.EisCont GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.Eis GlobalTheory.AutomorphicL2Unitary
open GlobalTheory.Core.Rk.SWLaw (dblDec zeroSp)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PositivityTheory.RgEis
def ContSplit : Prop :=
  ∀ (D : D7) (T : HSp D) (r : ℕ) (d : HypDec T (zeroSp D) r) (L : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
    (a : GL (Fin T.rank) (AE D)), IsLevel T L a → HasIw d (lev T L a) → ∀ (μ : (AE D)ˣ →* Circle) (b : ℕ),
    IsHeckeChar D μ → ResEta D μ b → ∀ (t s₁ : ℂ), ∀ φ ∈ indSpace (absDet d) (lev T L a) (detChar d μ) t,
      ContMod T fun s g => GlobalTheory.Eis.cosetSum (GlobalTheory.RegSW.stab d) (GQ T) (flatSec (absDet d) (lev T L a) φ s₁ s) g
def SphericalEisensteinContinuation : Prop :=
  ∀ (D : D7) (T T₀ : HSp D) (r : ℕ) (d : HypDec T T₀ r), IsAniso T₀ → ∀ b : GL (Fin T.rank) (AE D), IsMaj T b →
    HasIw d (Kmax T b) → (∀ h, Continues (sphericalEisenstein d b h)) ∧ ∀ s₀, ∃ k, EisensteinRegularAt d b s₀ k
end PositivityTheory.RgEis


