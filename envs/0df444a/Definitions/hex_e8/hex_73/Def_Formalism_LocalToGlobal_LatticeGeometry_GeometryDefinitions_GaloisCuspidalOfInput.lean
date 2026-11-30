-- Prove2me | Definitions.hex_e8.hex_73.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_GaloisCuspidalOfInput
-- name    : Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_GaloisCuspidalOfInput
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:31:21.557052+00:00
-- url     : https://prove2.me/theorems/e8730a3e-4691-5fac-9989-9d481e636177
-- title:
--   Galois Cuspidal Of Input
-- statement:
--   Definitions and structural lemmas for Galois Cuspidal Of Input, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/GaloisCuspidalOfInput.lean

import Definitions.hex_ac.hex_00.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ClsSum
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_29.hex_47.Def_Formalism_QuotientMetricDivisors_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.L2.Geo.Def
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def UnimodularLatticeLogCovolume : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (K0 : Subfield K),
    Formalism.DivisionValues.IsCMSub K0 → ∀ (d : ℕ) (H : Matrix (Fin d) (Fin d) K) (X : InfinitePlace K → Matrix (Fin d) (Fin d) ℂ),
    Formalism.DivisionValues.IsRatHerm K0 H X →
    ∀ T : Submodule (𝓞 K) (Fin d → K), Submodule.IsLattice K T →
      Formalism.HermitianLatticesTheory.IsUnimodular (Formalism.DivisionValues.hform H) T → Formalism.DivisionValues.lcv X T = 0
variable (D : D7)
def DegreeHermitianFormula (ell : D.what₂.Tau → HLat D.what₂.LL) : Prop :=
  (SW D).IsPosDef → (∀ τ, (ell τ).Good ∧ (ell τ).rank = 1) →
    ∀ (c : XDef D) (τ : D.what₂.Tau), degHHc D ell c τ = (nW D : ℝ) * (ell τ).mu / 2
def DegreeCompatibility (large₂ : SizeData₂ D) (V : DivX D) (ell : D.what₂.Tau → HLat D.what₂.LL) : Prop :=
  DegreeHermitianFormula D ell → (∀ τ, (ell τ).Good ∧ (ell τ).rank = 1) → (∀ τ, D.gx.logOmMean τ = (ell τ).mu) →
  placeRankTwoOne.Conclusion1 D large₂ →
  ∀ e : V.Comp D.R.m ≃ XDef D, (∀ c τ, V.degHH D.R.m c τ = degHHc D ell (e c) τ) →
    (∀ (c : V.Comp D.R.m) τ, V.degHH D.R.m c τ = placeRankTwoOne.dFl D large₂ D.R.m) ∧
    (∀ (c : V.Comp D.R.m) τ, V.degHH D.R.m c τ = -placeRankTwoOne.c1 D V D.R.m τ) ∧
    (∀ Cc rd Lchi : ℝ, ∀ τ, |placeRankTwoOne.c1 D V D.R.m τ + (D.R.r : ℝ) * large₂.logOm / 2| ≤ Cc * 0 * (Real.log rd + Lchi))
example (τ : D.what₂.Tau) : embT D τ = placeRankTwoOne.embTau D τ := rfl
end Formalism.L2.Geo.Def


