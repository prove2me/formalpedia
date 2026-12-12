-- Prove2me | Definitions.hex_0c.hex_7f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_DetLatticeTensorIsDegOnMuTwDeg
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_DetLatticeTensorIsDegOnMuTwDeg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T05:09:48.748211+00:00
-- url     : https://prove2.me/theorems/0c7fdad9-450b-514c-9765-2d9e414954d6
-- title:
--   Det Lattice Tensor Is Deg On Mu Tw Deg
-- statement:
--   Definitions and structural lemmas for Det Lattice Tensor Is Deg On Mu Tw Deg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/DetLatticeTensorIsDegOnMuTwDeg.lean

import Mathlib
import Definitions.hex_59.hex_ae.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsUnitOfSum
import Definitions.hex_d2.hex_9a.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ComponentDataHeightIdentity
import Definitions.hex_ae.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataHodgeSecond
import Definitions.hex_93.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionSystemHodgeDegree
import Definitions.hex_81.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SumLatticeWedgeComapStatement
import Definitions.hex_15.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TensorWedgeDetChangeStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.TiePrimes
namespace LevelTowerAlt
namespace N1
section Main
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {II : IntersectionSystem}
  {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {W : CMType H → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {Dc : ComponentData II (CMType H) K J Ω W} {Hd : HodgeData Dc} {S₀ : Finset ℕ}
end Main
end N1
open N1
end LevelTowerAlt


