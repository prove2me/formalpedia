-- Prove2me | Definitions.hex_9b.hex_e8.Def_Development_WeilBound_CoreStatements_VolumeEquality_Pieces
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_Pieces
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T13:07:26.392576+00:00
-- url     : https://prove2.me/theorems/9be8f356-3024-5623-bb5f-a0ab474c42e1
-- title:
--   Pieces
-- statement:
--   Definitions and structural lemmas for Pieces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/Pieces.lean

import Definitions.hex_d5.hex_93.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBr
import Definitions.hex_3a.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUnique
import Definitions.hex_ef.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalSchemeCoordsInjectiveStatement
import Definitions.hex_35.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RingOfIntegersHomInjective
import Definitions.hex_4b.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConstantsValueOverPointStatement
import Definitions.hex_81.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicCoordsOfGenericPointStatement
import Definitions.hex_c8.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibreLatticeBaseChangeConjStatement
import Definitions.hex_60.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeLimitStatement
import Definitions.hex_1d.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultiprojectivePointsNonemptyStatement
import Definitions.hex_aa.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsGroupDictionaryStatement
import Definitions.hex_1c.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFundamentalSetStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SheetDecomposition
open AlgebraicGeometry CategoryTheory Limits NumberField MeasureTheory Filter Topology Polynomial Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)}
section Pts
variable {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
  (𝔐 : HodgeCpt Y S y)
end Pts
variable {II : IntersectionSystem} {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
  [Algebra ℚ Ω] {W : CMType H → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {S₀ : Finset ℕ} {Dc : ComponentData II (CMType H) K J Ω W} {Hd : HodgeData Dc} (Or : CptOrigin Y S₀ Dc Hd)
  (B : BaseUnif Y Or.sm Dc.j Dc.j' Dc.n)
structure Sheets (FF : Fin B.np → Set (Fin Dc.n → ℂ)) (d : Fin B.np → ℕ) where
  d_pos : ∃ k, 0 < d k
  pc : ℕ → Fin B.np
  V : ℕ → Set (Fin Dc.n → ℂ)
  Bm : ℕ → Set (Fin Dc.n → ℂ)
  γ : ℕ → (Fin Dc.n → ℂ) → (Σ k, J k) → ℂ
  z : ℕ → (Fin Dc.n → ℂ) → (Sp ℂ ⟶ Or.𝔐.X)
  cover : IsSheetCover Dc.chart V Bm γ
  V_sub : ∀ m, V m ⊆ GlobalTheory.CompanionTheory.Ar.Cusp.ballDom (B.F (pc m)).q
  B_sub : ∀ m, Bm m ⊆ FF (pc m)
  count : ∀ k, ∀ᵐ t, t ∈ FF k → {m | pc m = k ∧ t ∈ Bm m}.encard = d k
  z_coords : ∀ m, ∀ t ∈ V m, CoordsAt Or.𝔐.ξ Dc.y (z m t) (γ m t)
  z_over : ∀ m, ∀ t ∈ V m, z m t ≫ Or.𝔐.f = B.pt (pc m) t
open Classical in

def nSheets (U : Y.X.Opens) (k : Fin B.np) : ℕ := if ∃ t ∈ GlobalTheory.CompanionTheory.Ar.Cusp.ballDom (B.F k).q, ⊤ ≤ B.pt k t ⁻¹ᵁ U then Or.deg else 0
end SheetDecomposition


