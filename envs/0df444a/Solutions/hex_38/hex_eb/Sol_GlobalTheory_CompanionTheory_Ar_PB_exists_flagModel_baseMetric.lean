-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.exists_flagModel_baseMetric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:43:44.138135+00:00
-- url     : https://prove2.me/submissions/c6b5c9b5-a570-4857-8074-7d5ef9e2fce1

import Mathlib
import Definitions.hex_76.hex_f8.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_FiniteEtaleSurjectiveOfPullback
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_c3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFinsetOfMemNhds
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Theorems.hex_55.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_PB_nonempty_bases

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S S' : Finset ℕ}
  {Ω : Type} [Field Ω] [CharZero Ω] {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)]
  {x₀ : (Σ k, J₀ k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution (ha : FlagModelExists) (hc : BaseMetricExists) (𝔐 : HodgeCpt Y S x₀) {d : ℕ}
    (hp : 1 ≤ D.p) (hq : 1 ≤ D.q) (hv : IsArithVar (mCoordIdeal x₀) (Fintype.card (CMType H) * D.p * D.q + 1))
    (hd : 𝔐.IsCover d) (hs : HasSncBoundary 𝔐 (Fintype.card (CMType H) * D.p * D.q)) :
    ∃ (K : Type) (_ : Fintype K) (ι : K → Type) (_ : ∀ k, Fintype (ι k)) (Φ : Type) (_ : Field Φ)
      (y : (Σ k, ι k) → Φ) (M : FlagModel y (CMType H) (D.p + D.q) D.p) (𝔐₁ : HodgeCpt Y S M.x) (tie : FlagTie M 𝔐₁)
      (BM : BaseMetric M (Fintype.card (CMType H) * D.p * D.q)), BM.IsHodge tie ∧ BM.IsConj ∧
      IsArithVar (mCoordIdeal y)
        (Fintype.card (CMType H) * D.p * D.q + Fintype.card (CMType H) * (D.p.choose 2 + D.q.choose 2) + 1) := by
  obtain ⟨⟨bW⟩, ⟨bO⟩⟩ := nonempty_bases 𝔐
  obtain ⟨K, _, ι, _, Φ, _, y, M, 𝔐₁, tie, -, -, -, -, -, -, -, -, -, -, ⟨h1, -, h2⟩, h3, -⟩ :=
    ha E H D l Xo c Y S Ω K₀ J₀ x₀ 𝔐 _ d bW bO hv hd
  obtain ⟨BM, hBM, hcj⟩ := hc E H D l Xo c Y S K ι Φ y M 𝔐₁ tie d hp hq h1 (h2 _ hs)
  exact ⟨K, _, ι, _, Φ, _, y, M, 𝔐₁, tie, BM, hBM, hcj, h3⟩
end GlobalTheory.CompanionTheory.Ar.PB
