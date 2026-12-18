-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over.funLat_overlap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:27:18.15522+00:00
-- url     : https://prove2.me/submissions/064ffef3-82a4-46b3-a221-a5b96d371151

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_d3.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderFlatBaseChangeStatement
import Definitions.hex_eb.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LemmaBTHoldsStatement
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
import Definitions.hex_a8.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalBaseChange
import Definitions.hex_84.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingGeometricPointsStatement
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_5f.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeSpanStatement
import Definitions.hex_82.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionSubgroupBaseChangeStatement
import Definitions.hex_c6.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianTorsionInjectiveStatement
import Definitions.hex_81.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralPointsEqOfGenericStatement
import Definitions.hex_a7.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeRelayStatement
import Definitions.hex_99.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericTorsionNoetherianChartStatement
import Definitions.hex_5e.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyHodgePrimeTotal
import Theorems.hex_bb.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_Over_order_overlap
import Theorems.hex_2a.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_Over_away_right
import Theorems.hex_c6.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_Over_flat_right
import Theorems.hex_cc.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_Over_flat_left
import Theorems.hex_94.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_Over_overlap_group
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O₀ : Type} [CommRing O₀] {β : O₀ →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
  {𝔐 : HodgeCpt Y S y} {p : ℕ} {G : GenTors 𝔐 p} {O : Type} [CommRing O] [Algebra O Ω] {s t : ∀ k, J k}
namespace GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over
theorem _root_.solution {F : Type} [Field F] (hp : p.Prime) (hpS : p ∈ S) (hs : mseg y s ≠ 0) (ht : mseg y t ≠ 0)
    [CharZero Ω] [Finite (TorsT E (D.p + D.q) p)]
    [IsNoetherianRing (ovl O y s t)] [IsFractionRing (ovl O y s t) Ω] (P₁ : ChartPack G O s) (P₂ : ChartPack G O t)
    (sc : F →+ (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)})) (v : (Fin (D.p + D.q) → F) → Ω) (hv : v ∈ funLat P₁ sc) :
    ∃ m : ℕ, (mseg y s / mseg y t) ^ m • v ∈ funLat P₂ sc := by
  obtain ⟨Γ', F₁, F₂, b₁, b₂, -, -, -⟩ := overlap_group hp hpS hs P₁ P₂
  haveI := away_right (O := O) hs ht
  obtain ⟨f, hf, rfl⟩ := hv
  obtain ⟨m, b, hb, e⟩ := order_overlap P₁.Γ₁ P₂.Γ₁ Γ' b₁ b₂ (flat_left hs ht) (flat_right hs ht)
    (⟨mseg y s / mseg y t, ratio_mem s t⟩ : CR O y t) hf
  refine ⟨m, b, hb, funext fun a => ?_⟩
  exact congrArg Subtype.val (e (toN sc a))
end GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over
