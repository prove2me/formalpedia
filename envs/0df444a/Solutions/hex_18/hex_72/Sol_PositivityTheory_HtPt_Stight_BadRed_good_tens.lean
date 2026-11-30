-- Prove2me | solution 1 for PositivityTheory.HtPt.Stight.BadRed.good_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:01:33.402116+00:00
-- url     : https://prove2.me/submissions/34a5efdb-eb2b-4323-b58b-da2e599db831

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_de.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AbFactorProdRetract
import Definitions.hex_59.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAddEquiv
import Definitions.hex_92.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrdersOfZmodPExtremesStatement
import Definitions.hex_05.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TensorProductHopfOrdersStatement
import Definitions.hex_30.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TensorProductTightHopfOrdersStatement
import Definitions.hex_ea.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TorsionPointsHopfOrderStatement
import Definitions.hex_4a.hex_cb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_StightBad
import Theorems.hex_7b.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_GR_abFactor_prod_retract
import Theorems.hex_bc.hex_d8.Thm_GlobalTheory_CompanionTheory_Relay_tensor_product_hopf_orders
import Theorems.hex_f0.hex_b8.Thm_GlobalTheory_CompanionTheory_Relay_tensor_product_tight_hopf_orders
import Theorems.hex_04.hex_20.Thm_GlobalTheory_T_tensor_product_hopf_orders
import Theorems.hex_39.hex_64.Thm_GlobalTheory_T_tensor_product_tight_hopf_orders


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Stight PositivityTheory.HtPt.Stight.BadRed
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
variable (p : ℕ) [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
  (v : Valuation C NNReal) {R : Type} [CommRing R] [Algebra R C]
variable {p v}
namespace PositivityTheory.HtPt.Stight.BadRed
theorem _root_.solution (hv : v.Integers R) (hp : v (p : C) < 1)
    {N₁ N₂ : Type} [AddCommGroup N₁] [Fintype N₁] [DecidableEq N₁]
    [AddCommGroup N₂] [Fintype N₂] [DecidableEq N₂]
    {M₁ : Submodule R (N₁ → C)} {M₂ : Submodule R (N₂ → C)}
    (k₁ : ∀ x : N₁, p • x = 0) (k₂ : ∀ x : N₂, p • x = 0)
    (g₁ : Good p v N₁ M₁) (g₂ : Good p v N₂ M₂) : Good p v (N₁ × N₂) (tens M₁ M₂) := by
  obtain ⟨⟨A₁, rfl⟩, f₁, t₁⟩ := g₁
  obtain ⟨⟨A₂, rfl⟩, f₂, t₂⟩ := g₂
  obtain ⟨AA, hAA, -⟩ := GlobalTheory.T.tensor_product_hopf_orders p C v R hv hp N₁ N₂ A₁ A₂
  exact ⟨⟨AA, hAA⟩, (GlobalTheory.CompanionTheory.Ar.GR.abFactor_prod_retract p C v R hv hp).1 _ _ _ _ f₁ f₂,
    GlobalTheory.T.tensor_product_tight_hopf_orders p C v R hv hp N₁ N₂ A₁ A₂ k₁ k₂ t₁ t₂⟩
end PositivityTheory.HtPt.Stight.BadRed
