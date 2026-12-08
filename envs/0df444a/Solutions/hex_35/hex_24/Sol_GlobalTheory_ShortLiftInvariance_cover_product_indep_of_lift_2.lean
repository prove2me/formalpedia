-- Prove2me | solution 2 for GlobalTheory.ShortLiftInvariance.cover_product_indep_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:01:51.272567+00:00
-- url     : https://prove2.me/submissions/46d1c7d6-4ddc-4a5f-8cfb-46ade4f7dba8

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_b5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsQuotEquiv
import Definitions.hex_0f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsLevMoveOfFrOver
import Definitions.hex_1c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueExistsUniqueNaturalOfLawsStatement
import Definitions.hex_d5.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueUnderLevelMoveStatement
import Definitions.hex_22.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoverMulShortThetaSeriesIndepOfFramedLift
import Theorems.hex_87.hex_65.Thm_GlobalTheory_ShortLiftInvariance_shortValAt_smul
import Theorems.hex_87.hex_de.Thm_GlobalTheory_DatumInverseCharacter_datum_inv_char
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_17.hex_67.Thm_GlobalTheory_T_shortThetaValue_existsUnique_natural_of_laws
import Theorems.hex_eb.hex_41.Thm_GlobalTheory_T_shortThetaValue_under_levelMove
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_18.hex_cf.Thm_GlobalTheory_exists_levMove_of_frOver
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShortLiftInvariance
namespace GlobalTheory.ShortLiftInvariance
theorem _root_.solution : Laws → ChartIndepSt2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ) (d : DeltaDat Xo c n), @ToroidalLevelCompatibility E _ _ _ H Dw → d.IsLev → d.l₂.A = l.A → ∀ [StarRing (𝓞 E)], IsNab d.Xo₂ d.c₂ d.nab₂ → (∃ ph ψ x₀, d.PhiPin ph ψ x₀ ∧ d.PsiTie ψ) → ∀ (Λ : GenLat E n) (N : ℕ), Λ.Unimod → Λ.TrivAt d.l₂.M → Λ.LevOK N d.l₂.M → ∀ (a : (E →+* ℂ) × ℕ → ℕ) (P : MvPolynomial (LtN Dw n) d.c₂.F), P ∈ HHa Dw.mult n d.c₂.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i)) → ∀ (x0 : Fin n → Dw.La) (β : d.c₂.F), ∀ (r' : d.Xo₂.X ⟶ Xo.X) (m' : SABMap d.Xo₂.univ.t Xo.univ.t r'), DeltaDat.EtaOK { d with r := r', m := m' } → ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra c.F k] [Algebra d.c₂.F k], (∀ a : c.F, algebraMap d.c₂.F k (d.eF a) = algebraMap c.F k a) → ∀ (y : FrPt Xo c k) (y₂ y₂' : FrPt d.Xo₂ d.c₂ k), FrOver d y₂ y → FrOver { d with r := r', m := m' } y₂' y → ∀ v v', ShortValAt d.Xo₂ d.c₂ d.nab₂ (d.w x0) Λ β N P y₂ v → ShortValAt d.Xo₂ d.c₂ d.nab₂ (d.w x0) Λ β N P y₂' v' → evR d.Xo₂ d.c₂ d.cδ y₂ * v = evR d.Xo₂ d.c₂ d.cδ y₂' * v' := by
  intro hL hC E _ _ _ H Dw l Xo c n d hN1 hLev hA _ hNab hex Λ N hU hT hO a P hP x0 β r' m' hE k _ _ _ _ hk y y₂ y₂' hF hF' v v' hv hv'
  obtain ⟨ph, ψ, x₀, hph, hpsi⟩ := hex
  obtain ⟨hDvd, hM, hcop, hMb, hI, hEta, -, -, -⟩ := hLev
  obtain ⟨g, ρ, ν, hg, hρ, hmv, hfm⟩ :=
    GlobalTheory.exists_levMove_of_frOver hL E H Dw l Xo c n d hN1 hDvd hM hEta r' m' hE k hk y y₂ y₂' hF hF'
  obtain ⟨kI, σq, hk1, hk2, hk3⟩ :=
    GlobalTheory.DatumInverseCharacter.datum_inv_char E H Dw l Xo c n d hM hcop hMb hI hDvd ph ψ x₀ hph g hg
  have hx : y₂'.x = y₂.x ≫ ρ.hom := by
    unfold FrMove at hfm
    exact hfm.1
  have hmod : ∀ a : Dw.La, Dw.ModN d.l₂.A ((g.f d.l₂.A) a - a) := by
    intro a
    rw [hA]
    unfold Sim.InGam at hg
    exact hg.2.2 a
  unfold DeltaDat.PsiTie at hpsi
  have hev := hpsi kI g ρ hg hmod hρ hk1 k y₂ y₂' hx
  have h1 := GlobalTheory.T.shortThetaValue_under_levelMove hL hC E H Dw d.l₂ d.Xo₂ d.c₂ _ hNab k ρ.hom ν (g.f d.l₂.M) (g.f d.l₂.A)
    y₂ y₂' hmv hfm σq hk2 n a P hP (d.w x0) Λ β N v' hv'
  have hw : ∀ q, d.w x0 q = d.eF ↑(ψ kI) * d.w x0 (fun b => σq.symm (q b)) := by
    intro q
    rw [hk3, ← _root_.mul_assoc, ← map_mul, Units.mul_inv, map_one, _root_.one_mul]
  have h2 := shortValAt_smul d.Xo₂ d.c₂ _ _ (d.w x0) (d.eF ↑(ψ kI)) hw Λ β N P y₂ v' h1
  have hu := (GlobalTheory.T.shortThetaValue_existsUnique_natural_of_laws hL hC E H Dw d.l₂ d.Xo₂ d.c₂ _ hNab n Λ N hU hT hO a P hP (d.w x0) β).1 k y₂
  rw [hu.unique hv h2, hev]
  ring
end GlobalTheory.ShortLiftInvariance
