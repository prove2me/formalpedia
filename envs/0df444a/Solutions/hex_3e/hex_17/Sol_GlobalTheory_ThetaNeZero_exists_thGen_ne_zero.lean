-- Prove2me | solution 1 for GlobalTheory.ThetaNeZero.exists_thGen_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:54:55.874129+00:00
-- url     : https://prove2.me/submissions/a0aa62fb-d1c1-451b-afab-28b6df997acc

import Mathlib
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_0d.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContDiffOfDifferentiableFd
import Definitions.hex_bf.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_L2NormFundamentalDomain
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_f4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockHxDifferentiable
import Definitions.hex_8f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaValueStandardLatticeEqClassicalThetaStatement
import Definitions.hex_cc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfSelfD
import Definitions.hex_3b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIntegralHarmonicNeZeroAndIsHomogeneous
import Definitions.hex_a9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaRuleExistsAndEval
import Definitions.hex_1a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAnalyticDataUnitFrameFramedPointStatement
import Definitions.hex_09.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaFunctionIsogenyRestrictionStatement
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_c9.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemPerGrpOfIntegral
import Theorems.hex_9c.hex_83.Thm_Formalism_L2_Pj_evalAt_zero
import Theorems.hex_18.hex_62.Thm_GlobalTheory_Dict_fock_laws
import Theorems.hex_27.hex_78.Thm_GlobalTheory_T_exists_analyticData_unitFrame_framedPoint
import Theorems.hex_ee.hex_4f.Thm_GlobalTheory_T_thetaValue_standardLattice_eq_classicalTheta
import Theorems.hex_9c.hex_e0.Thm_GlobalTheory_ThetaNeZero_exists_jet_ne_zero
import Theorems.hex_fb.hex_23.Thm_GlobalTheory_ThetaNeZero_exists_root
import Theorems.hex_73.hex_db.Thm_GlobalTheory_ThetaNeZero_polyDeriv_rename
import Theorems.hex_8b.hex_be.Thm_GlobalTheory_exists_harmA_ne_zero_and_isHomogeneous
import Theorems.hex_ad.hex_d3.Thm_GlobalTheory_thetaRule_exists_and_eval
import Theorems.hex_fc.hex_dd.Thm_P2M_GlobalTheory_ThetaNeZero_polyDeriv_const_mul__c790407de7d7
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.ThetaNeZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {r : ℕ}
theorem solution (hC : Formalism.MainNotions.ModuliIntegralCharts.H1.ChartIndepSt2) {l : Geo.Tor.Level H} {Xo : Moduli Dw l}
    {c : Coeff l} {σ : c.F →+* ℂ} (U : Formalism.L2.PjFree.Unf Xo c σ r) (hσ : Formalism.L2.PjFree.GoodEmb c σ)
    (hU : Formalism.L2.PjFree.IsUnf U) (hr : 1 ≤ r) (k : U.Comp) (x : (U.X k).dom) (hx : IsUnitFr (U.X k) x.1)
    [StarRing (𝓞 E)] (nab : NabV Xo c) (hnab : IsNab Xo c nab) : ThNe0 Xo c nab := by
  rintro a n hD - - hdeg ⟨P, hP, hP0⟩
  letI : Algebra c.F ℂ := σ.toAlgebra
  obtain ⟨W, Dc, A, θ, v, κ, he, -, -, hL, hmk, hA, hrd, hθ, hmean, hv, hκ⟩ :=
    GlobalTheory.T.exists_analyticData_unitFrame_framedPoint E H Dw l Xo c σ r U hσ hU hr a n hD k x hx
  have hM : l.M ≠ 0 := by have := l.three_le; omega
  have hME : (l.M : E) ≠ 0 := Nat.cast_ne_zero.2 hM
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    obtain ⟨_, _, -, -, h⟩ := hmean
    simp at h
  let ρ : LtN Dw n → Fin n × Fin W.g := fun ℓ => (ℓ.2.2, W.e.symm ⟨ℓ.1, ℓ.2.1⟩)
  have hρ : Function.Injective ρ := by
    rintro ⟨τ, i, b⟩ ⟨τ', i', b'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h3 := W.e.symm.injective h2
    cases h3
    cases h1
    rfl
  have hhom := (GlobalTheory.exists_harmA_ne_zero_and_isHomogeneous E H Dw l c a n).2 P hP.1
  have hR0 : MvPolynomial.rename ρ (MvPolynomial.map σ P) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (MvPolynomial.rename_injective ρ hρ),
      map_eq_zero_iff _ (MvPolynomial.map_injective σ σ.injective)]
    exact hP0
  have hRd : (MvPolynomial.rename ρ (MvPolynomial.map σ P)).totalDegree + 2 ≤ l.M := by
    have := ((hhom.map σ).rename_isHomogeneous (f := ρ)).totalDegree_le
    omega
  obtain ⟨u, hu, hjet⟩ := exists_jet_ne_zero Dc.idx Dc.sympl x.2 hL hM (P := Mfr l) (Q := l.Mb) H.bar H.bar_eq
    l.prod (fun b hb => by
      obtain ⟨t, ht, rfl⟩ := (Ideal.mem_map_iff_of_surjective (H.bar : 𝓞 E →+* 𝓞 E) H.bar.surjective).1 hb
      have : H.bar ((H.bar : 𝓞 E →+* 𝓞 E) t) = t := RingOfIntegers.ext (by
        rw [H.bar_eq, RingHom.coe_coe, H.bar_eq, IsCMField.complexConj_apply_apply])
      rwa [this])
    (fun b hb => Ideal.mem_map_of_mem (H.bar : 𝓞 E →+* 𝓞 E) hb) hθ hθ0 _ hR0 hRd
  choose xs hxs t ht hut using fun b => hmk.surj (u b) (hu b)
  choose Y hY hY' using fun b => exists_root l (U.X k).Λ (W.mark k) hmk.mem (xs b) (hxs b)
  have hYu : ∀ b, Y b - (l.M : E)⁻¹ • u b ∈ (U.X k).Λ := fun b => by
    rw [hut b, smul_add, ← Nat.cast_smul_eq_nsmul E, smul_smul, inv_mul_cancel₀ hME, one_smul, ← sub_sub]
    exact sub_mem (hY b) (ht b)
  obtain ⟨⟨f, hf, -⟩, hev⟩ := GlobalTheory.thetaRule_exists_and_eval hC E H Dw l Xo c nab hnab a n xs P hP
  refine ⟨f, ⟨xs, P, hP, hf⟩, ?_⟩
  rintro rfl
  have hval := GlobalTheory.T.thetaValue_standardLattice_eq_classicalTheta hC E H Dw l Xo c r W.g (U.X k) Dc.bas Dc.idx W.e x.1 (U.X k).Λ (unC U k x) A Dc.sympl x.2
    hL Dw.p n Dc.hr Dc.eL hU.1 hD.2 (fun ℓ => he ▸ Dc.dir_eq ℓ) nab hnab θ v κ hrd hv hκ (W.mark k) hmk hA xs
    (Matrix.of Y) (fun b => ⟨⟨xs b, hxs b, by rw [sub_self]; exact zero_mem _, hY b⟩, 2, hY' b⟩) a P hP _
    (hev 0 hf ℂ (unC U k x))
  rw [evR, evalAt_zero] at hval
  obtain ⟨-, -, -, hdiff, hprod⟩ := fock_laws E r (U.X k) W.g Dc.bas Dc.idx n Dc.sympl hD.2 x.1 x.2 1 θ
  have hfun := funext (hprod (fun _ => θ) κ v hv.1 hκ (Matrix.of Y))
  have hent : Differentiable ℂ fun z : Fin n → Fin W.g → ℂ =>
      ∏ b, fock (U.X k) Dc.bas Dc.idx x.1 1 (pv (U.X k) Dc.idx x.1 (Y b)) θ (z b) := by
    have hb : ∀ b, Differentiable ℂ fun z : Fin n → Fin W.g → ℂ =>
        fock (U.X k) Dc.bas Dc.idx x.1 1 (pv (U.X k) Dc.idx x.1 (Y b)) θ (z b) := fun b =>
      (hdiff hθ.1 _).comp (f := fun z : Fin n → Fin W.g → ℂ => z b) (differentiable_apply b)
    exact fun z => (HasFDerivAt.finset_prod (u := Finset.univ) fun b _ => (hb b z).hasFDerivAt).differentiableAt
  refine hjet Y hYu ?_
  rw [thP, ← polyDeriv_const_mul' _ _ _ (hfun ▸ hent), ← hfun] at hval
  have e1 := polyDeriv_rename hent 0 Dc.eL Dc.eL.injective (MvPolynomial.map σ P) (letterDir (U.X k) Dc.hr Dc.idx)
  rw [polyDeriv_rename hent 0 ρ hρ]
  rw [show letterDir (U.X k) Dc.hr Dc.idx ∘ Dc.eL = _ from funext Dc.dir_eq, he] at e1
  exact e1.symm.trans hval.symm
