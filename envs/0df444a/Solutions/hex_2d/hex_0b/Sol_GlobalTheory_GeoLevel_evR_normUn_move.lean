-- Prove2me | solution 1 for GlobalTheory.GeoLevel.evR_normUn_move
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:31:55.046398+00:00
-- url     : https://prove2.me/submissions/f23d1ccb-9aa4-4719-9482-16ebaf0484ff

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_61.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulReadingOfMovedSectionAtFrameStatement
import Definitions.hex_72.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CabsGenEqOneOfNormPin
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSectionSqMultiplierAlongIsometryMoveStatement
import Definitions.hex_18.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCoordinatesFrameRationalIsometryStatement
import Definitions.hex_13.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointsAllNormalisationsFamilyUnif
import Definitions.hex_1d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUniformisationIsComplexUniformisation
import Definitions.hex_7a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NormalisedFramedPointArithmeticGroupInvariantSig
import Definitions.hex_6e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0CompLinear
import Definitions.hex_ec.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExponentialDerivativeAtZeroIsTangent
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_d8.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFlagDomainModelsOfFamilyUniformisation
import Definitions.hex_fb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryMatrixOfLatticeIsometry
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFramedPointMoveUniversalTriple
import Definitions.hex_c3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointMoveCalculus
import Definitions.hex_e1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedModuliAlgebraicLawsChartWeightIntegralityStatement
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_60.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedSectionReadingEqMovedFrameReading
import Theorems.hex_f9.hex_17.Thm_GlobalTheory_FrameUnif_wchar_ex_sign
import Theorems.hex_0b.hex_43.Thm_GlobalTheory_GeoLevel_exists_frBor_gen
import Theorems.hex_2a.hex_b1.Thm_GlobalTheory_GeoLevel_exists_isometry_of_move_deriv
import Theorems.hex_74.hex_83.Thm_GlobalTheory_T_framedModuli_algebraicLaws_chart_weight_integrality
import Theorems.hex_06.hex_0a.Thm_GlobalTheory_T_thetaSection_sq_multiplier_along_isometry_move
import Theorems.hex_33.hex_6a.Thm_GlobalTheory_exists_unique_frMove
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_lawsFieldsSeparately

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.GeoLevel GlobalTheory.LevelCusp GlobalTheory.FrameUnif
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.GeoLevel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
set_option maxHeartbeats 1600000
theorem solution {g : ℕ} {e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ)}
    {F : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) (fun j => Formalism.L2.PjFree.relab c σ (e j).1)}
    {M : ModelsOf F r} {k : Fin F.n} (T : ThetaData e F M k) {un : (M.X k).dom → FrPt Xo c (CAt σ)}
    (hun : IsNormUn T un) (x x' : (M.X k).dom) (A : Matrix (Fin r) (Fin r) E)
    (hA : A.det = 1 ∨ ((∃ m : ℕ, 0 < m ∧ A.det ^ m = 1) ∧ 4 ∣ Module.finrank ℚ E))
    (hper : ∀ a, ∃ a', (M.φ k a' : Fin r → E) = A *ᵥ (M.φ k a : Fin r → E) ∧ T.Pf x'.1 a' = T.Pf x.1 a)
    {ρ : Xo.X ⟶ Xo.X} (ν : SABMap Xo.univ.t Xo.univ.t ρ) (hρ : ρ ≫ Xo.s = Xo.s)
    (hx : (un x').x = (un x).x ≫ ρ) (hu : ∀ τ i, (un x').u τ i = (un x).u τ i ≫ ν.φ)
    {w : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} (hw : Dom w n) {f f' : Rul Xo c} (hf : f ∈ sec Xo c w n)
    (hff : ∀ y y' : FrPt Xo c (CAt σ), FrMove ρ ν y y' → evR Xo c f' y = evR Xo c f y') :
    evR Xo c f' (un x) = evR Xo c f (un x') := by
  obtain ⟨κ, hκ, hy⟩ := hun x
  obtain ⟨κ', hκ', hy'⟩ := hun x'
  have hb : T.co.symm x.1 ∈ T.co ⁻¹' (M.X k).dom := by
    show T.co (T.co.symm x.1) ∈ (M.X k).dom
    rw [T.co.apply_symm_apply]; exact x.2
  have hb' : T.co.symm x'.1 ∈ T.co ⁻¹' (M.X k).dom := by
    show T.co (T.co.symm x'.1) ∈ (M.X k).dom
    rw [T.co.apply_symm_apply]; exact x'.2
  have p := T.isPer _ hb
  have p' := T.isPer _ hb'
  obtain ⟨gam, hiso, hP, hex⟩ := exists_isometry_of_move_deriv F ν p p'
    ((congrArg (· ≫ ρ) hy.1).symm.trans (hx.symm.trans hy'.1)) (fun j => by
      obtain ⟨⟨τ, i⟩, rfl⟩ := e.symm.surjective j
      exact ⟨_, hy.2.1 τ i, hu τ i ▸ hy'.2.1 τ i⟩)
  have hgam : ∀ a, (M.φ k (gam a) : Fin r → E) = A *ᵥ (M.φ k a : Fin r → E) := fun a => by
    obtain ⟨a', h1, h2⟩ := hper a
    have h3 : gam a = a' := p'.2.1 (by rw [hP, T.co.apply_symm_apply, T.co.apply_symm_apply, h2])
    rw [h3, h1]
  obtain ⟨y', hmv⟩ := (GlobalTheory.exists_unique_frMove E H Dw l Xo c ρ ν hρ (CAt σ) (un x)).1
  obtain ⟨t₀, ht⟩ := exists_frBor_gen (un x') y' (hmv.1.trans hx.symm)
    (funext fun τ => funext fun i => (hmv.2.1 τ i).trans (hu τ i).symm)
  have hC : (normConst (fun j => Formalism.L2.PjFree.relab c σ (e j).1) (M.X k).ξ0 : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    refine (Real.sqrt_pos.2 (div_pos (by positivity) (Finset.prod_pos fun j _ => ?_))).ne'
    have : Formalism.L2.PjFree.relab c σ (e j).1 (M.X k).ξ0 ≠ 0 := (map_ne_zero _).2 (M.X k).ξ0_ne
    positivity
  have d1 := (T.norm _ hb).1.ne_zero
  have d2 := (T.norm _ hb').1.ne_zero
  have k1 : κ ≠ 0 := fun h0 => mul_ne_zero hC d1 (by rw [← hκ, h0]; simp)
  have k2 : κ' ≠ 0 := fun h0 => mul_ne_zero hC d2 (by rw [← hκ', h0]; simp)
  have hth := GlobalTheory.T.thetaSection_sq_multiplier_along_isometry_move E H Dw l Xo c σ g e F r M k T _ hb _ hb' κ κ' (un x) (un x') y' gam A ρ ν _ k1 k2 hy hy'
    hiso hgam hA hP hex hmv ht
  have ht2 : Formalism.L2.PjFree.toC (t₀ : CAt σ) ^ 2 = 1 := by
    rw [hκ, hκ'] at hth
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hC d2) d1) ?_
    refine hth.trans ?_
    ring
  have hred : _root_.IsReduced (CAt σ) := inferInstanceAs (_root_.IsReduced ℂ)
  rw [hff _ _ hmv, (GlobalTheory.T.framedModuli_algebraicLaws_chart_weight_integrality GlobalTheory.lawsFieldsSeparately.2.1 E H Dw l Xo c).2.2.2.2.2.2 (CAt σ) hred w n f hf _ _ _ ht,
    wchar_ex_sign Dw _ ht2 (fun _ => rfl) w n hw.2, one_mul]
