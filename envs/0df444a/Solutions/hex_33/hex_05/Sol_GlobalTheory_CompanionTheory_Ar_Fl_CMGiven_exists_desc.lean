-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.CMGiven.exists_desc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:09:58.129155+00:00
-- url     : https://prove2.me/submissions/57cbcee4-806c-4c03-8f7f-48beacb89a30

import Mathlib
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_f2.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyPurePeriodsSpanStatement
import Definitions.hex_7a.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodsSpanPureDecompositionStatement
import Definitions.hex_f3.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodReductionModelCmPeriodFibre
import Definitions.hex_05.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmExistsClosed
import Definitions.hex_d5.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPeriodAlgebraic
import Theorems.hex_83.hex_49.Thm_GlobalTheory_T_cmFamily_descends_to_numberField
import Theorems.hex_ba.hex_d1.Thm_GlobalTheory_T_exists_cmCurve_homFamily_to_fibre_at_period

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CM.PeriodModel GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.CMGiven
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
theorem solution (hU : ThetaUnifAV) (hL : Out.Laws) {D : Datum H} {l : Level H} {Xo : Moduli D l} {g : ℕ}
    {ty : Fin g → (E →+* ℂ)} (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n)
    {P : (FU.Di i).La →+ (Fin g → ℂ)} (hP : IsPeriod (FU.Di i) ty P)
    (k₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k₀] {ω₀ : k₀} (C₀ : Ell H k₀ ω₀)
    {ω' : ℂ} (C' : Ell H ℂ ω') {φ : C'.P.A.left ⟶ C₀.P.A.left} (c' : EllMap C' C₀ (algebraMap k₀ ℂ) φ)
    (u : HolUnif C'.P.A C'.P.L C'.P.g) (hu : PureType.IsThetaUnif u) {c : ℂ} (hc : c ≠ 0)
    (hΛ : PureType.IsQuadLattice u.Λ H.d c) {ρ : ℂ} (hρ : 2 * ω' - 1 = ρ) {ε : ℤˣ}
    (hε : 0 < ((ε : ℤ) : ℝ) * ω'.im) {h : (FU.Di i).La → (FU.Di i).La → OK H} (hh : IsKForm (FU.Di i) ε h)
    (T : PAT H (Sp k₀)) (T' : PAT H (Sp ℂ)) (n : SABMap T'.t Xo.univ.t (FU.u i P))
    (mT : SABMap T'.t T.t (spMap (algebraMap k₀ ℂ))) :
    ∃ k₁ : IntermediateField ℚ ℂ, FiniteDimensional ℚ k₁ ∧ k₀ ≤ k₁ ∧
      ∀ (K : IntermediateField ℚ ℂ) (e : k₀ ≤ K), k₁ ≤ K → ∀ (ω₂ : K) (C₂ : Ell H K ω₂)
        (φ₂ : C₂.P.A.left ⟶ C₀.P.A.left) (φ₃ : C'.P.A.left ⟶ C₂.P.A.left) (T₂ : PAT H (Sp K))
        (m₂ : SABMap T₂.t T.t (spMap (IntermediateField.inclusion e).toRingHom))
        (m₃ : SABMap T'.t T₂.t (spMap (algebraMap K ℂ))) (f : Sp K ⟶ Xo.X) (m : SABMap T₂.t Xo.univ.t f),
        EllMap C₂ C₀ (IntermediateField.inclusion e).toRingHom φ₂ → EllMap C' C₂ (algebraMap K ℂ) φ₃ →
        φ₃ ≫ φ₂ = φ → m₃.φ ≫ m₂.φ = mT.φ → m₃.φ ≫ m.φ = n.φ →
        ∃ ψ : PureType.lat hP ρ → (C₂.P.A ⟶ T₂.t.G), IsFam C₂ T₂ h _ ψ ∧
          ∀ a (z : ℂ), ((u.ex fun _ => c * z).left ≫ φ₃ ≫ (ψ a).left) ≫ m.φ = (FU.ex i P (z • P a)).left := by
  subst hρ
  obtain ⟨ψ', hψ', hex⟩ := GlobalTheory.T.exists_cmCurve_homFamily_to_fibre_at_period hU hL E H D l Xo g ty FU i P hP _ C' u c T' n ε _ hu hc hΛ hε hh
  obtain ⟨k₁, hk₁, hle, hdesc⟩ := GlobalTheory.T.cmFamily_descends_to_numberField hU hL E H k₀ _ C₀ (FU.Di i) _ T _ _ C' φ T' mT ψ' c' hψ'
  refine ⟨k₁, hk₁, hle, fun K e eK ω₂ C₂ φ₂ φ₃ T₂ m₂ m₃ f m c₂ c₃ hφ hm hn => ?_⟩
  obtain ⟨ψ₂, hψ₂, hsq⟩ := hdesc K e eK _ C₂ φ₂ φ₃ T₂ m₂ m₃ c₂ c₃ hφ hm
  refine ⟨ψ₂, hψ₂, fun a z => ?_⟩
  rw [← hex, ← hn, ← Category.assoc _ m₃.φ, Over.comp_left, Category.assoc _ _ m₃.φ]
  exact congrArg (fun q => (_ ≫ q) ≫ m.φ) (hsq a).symm
