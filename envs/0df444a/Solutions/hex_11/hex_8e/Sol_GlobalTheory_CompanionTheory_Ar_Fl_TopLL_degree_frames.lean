-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.TopLL.degree_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:04:38.375126+00:00
-- url     : https://prove2.me/submissions/12a29427-8e47-4fd4-b4db-140e8303f59a

import Mathlib
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_3f.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_DifferentIdealLogSumRootDiscriminantStatement
import Definitions.hex_2a.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsOfNonzeroAdelicStatement
import Definitions.hex_a5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumEmbeddingsBaseChangeStatement
import Definitions.hex_a6.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealSupportFiniteStatement
import Definitions.hex_65.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_ProductFormulaLogNormsStatement
import Definitions.hex_1e.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KroneckerCharacterPeriodFormula
import Theorems.hex_7e.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_Fl_TopLL_shift
import Theorems.hex_52.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Fl_TopLL_corr
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.TopLL
namespace GlobalTheory.CompanionTheory.Ar.Fl.TopLL
theorem _root_.solution : FlatDegree → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H)
    (l : Level H) (Xo : Moduli D l) (c : Coeff l) (g : ℕ) (ty : Fin g → (E →+* ℂ))
    (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n) (U : Set (Xo.XF c)) (τ : E →+* ℂ)
    (φ : FrameFn Xo c) [NumberField c.F] (N : LogNorms c.F) [NeZero H.d] (χ : DirichletCharacter ℂ H.d),
    GlobalTheory.IsKroneckerChar χ → IsTypeFn H D.p D.q ty → τ (H.rt : E) = H.rt0 → IsFlatGen U τ φ FU i →
    (∀ s, HasInfNorm U τ φ s (N.inf s)) → (∀ (p : Nat.Primes) (κ : c.F →+* ℂ_[p]), HasFinNorm U τ φ p κ (N.fin p κ)) →
    N.IsAdelic ∧ N.deg = ((D.p : ℝ) - D.q) / 2 * (GlobalTheory.CM.logOm E χ).re := by
  intro hFD E _ _ _ H D l Xo c g ty FU i U τ φ _ N _ χ hχ hty hrt hflat hinf hfin
  let f : E →+* c.F := (τ.codRestrict c.F.toSubfield (c.conj τ) :)
  have hf : ∀ (p : Nat.Primes) (κ : c.F →+* ℂ_[p]), κ.comp (tauIn c τ) = (κ.comp f).comp (algebraMap (𝓞 E) E) :=
    fun _ _ => rfl
  let C : ∀ p : Nat.Primes, (c.F →+* ℂ_[p]) → ℝ := fun p κ => (D.q : ℝ) *
    (logIdeal ((κ.comp f).comp (algebraMap (𝓞 E) E)) (differentIdeal ℤ (𝓞 E)) - Real.log ‖((H.d : ℕ) : ℂ_[p])‖)
  let N' : LogNorms c.F := ⟨N.inf, fun p κ => N.fin p κ - C p κ⟩
  have hN' : HasNorms U τ φ N' := by
    refine ⟨hinf, fun p κ => ?_⟩
    have e : N'.fin p κ + D.q * (logIdeal (κ.comp (tauIn c τ)) (differentIdeal ℤ (𝓞 E)) -
        Real.log ‖((H.d : ℕ) : ℂ_[p])‖) = N.fin p κ := by
      rw [hf]
      simp only [N', C]
      ring
    rw [e]
    exact hfin p κ
  obtain ⟨hA', hdeg'⟩ := hFD E H D l Xo c g ty FU i U τ φ N' χ hχ hty hrt hflat hN'
  have hd : H.d ≠ 0 := NeZero.ne _
  obtain ⟨hc1, hc2⟩ := corr f H.d hd
  have hCfin : {p : Nat.Primes | ∃ κ, C p κ ≠ 0}.Finite := by
    refine hc1.subset ?_
    rintro p ⟨κ, hκ⟩
    exact ⟨κ, right_ne_zero_of_mul hκ⟩
  obtain ⟨hA, hdeg⟩ := shift N N' C rfl (fun p κ => by simp [N']) hCfin hA'
  refine ⟨hA, ?_⟩
  have hsum : ∑ᶠ p, ∑ κ, C p κ = (D.q : ℝ) * (Module.finrank ℚ c.F * (Real.log H.d - Real.log (rootDiscr E))) := by
    rw [← hc2, mul_finsum]
    refine finsum_congr fun p => ?_
    simp only [C, Finset.mul_sum]
  have hF : (Module.finrank ℚ c.F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have hsq : 2 * Real.log (Real.sqrt H.d) = Real.log H.d := by
    rw [Real.log_sqrt (Nat.cast_nonneg _)]
    ring
  rw [hdeg, hdeg', hsum, hsq]
  field_simp
  ring
end GlobalTheory.CompanionTheory.Ar.Fl.TopLL
