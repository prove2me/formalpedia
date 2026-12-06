-- Prove2me | solution 1 for GlobalTheory.T.cm_metrised_line_lengths_eq_section_lie_norms
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:59:25.287883+00:00
-- url     : https://prove2.me/submissions/80691d38-0e7b-4be4-a696-016271705eca

import Mathlib
import Definitions.hex_5a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmMetrisedLineLengthsEqSectionLieNorms
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_9e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmMetrisedLineLengthsEqSectionLieNormsStatement
import Theorems.hex_e6.hex_3a.Thm_GlobalTheory_ArcCM_NormTie_exists_isLieNormAt
import Theorems.hex_37.hex_77.Thm_GlobalTheory_ArcCM_NormTie_exists_keyPB
import Theorems.hex_b2.hex_67.Thm_GlobalTheory_ArcCM_NormTie_isLieNormAt_of_isVecLine
import Theorems.hex_82.hex_fd.Thm_GlobalTheory_ArcCM_NormTie_isPolFibre_prj
import Theorems.hex_50.hex_b1.Thm_GlobalTheory_ArcCM_NormTie_isThNormAt_of_keyArchAt
import Theorems.hex_5e.hex_4c.Thm_GlobalTheory_CM_LieMetric_exists_unique_isHerm
import Theorems.hex_b3.hex_07.Thm_GlobalTheory_CM_LieMetric_form_eq_pi_mul_hermForm
import Theorems.hex_d1.hex_92.Thm_GlobalTheory_IsVecOver_isTangent
import Theorems.hex_63.hex_ad.Thm_GlobalTheory_KeyCancel_keyPB_cancel
import Theorems.hex_55.hex_40.Thm_GlobalTheory_LamF_Ind_lamInd
import Theorems.hex_6b.hex_59.Thm_GlobalTheory_LamF_isFibreOf_iff_isPolFibre
import Theorems.hex_c8.hex_3f.Thm_GlobalTheory_LamF_lamLen_of_isHerm
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_LieComb_isLieComb_iff_tanExp
import Theorems.hex_03.hex_6b.Thm_GlobalTheory_LieComb_isTangent_tanExp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries ComplexOrder
namespace GlobalTheory.ArcCM.NormTie
theorem exists_letter_bound (hU : ThetaUnifAV) (hL : Out.Laws) {E : Type} [Field E] [NumberField E] [IsCMField E]
    [StarRing (𝓞 E)] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {l : Level H} {c : Coeff l} (hs : ∀ a : 𝓞 E, star a = H.bar a)
    {nΨ n' f : ℕ} {o : LamObj c nΨ n'} {La : ℝ} (hG : LamObjGood o f La) (L : LamLetters o) (hLg : L.IsGood)
    (σ : o.K₁ →+* ℂ) (Q : Out.PolAV (Sp ℂ)) (ψ : Q.A.left ⟶ o.xB.P.A.left) (hQ : IsPolFibre σ o.xB.P Q ψ)
    (m : Fin o.xB.P.g) (u : epsR o.K₁ ⟶ o.xB.P.A) (uC : epsR ℂ ⟶ Q.A) (hu : L.IsLetter m u)
    (hC : IsVecOver σ ψ u uC) :
    ∃ x, Arch.IsLieNormAt Q uC (RingHom.id ℂ) x ∧ (0 < La → x ≤ Real.log (La * (L.ℓ m).n σ)) := by
  have hB := hG.2.2.2.1
  have hp : IsPolFibre (algebraMap (𝓞 o.K₁) o.K₁) o.B o.xB.P o.φB :=
    (isFibreOf_iff_isPolFibre (𝓞 o.K₁) o.K₁ (algebraMap (𝓞 o.K₁) o.K₁) o.B o.xB o.φB).1 hB
  obtain ⟨h, Hh⟩ := (GlobalTheory.CM.LieMetric.exists_unique_isHerm hU hL o.K₁ o.B
    (GlobalTheory.CM.GenFib.mk o.xB.P o.φB hp o.xB.v o.xB.basis)).1
  obtain ⟨w, hw1, hw2⟩ := hLg.2.2.1 m
  obtain rfl : u = w := by
    refine Over.OverMorphism.ext (hp.2.1.1.hom_ext ?_ ((Over.w u).trans (Over.w w).symm))
    unfold LamLetters.IsLetter at hu hw1
    cases hq : L.src m with
    | inl q => rw [hq] at hu hw1; exact hu.trans hw1.symm
    | inr q => rw [hq] at hu hw1; exact hu.trans hw1.symm
  have c₁ : IsCommMonObj o.xB.P.A := o.xB.P.isAb.comm
  have ht : IsTangent u := by
    rw [(LieComb.isLieComb_iff_tanExp _ _).1 hw2]
    exact LieComb.isTangent_tanExp o.xB.basis.1 _
  obtain ⟨uu, Hm, χ, z, hA, hz, hN⟩ := exists_isLieNormAt hU Q uC (hC.isTangent hQ.2.1 ht)
  refine ⟨_, hN, fun hLa => ?_⟩
  have e := GlobalTheory.CM.LieMetric.form_eq_pi_mul_hermForm hU hL o.K₁ o.B _ h Hh σ Q ψ uu Hm χ hQ hA
    _ _ _ _ _ _ z z hw2 hw2 hC hC hz hz
  have e' : Real.pi * (hermForm Hm z z).re = (h.form σ (L.U m) (L.U m)).re := by
    rw [e, Complex.re_ofReal_mul]
  have b := (lamLen_of_isHerm hU hL E H l c nΨ n' f o La hG L hLg hp h Hh σ).2 m
  have hd := GlobalTheory.LamF.Ind.lamInd E H l c hs nΨ n' f o La hG L hLg
  have hne : L.U m ≠ 0 := fun h0 => hd (Matrix.det_eq_zero_of_row_eq_zero m (congrFun h0))
  have hpos : 0 < (h.form σ (L.U m) (L.U m)).re := by
    have := (h.posDef σ 1 ![L.U m] (by simpa [linearIndependent_unique_iff] using hne)).diag_pos (i := 0)
    exact (Complex.pos_iff.1 this).1
  rw [e']
  have := Real.log_le_log hpos b
  rw [Real.log_pow] at this
  push_cast at this
  linarith
end GlobalTheory.ArcCM.NormTie
end
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries ComplexOrder
namespace GlobalTheory.ArcCM.NormTie
theorem lengths_eq_norms : Known → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (c : Coeff l) (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra c.F K₁] (a : ArcIn Dw l (RingHom.id c.F) K₁ (algebraMap c.F K₁)) (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR K₁)) (th : a.D₀.P.L.Sec) (jj : ℤ) (n' : ℕ) (La c₁ : ℝ) (s : CMIn a e th jj n' La c₁) (em : K₁ →+* ℂ), letI := H.starRing; Arch.IsThNormAt a.D₀.P a.D₀.rig th em (s.Tl.n em ^ 2) ∧ (∀ i, Arch.IsLieNormAt s.xΨ.P (s.xΨ.v i) em (Real.log ((s.ℓΨ i).n em))) ∧ (∀ i, Arch.IsLieNormAt s.x'.P (s.x'.v i) em (Real.log ((s.ℓ' i).n em))) ∧ ∀ (DC : Out.DegPre ℂ) (p : Out.IsPullDeg em a.D₀ DC), (∀ thC, ThBC p th thC → Arch.IsThNormAt DC.P DC.rig thC (RingHom.id ℂ) (s.Tl.n em ^ 2)) ∧ ∀ m (u : epsR K₁ ⟶ a.D₀.P.A) (uC : epsR ℂ ⟶ DC.P.A), s.L.IsLetter m u → uC.left ≫ prj p = spMap (dualMap em) ≫ u.left → ∃ x, Arch.IsLieNormAt DC.P uC (RingHom.id ℂ) x ∧ (0 < La → x ≤ Real.log (La * (s.L.ℓ m).n em)) := by
  intro hK E _ _ _ H Dw l c K₁ _ _ _ a e th jj n' La c₁ s em
  letI := H.starRing
  have hG := s.good
  have hA : KeyArchAt s.xB s.Tl s.LamL em := hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 em
  refine ⟨isThNormAt_of_keyArchAt hA s.xB em fun _ h => h,
    fun i => isLieNormAt_of_isVecLine (hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i) em,
    fun i => isLieNormAt_of_isVecLine (hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i) em, fun DC p => ⟨fun thC hC => ?_,
    fun m u uC hu hC => ?_⟩⟩
  · obtain ⟨hg', hn', v', hv', h⟩ := exists_keyPB p hC s.g_pos s.th_nz s.v s.basis
    exact isThNormAt_of_keyArchAt hA ⟨DC.P, hg', DC.rig, DC.rig_gen, thC, hn', v', hv'⟩ (RingHom.id ℂ) fun z hz =>
      GlobalTheory.KeyCancel.keyPB_cancel K₁ ℂ ℂ _ _ z em (RingHom.id ℂ) h (by rwa [RingHom.id_comp])
  · exact exists_letter_bound hK.theta hK.laws (fun _ => rfl) hG s.L s.L_good em DC.P (prj p) (isPolFibre_prj p)
      m u uC hu hC
end GlobalTheory.ArcCM.NormTie
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
set_option maxHeartbeats 1000000
theorem solution : Known → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (c : Coeff l) (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra c.F K₁] (a : ArcIn Dw l (RingHom.id c.F) K₁ (algebraMap c.F K₁)) (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR K₁)) (th : a.D₀.P.L.Sec) (jj : ℤ) (n' : ℕ) (La c₁ : ℝ) (s : CMIn a e th jj n' La c₁) (em : K₁ →+* ℂ), letI := H.starRing; Arch.IsThNormAt a.D₀.P a.D₀.rig th em (s.Tl.n em ^ 2) ∧ (∀ i, Arch.IsLieNormAt s.xΨ.P (s.xΨ.v i) em (Real.log ((s.ℓΨ i).n em))) ∧ (∀ i, Arch.IsLieNormAt s.x'.P (s.x'.v i) em (Real.log ((s.ℓ' i).n em))) ∧ ∀ (DC : Out.DegPre ℂ) (p : Out.IsPullDeg em a.D₀ DC), (∀ thC, ThBC p th thC → Arch.IsThNormAt DC.P DC.rig thC (RingHom.id ℂ) (s.Tl.n em ^ 2)) ∧ ∀ m (u : epsR K₁ ⟶ a.D₀.P.A) (uC : epsR ℂ ⟶ DC.P.A), s.L.IsLetter m u → uC.left ≫ prj p = spMap (dualMap em) ≫ u.left → ∃ x, Arch.IsLieNormAt DC.P uC (RingHom.id ℂ) x ∧ (0 < La → x ≤ Real.log (La * (s.L.ℓ m).n em)) := by
  first | exact @GlobalTheory.ArcCM.NormTie.lengths_eq_norms | exact GlobalTheory.ArcCM.NormTie.lengths_eq_norms | (intros; apply GlobalTheory.ArcCM.NormTie.lengths_eq_norms <;> assumption)
