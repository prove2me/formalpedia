-- Prove2me | solution 1 for GlobalTheory.BKLatticeCochain.lift_iff_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:19:44.011626+00:00
-- url     : https://prove2.me/submissions/87a1aa87-6051-49df-9e2c-3f1157e888ee

import Mathlib
import Definitions.hex_cc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFCocIff
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalGaloisRepInvariantsFromFractionRing
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_79.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CrystallineCharacterRatio
import Definitions.hex_5e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftBlochKatoCocycleIffOrthogonalLattice
import Theorems.hex_8a.hex_3e.Thm_GlobalTheory_BKLatticeCochain_lift_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_4e.Thm_Formalism_MainNotions_BlochKatoReduction_Gen_Tgl_coe
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_LocalIntegers_good_integers
import Theorems.hex_f0.hex_fc.Thm_GlobalTheory_PrimeToInertia_continuous_Tdual
import Theorems.hex_4d.hex_02.Thm_GlobalTheory_PrimeToInertia_continuous_Tmat
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_Survey_CrystallineCharacterRatio_chi_eq_cyc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BKLatticeCochain
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.ResDual
namespace GlobalTheory.BKLatticeCochain
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X) (i : X.Tw) (s : X.Sig i), GalHyp bkP i s → ∀ ρ, IsDual i s ρ → ∀ (v : PlE D.host) (hv : v ∈ placesOver D.host.E (X.l i)) (ϖ : X.O0 i), Irreducible ϖ → ∀ y : ↥(DecV N v) → Fin D.R.r → X.O0 i, (∀ a, IsLocallyConstant fun g => IsLocalRing.residue (X.O0 i) (y g a)) → (∀ g h a, y (g * h) a - (y g a + (Tdual i s g.1).mulVec (y h) a) ∈ IsLocalRing.maximalIdeal (X.O0 i)) → ((∃ y', IsFCoc bkP i v hv ρ y' ∧ ∀ g a, y' g a - y g a ∈ IsLocalRing.maximalIdeal (X.O0 i)) ↔ ∀ d, IsFCoc bkP i v hv (Tgl i s) d → ∃ f : ↥(DecV N v) → Formalism.BasicNotions.KmodO (X.O0 i), IsLocallyConstant f ∧ ∀ g h, (Submodule.Quotient.mk ((algebraMap (X.O0 i) (FractionRing (X.O0 i)) ϖ)⁻¹ * algebraMap (X.O0 i) (FractionRing (X.O0 i)) (d g ⬝ᵥ (Tdual i s g.1).mulVec (y h))) : Formalism.BasicNotions.KmodO (X.O0 i)) = ((eps0 X i g.1 : (X.O0 i)ˣ) : X.O0 i) • f h - f (g * h) + f g) := by
  intro D N X bkP i s h ρ hρ v hv ϖ hϖ y hy hyc
  let Bw := bkP.br i v hv
  letI : Algebra (X.O0 i) ↥Bw.LL.1 := Bw.toLL.toAlgebra
  have hG0 := (GlobalTheory.LocalIntegers.good_integers (X.l i) Bw.LL).1
  haveI : IsTopologicalRing ↥Bw.LL.1 := hG0.2.2.2.1
  have hG : Formalism.MainNotions.N.GoodO (Qp := ℚ_[X.l i]) ↥Bw.LL.1 (X.O0 i) := by
    obtain ⟨⟨_, -, hfr⟩, h1, h2, h3, h4⟩ := hG0
    refine ⟨⟨inferInstance, inferInstance, ?_⟩, h1, h2, h3, ?_⟩
    · exact IsFractionRing.of_ringEquiv_left Bw.eO fun _ => rfl
    · convert h4 using 1
      exact Bw.eO.surjective.range_comp (algebraMap ↥(Loc.OL Bw.LL) ↥Bw.LL.1)
  refine lift_iff (PDv bkP i v hv) Bw.e Bw.e_cont Bw.e_symm_cont hG
    (h.2.2.2.2.2.1 (X.l i) Bw.Kw).2.2 (repV bkP i v hv (Tgl i s)) (repV bkP i v hv ρ)
    (fun g => Tmat i s g.1) (fun g => Tdual i s g.1) (fun g => ((eps0 X i g.1 : (X.O0 i)ˣ) : X.O0 i))
    (fun g x => ?_) (fun g x => ?_) (GlobalTheory.BKDimNoInv.rep_continuous Bw _ ?_) (GlobalTheory.BKDimNoInv.rep_continuous Bw _ ?_)
    (fun g => ?_) (fun g => ?_) ?_ ϖ hϖ y hy hyc
  · rw [GlobalTheory.BKDimNoInv.rep_apply, MulEquiv.symm_apply_apply, ← Tgl_coe]
    rfl
  · rw [GlobalTheory.BKDimNoInv.rep_apply, MulEquiv.symm_apply_apply, ← hρ]
    rfl
  · change Continuous fun g : ↥(DecV N v) => ((Tgl i s g.1 : GL (Fin D.R.r) (X.O0 i)) : Matrix (Fin D.R.r) (Fin D.R.r) (X.O0 i))
    simp_rw [Tgl_coe]
    exact (GlobalTheory.PrimeToInertia.continuous_Tmat i s).comp continuous_subtype_val
  · change Continuous fun g : ↥(DecV N v) => ((ρ g.1 : GL (Fin D.R.r) (X.O0 i)) : Matrix (Fin D.R.r) (Fin D.R.r) (X.O0 i))
    simp_rw [hρ _]
    exact (GlobalTheory.PrimeToInertia.continuous_Tdual i s).comp continuous_subtype_val
  · have h1 := (D.loc (X.l i)).PD_χ Bw.Kw (Bw.e g)
    have h2 := GlobalTheory.Survey.CrystallineCharacterRatio.chi_eq_cyc (D.loc (X.l i)) Bw.j g.1 (Bw.e g : Loc.GQ (X.l i)) (Bw.e_comm g)
    change algebraMap ↥(Loc.OL Bw.LL) ↥Bw.LL.1 (Bw.eO (algebraMap ℤ_[X.l i] (X.O0 i) _)) =
      algebraMap ℚ_[X.l i] ↥Bw.LL.1 ((((D.loc (X.l i)).PD Bw.Kw).χ (Bw.e g) : ℚ_[X.l i]ˣ) : ℚ_[X.l i])
    rw [h1, h2, Bw.eO_alg]
    rfl
  · have h3 : IsUnit (Tmat i s g.1).det := by
      rw [← Tgl_coe]; exact Matrix.isUnits_det_units _
    rw [Tdual, Matrix.mul_smul, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ h3, Matrix.transpose_one]
  · have h1 := (h.1.2.1 v hv (Tgl i s) (Or.inr rfl)).1
    exact Eq.trans h1 (congrArg (Module.finrank ℚ_[X.l i] ↥Bw.Kw.1 * ·) (Module.finrank_fin_fun ↥Bw.LL.1).symm)
end GlobalTheory.BKLatticeCochain
