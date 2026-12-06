-- Prove2me | solution 1 for GlobalTheory.ArcCM.CxFibre.exists_holUnif_of_exp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:01:27.315548+00:00
-- url     : https://prove2.me/submissions/6f0398a8-2948-4e20-aa18-648c216d75d4

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_8b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PrimAn
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_c7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcInTraceArc
import Definitions.hex_ab.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsInverseUnitTower
import Definitions.hex_15.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyUniformisationFibreTheta
import Definitions.hex_71.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RosatiAdjIffLamEq
import Definitions.hex_82.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RingActIffOAct
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullback
import Definitions.hex_67.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsOfCmTriplePullback
import Definitions.hex_3c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolUnifReparam
import Definitions.hex_5e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DeterminantConditionOfDiagonalCMAction
import Definitions.hex_0c.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsPELObjectOfPrimitivePeriodMapUniformised
import Definitions.hex_14.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HasGenPull
import Definitions.hex_78.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TripleProductTorusPeriodicBounded
import Definitions.hex_16.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSymmetricIffExistsGen
import Definitions.hex_23.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsComplexArcDatumCmFibre
import Theorems.hex_6c.hex_72.Thm_GlobalTheory_FibreUnif_eq_zero_of_smul_mem_countable
import Theorems.hex_95.hex_76.Thm_GlobalTheory_FibreUnif_int_eq_of_exp_eq
import Theorems.hex_31.hex_87.Thm_GlobalTheory_FibreUnif_isHolTo_of_isPullback
import Theorems.hex_96.hex_5c.Thm_GlobalTheory_FibreUnif_surjective_of_countable
import Theorems.hex_1f.hex_94.Thm_GlobalTheory_FibreUnif_unitOn_injective
import Theorems.hex_84.hex_2a.Thm_GlobalTheory_FibreUnif_weil_eq_of_grpPullback
import Theorems.hex_24.hex_d9.Thm_GlobalTheory_existsUnique_linear_lift_of_isHolTo
import Theorems.hex_3c.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mul_left_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.ArcCM GlobalTheory.ArcCM.CxFibre
open FibreUnif
theorem solution (hT : ThetaUnifAV) {S : Scheme.{0}} {G : Over S} [GrpObj G] {L₀ : LB G.left}
    (hL₀ : L₀.IsLB) (t : Sp ℂ ⟶ S) (P : Out.PolAV (Sp ℂ)) (rig : LB.Gen (P.L.pull (eSec P.A))) (hrig : rig.IsGen)
    (φ : P.A.left ⟶ G.left) (hp : IsGrpPullback P.A G t φ) (hiso : LBIso P.L (L₀.pull φ)) {g : ℕ}
    (Λ : Submodule ℤ (Fin g → ℂ)) (hd : DiscreteTopology Λ) (hfull : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤)
    (Hm : Matrix (Fin g) (Fin g) ℂ) (herm : Hm.IsHermitian) (pos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm Hm z z).re)
    (Ef : Λ → Λ → ℤ) (hEf' : ∀ a b : Λ, (Ef a b : ℝ) = (hermForm Hm a b).im)
    (e : (Fin g → ℂ) → (Over.mk t ⟶ G)) (holG : IsHolTo Set.univ fun z => (e z).left)
    (add : ∀ z w, e (z + w) = e z * e w) (onto : Function.Surjective e) (ker : ∀ z, e z = 1 ↔ z ∈ Λ)
    (weil : ∀ (k : ℕ) (a b : Λ) (c : ℂˣ), 0 < k →
      (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (Ef a b : ℂ) / k) →
      Out.WeilIs G L₀ k (e ((k : ℂ)⁻¹ • (a : Fin g → ℂ))) (e ((k : ℂ)⁻¹ • (b : Fin g → ℂ))) (unitOn c)) :
    ∃ (u : HolUnif P.A P.L g) (χ : u.Λ → ℂ), g = P.g ∧ u.Λ = Λ ∧ u.IsAH Hm χ ∧ u.IsRig rig ∧
      (∀ (j : ℕ) θ, u.IsThetaFn Hm χ j θ → ∃ s, u.IsFnPow j s θ) ∧ ∀ z, (u.ex z).left ≫ φ = (e z).left := by
  obtain ⟨w, hw⟩ := hiso
  obtain ⟨u, Hm₀, χ, Ef₀, hAH, hR, ht₁, ht₂, -, hth, hEf, -, hweil⟩ := hT P rig hrig
  have inj : ∀ x y : 𝟙_ (Over (Sp ℂ)) ⟶ P.A, x.left ≫ φ = y.left ≫ φ → x = y := fun x y h =>
    Over.OverMorphism.ext (hp.1.hom_ext h (by rw [Over.w x, Over.w y]))
  have lift : ∀ x₀ : Over.mk t ⟶ G, ∃ x : 𝟙_ (Over (Sp ℂ)) ⟶ P.A, x.left ≫ φ = x₀.left := fun x₀ =>
    ⟨Over.homMk (hp.1.lift x₀.left (𝟙 _) ((Over.w x₀).trans (Category.id_comp _).symm)) (hp.1.lift_snd _ _ _),
      hp.1.lift_fst _ _ _⟩
  choose Φ hΦ using lift
  have Φmul : ∀ x y, Φ (x * y) = Φ x * Φ y := fun x y => inj _ _ (by
    rw [hΦ, ← hp.2 _ (Φ x) (Φ y) (pushPt hp.1.w (Φ x)) (pushPt hp.1.w (Φ y)) rfl rfl]
    exact mul_left_congr (Category.id_comp _).symm _ _ _ _ (hΦ x).symm (hΦ y).symm)
  have Φinj : Function.Injective Φ := fun x y h => Over.OverMorphism.ext (by rw [← hΦ, ← hΦ, h])
  have Φsurj : Function.Surjective Φ := fun x =>
    ⟨Over.homMk (x.left ≫ φ) ((Over.w (pushPt hp.1.w x)).trans (Category.id_comp _)), inj _ _ (hΦ _)⟩
  have Φone : Φ 1 = 1 := by
    have := Φmul 1 1
    rw [_root_.mul_one] at this
    exact left_eq_mul.1 this
  have hol : IsHolTo (Set.univ : Set (Fin g → ℂ)) (fun z => (Φ (e z)).left) :=
    isHolTo_of_isPullback hp.1 (e := fun z => (Φ (e z)).left) (fun z => Over.w (Φ (e z)))
      (by simpa only [hΦ] using holG)
  obtain ⟨F, hF, -⟩ := GlobalTheory.existsUnique_linear_lift_of_isHolTo P.A P.isAb P.L P.g g u ht₁ ht₂ (fun z => Φ (e z))
    (fun z z' => by rw [add, Φmul]) hol
  have hΛ : ∀ z, F z ∈ u.Λ ↔ z ∈ Λ := fun z => by
    rw [← u.ker, hF, ← ker, ← Φone, Φinj.eq_iff]
  have cΛ : (u.Λ : Set (Fin P.g → ℂ)).Countable := by
    have := u.discrete
    exact (countable_of_Lindelof_of_discrete : Countable u.Λ)
  have cP : (Λ : Set (Fin g → ℂ)).Countable := (countable_of_Lindelof_of_discrete : Countable Λ)
  have Finj : Function.Injective F := (injective_iff_map_eq_zero F).2 fun z hz =>
    eq_zero_of_smul_mem_countable cP fun t => (hΛ _).1 (by rw [map_smul, hz, smul_zero]; exact u.Λ.zero_mem)
  have Fsurj : Function.Surjective F := surjective_of_countable F cΛ fun v => by
    obtain ⟨x₀, hx₀⟩ := Φsurj (u.ex v)
    obtain ⟨z, rfl⟩ := onto x₀
    refine ⟨z, (u.ker _).1 ?_⟩
    have := u.ex_add (v - F z) (F z)
    rw [sub_add_cancel, hF, hx₀] at this
    exact right_eq_mul.1 this
  have hex : ∀ z, (u.ex (F z)).left ≫ φ = (e z).left := fun z => by rw [hF, hΦ]
  have him : ∀ a ∈ Λ, ∀ b ∈ Λ, (hermForm Hm₀ (F a) (F b)).im = (hermForm Hm a b).im := fun a ha b hb => by
    let a' : u.Λ := ⟨F a, (hΛ _).2 ha⟩
    let b' : u.Λ := ⟨F b, (hΛ _).2 hb⟩
    refine (hEf a' b').symm.trans ((congrArg _ (int_eq_of_exp_eq fun k hk => ?_)).trans (hEf' ⟨a, ha⟩ ⟨b, hb⟩))
    have h₁ := hweil k a' b' (Units.mk0 _ (Complex.exp_ne_zero _)) hk rfl
    have h₂ := weil k ⟨a, ha⟩ ⟨b, hb⟩ (Units.mk0 _ (Complex.exp_ne_zero _)) hk rfl
    have : Subsingleton (Sp ℂ) := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
    have h₃ := weil_eq_of_grpPullback hp hL₀ P.isLB w hw (Z := Sp ℂ) (t := t) (t' := 𝟙 _)
      (Category.id_comp _).symm k (u.ex ((k : ℂ)⁻¹ • F a)) (u.ex ((k : ℂ)⁻¹ • F b)) _ _
      (by rw [← hex, map_smul]) (by rw [← hex, map_smul]) _ _ h₁ h₂
    exact congrArg Units.val (unitOn_injective h₃)
  have hH : ∀ z z', hermForm Hm₀ (F z) (F z') = hermForm Hm z z' := by
    have e : (PeriodObject.imForm Hm₀).compl₁₂ (F.restrictScalars ℝ) (F.restrictScalars ℝ) = PeriodObject.imForm Hm :=
      LinearMap.ext_on hfull fun z hz => LinearMap.ext_on hfull fun z' hz' => him z hz z' hz'
    have im : ∀ z z', (hermForm Hm₀ (F z) (F z')).im = (hermForm Hm z z').im := fun z z' =>
      LinearMap.congr_fun (LinearMap.congr_fun e z) z'
    intro z z'
    refine Complex.ext ?_ (im z z')
    have := im (Complex.I • z) z'
    simpa [hermForm, smul_dotProduct] using this
  let T := LinearEquiv.ofBijective F ⟨Finj, Fsurj⟩
  have hg : g = P.g := by simpa using T.finrank_eq
  subst hg
  refine ⟨holUnifReparam u T (fun _ => 1) (differentiable_const _) (fun _ => one_ne_zero), fun l => χ ⟨F l, l.2⟩, rfl,
    Submodule.ext hΛ, ⟨herm, pos, fun l => hAH.2.2.1 _, fun l i z hz => ?_⟩, fun j hj => ?_, fun j θ hθ => ?_, hex⟩
  · have := hAH.2.2.2 ⟨F l, l.2⟩ i (F z) hz
    change u.fr i (F z) / 1 = _ * Complex.exp (_ * hermForm Hm z l + _ * hermForm Hm l l) * (u.fr i (F (z + l)) / 1)
    rw [div_one, div_one, map_add, ← hH, ← hH]
    exact this
  · change u.fr _ (F 0) / 1 = _
    rw [map_zero, div_one]
    exact hR j hj
  · obtain ⟨s, hs, -⟩ := (hth j).2 (fun z => θ (T.symm z))
      ⟨hθ.1.comp T.symm.toContinuousLinearEquiv.differentiable, fun l z => by
        have h := hθ.2 ⟨T.symm l, show T (T.symm l) ∈ u.Λ by simp⟩ (T.symm z)
        have a : ∀ v, F (T.symm v) = v := T.apply_symm_apply
        simp only [← hH, a] at h
        beta_reduce
        rw [map_add]
        exact h⟩
    refine ⟨s, fun i z hz => ?_⟩
    have := hs i (T z) hz
    beta_reduce at this
    rw [T.symm_apply_apply] at this
    change _ = θ z * (u.fr _ (T z) / 1) ^ j
    rw [div_one]
    exact this
