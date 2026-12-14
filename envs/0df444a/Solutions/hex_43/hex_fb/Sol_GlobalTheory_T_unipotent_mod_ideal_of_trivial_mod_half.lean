-- Prove2me | solution 1 for GlobalTheory.T.unipotent_mod_ideal_of_trivial_mod_half
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:41:57.879731+00:00
-- url     : https://prove2.me/submissions/f92d4452-f069-4ade-8f5d-594f57da2fcf

import Mathlib
import Definitions.hex_6e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentModIdealOfTrivialModHalf
import Mathlib
import Definitions.hex_a1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunModel
import Definitions.hex_03.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentModIdealOfTrivialModHalfStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.CovTop Formalism.L2.Pj GlobalTheory.FormTies GlobalTheory.Shares GlobalTheory.ShareOn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

namespace P2M_43fb1df6

/-- Linear maps preserve `I • ⊤`. -/
theorem map_mem_smul_top {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (I : Ideal R) (g : M →ₗ[R] N) {x : M}
    (hx : x ∈ I • (⊤ : Submodule R M)) : g x ∈ I • (⊤ : Submodule R N) := by
  have h : I • (⊤ : Submodule R M) ≤ (I • (⊤ : Submodule R N)).comap g := by
    rw [Submodule.smul_le]
    intro a ha m _
    rw [Submodule.mem_comap, LinearMap.map_smul]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  exact h hx

/-- The key ring-theoretic step: if `(a - 1)^r` maps into `I • ⊤` then so does `(a^n - 1)^r`. -/
theorem zpow_sub_one_pow {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (I : Ideal R) (r : ℕ) (u : (Module.End R A)ˣ)
    (hu : ∀ x : A, (((u : Module.End R A) - 1) ^ r) x ∈ I • (⊤ : Submodule R A)) (n : ℤ) :
    ∀ x : A, (((↑(u ^ n) : Module.End R A) - 1) ^ r) x ∈ I • (⊤ : Submodule R A) := by
  -- natural powers first
  have hnat : ∀ m : ℕ, ∀ x : A,
      (((↑(u ^ m) : Module.End R A) - 1) ^ r) x ∈ I • (⊤ : Submodule R A) := by
    intro m x
    set a : Module.End R A := (u : Module.End R A) with ha
    have hcomm : Commute (a - 1) (∑ i ∈ Finset.range m, a ^ i) := by
      show (a - 1) * (∑ i ∈ Finset.range m, a ^ i) = (∑ i ∈ Finset.range m, a ^ i) * (a - 1)
      rw [mul_geom_sum, geom_sum_mul]
    have hval : (↑(u ^ m) : Module.End R A) - 1 = (a - 1) * ∑ i ∈ Finset.range m, a ^ i := by
      rw [mul_geom_sum, Units.val_pow_eq_pow_val]
    rw [hval, hcomm.mul_pow, Module.End.mul_apply]
    exact hu _
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · intro x
    rw [zpow_natCast]
    exact hnat m x
  · intro x
    set v : (Module.End R A)ˣ := u ^ m with hv
    have hinv : (↑(u ^ (-(m : ℤ))) : Module.End R A) = ↑v⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    have heq : (↑v⁻¹ : Module.End R A) - 1 = (-(↑v⁻¹ : Module.End R A)) * ((↑v : Module.End R A) - 1) := by
      rw [neg_mul, mul_sub, Units.inv_mul, mul_one, neg_sub]
    have hcomm : Commute (-(↑v⁻¹ : Module.End R A)) ((↑v : Module.End R A) - 1) := by
      show (-(↑v⁻¹ : Module.End R A)) * ((↑v : Module.End R A) - 1)
        = ((↑v : Module.End R A) - 1) * (-(↑v⁻¹ : Module.End R A))
      rw [neg_mul, mul_neg, mul_sub, sub_mul, Units.inv_mul, Units.mul_inv, mul_one, one_mul]
    rw [hinv, heq, hcomm.mul_pow, Module.End.mul_apply]
    exact map_mem_smul_top I _ (hnat m x)

end P2M_43fb1df6

theorem solution : ∀ {E : Type} [Field E] [NumberField E] {r : ℕ} (L' : Submodule (𝓞 E) (Fin r → E)) (Mb P : Ideal (𝓞 E)), Mb ≤ P →
    ∀ {A : Type} [AddCommGroup A] [Module (𝓞 E) A] (φ : A ≃ₗ[𝓞 E] (L' ⧸ (Mb • (⊤ : Submodule (𝓞 E) L'))))
      (ℓ : A ≃ₗ[𝓞 E] A) (n : ℤ),
    (∀ x : A, ((ℓ.toLinearMap - LinearMap.id : Module.End (𝓞 E) A) ^ r) x ∈ P • (⊤ : Submodule (𝓞 E) A)) →
    ∀ γ t : Matrix (Fin r) (Fin r) E, (∀ w ∈ L', Matrix.mulVec γ w ∈ L') → (∀ w ∈ L', Matrix.mulVec γ w - w ∈ Mb • L') →
    (∀ w : L', ∃ hw : Matrix.mulVec t w ∈ L',
      Submodule.Quotient.mk (p := Mb • (⊤ : Submodule (𝓞 E) L')) ⟨_, hw⟩ = φ ((ℓ ^ n) (φ.symm (Submodule.Quotient.mk w)))) →
    ∀ w ∈ L', Matrix.mulVec ((γ * t - 1) ^ r) w ∈ P • L' := by
  intro E _ _ r L' Mb P hMbP A _ _ φ ℓ n hℓ γ t hγL hγMb ht w hw
  -- the unit of `End A` corresponding to `ℓ`
  set u : (Module.End (𝓞 E) A)ˣ :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (𝓞 E) A).symm ℓ with hu_def
  have hℓu : LinearMap.GeneralLinearGroup.generalLinearEquiv (𝓞 E) A u = ℓ :=
    MulEquiv.apply_symm_apply _ _
  have hu : ∀ x : A, (((u : Module.End (𝓞 E) A) - 1) ^ r) x ∈ P • (⊤ : Submodule (𝓞 E) A) := by
    intro x
    have h1 : (u : Module.End (𝓞 E) A) = ℓ.toLinearMap := by
      rw [← LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap, hℓu]
    rw [h1, Module.End.one_eq_id]
    exact hℓ x
  have hpow : ∀ y : A, (ℓ ^ n) y = (↑(u ^ n) : Module.End (𝓞 E) A) y := by
    intro y
    rw [← hℓu, ← map_zpow]
    rfl
  set D : Module.End (𝓞 E) A := (↑(u ^ n) : Module.End (𝓞 E) A) - 1 with hD
  have hDr : ∀ y : A, (D ^ r) y ∈ P • (⊤ : Submodule (𝓞 E) A) :=
    P2M_43fb1df6.zpow_sub_one_pow P r u hu n
  -- `t` and `γ * t - 1` preserve `L'`
  have htL : ∀ v ∈ L', Matrix.mulVec t v ∈ L' := fun v hv => (ht ⟨v, hv⟩).1
  have hFL : ∀ v ∈ L', (((γ * t - 1).mulVecLin).restrictScalars (𝓞 E)) v ∈ L' := by
    intro v hv
    show Matrix.mulVec (γ * t - 1) v ∈ L'
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    exact L'.sub_mem (hγL _ (htL v hv)) hv
  set f : L' →ₗ[𝓞 E] L' := (((γ * t - 1).mulVecLin).restrictScalars (𝓞 E)).restrict hFL with hf
  have hf_apply : ∀ z : L', (f z : Fin r → E) = Matrix.mulVec (γ * t - 1) (z : Fin r → E) := fun z => rfl
  have hfk : ∀ (k : ℕ) (z : L'),
      ((f ^ k) z : Fin r → E) = Matrix.mulVec ((γ * t - 1) ^ k) (z : Fin r → E) := by
    intro k
    induction k with
    | zero =>
      intro z
      rw [pow_zero, pow_zero, Module.End.one_apply, Matrix.one_mulVec]
    | succ k ih =>
      intro z
      rw [pow_succ', pow_succ', Module.End.mul_apply, hf_apply, ih, Matrix.mulVec_mulVec]
  -- comparing `I • L'` (in the ambient space) with `I • ⊤` (inside `L'`)
  have hmapI : ∀ I : Ideal (𝓞 E),
      I • L' = (I • (⊤ : Submodule (𝓞 E) L')).map L'.subtype := by
    intro I
    rw [Submodule.map_smul'', Submodule.map_subtype_top]
  have hmem : ∀ (I : Ideal (𝓞 E)) (z : L'),
      (z : Fin r → E) ∈ I • L' → z ∈ I • (⊤ : Submodule (𝓞 E) L') := by
    intro I z hz
    rw [hmapI I] at hz
    obtain ⟨y, hy, hyz⟩ := hz
    have hyz' : y = z := Subtype.ext hyz
    rw [← hyz']
    exact hy
  have hmem' : ∀ (I : Ideal (𝓞 E)) (z : L'),
      z ∈ I • (⊤ : Submodule (𝓞 E) L') → (z : Fin r → E) ∈ I • L' := by
    intro I z hz
    rw [hmapI I]
    exact ⟨z, hz, rfl⟩
  -- the action of `f` on the quotient
  have hstep : ∀ z : L', Submodule.Quotient.mk (p := Mb • (⊤ : Submodule (𝓞 E) L')) (f z)
      = φ (D (φ.symm (Submodule.Quotient.mk z))) := by
    intro z
    obtain ⟨htz, hq⟩ := ht z
    have hgtz : Matrix.mulVec γ (Matrix.mulVec t (z : Fin r → E)) ∈ L' := hγL _ htz
    have hfz : f z = (⟨Matrix.mulVec γ (Matrix.mulVec t (z : Fin r → E)), hgtz⟩ : L') - z := by
      apply Subtype.ext
      rw [hf_apply, Submodule.coe_sub, Matrix.sub_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec]
    have hgt : Submodule.Quotient.mk (p := Mb • (⊤ : Submodule (𝓞 E) L'))
        (⟨Matrix.mulVec γ (Matrix.mulVec t (z : Fin r → E)), hgtz⟩ : L')
        = Submodule.Quotient.mk (p := Mb • (⊤ : Submodule (𝓞 E) L'))
          (⟨Matrix.mulVec t (z : Fin r → E), htz⟩ : L') := by
      rw [Submodule.Quotient.eq]
      apply hmem
      rw [Submodule.coe_sub]
      exact hγMb _ htz
    rw [hfz, Submodule.Quotient.mk_sub, hgt, hq, hD, LinearMap.sub_apply, Module.End.one_apply,
      map_sub, LinearEquiv.apply_symm_apply, hpow]
  have hiter : ∀ (k : ℕ) (z : L'), Submodule.Quotient.mk (p := Mb • (⊤ : Submodule (𝓞 E) L'))
      ((f ^ k) z) = φ ((D ^ k) (φ.symm (Submodule.Quotient.mk z))) := by
    intro k
    induction k with
    | zero =>
      intro z
      rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply,
        LinearEquiv.apply_symm_apply]
    | succ k ih =>
      intro z
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hstep, ih,
        LinearEquiv.symm_apply_apply]
  -- conclusion
  set z : L' := (f ^ r) ⟨w, hw⟩ with hz
  have hzq : Submodule.Quotient.mk (p := Mb • (⊤ : Submodule (𝓞 E) L')) z
      ∈ P • (⊤ : Submodule (𝓞 E) (L' ⧸ (Mb • (⊤ : Submodule (𝓞 E) L')))) := by
    rw [hz, hiter]
    exact P2M_43fb1df6.map_mem_smul_top P φ.toLinearMap (hDr _)
  have hzP : z ∈ P • (⊤ : Submodule (𝓞 E) L') := by
    have htop : P • (⊤ : Submodule (𝓞 E) (L' ⧸ (Mb • (⊤ : Submodule (𝓞 E) L'))))
        = (P • (⊤ : Submodule (𝓞 E) L')).map (Mb • (⊤ : Submodule (𝓞 E) L')).mkQ := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
    rw [htop] at hzq
    obtain ⟨y, hy, hyz⟩ := hzq
    have hdiff : z - y ∈ Mb • (⊤ : Submodule (𝓞 E) L') := by
      rw [← Submodule.Quotient.eq]
      exact hyz.symm
    have hdiff' : z - y ∈ P • (⊤ : Submodule (𝓞 E) L') := Submodule.smul_mono_left hMbP hdiff
    have := Submodule.add_mem _ hdiff' hy
    rwa [sub_add_cancel] at this
  have hfinal := hmem' P z hzP
  rw [hz, hfk] at hfinal
  exact hfinal
