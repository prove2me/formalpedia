-- Prove2me | Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T09:23:52.424635+00:00
-- url     : https://prove2.me/theorems/e2167c23-bbd9-5afd-9d6f-321e0b3eb8f0
-- title:
--   To Nat Length Eq Range Add Range
-- statement:
--   Definitions and structural lemmas for To Nat Length Eq Range Add Range, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToNatLengthEqRangeAddRange.lean

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_7d.hex_e7.Thm_GlobalTheory_IsGradedMap_liftQ
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d6.hex_93.Thm_GlobalTheory_LB_nonempty_iso_of_lbIso
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_41.hex_06.Thm_GlobalTheory_Twist_nonempty_iso_of_lbIso
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_f2.hex_ac.Thm_GlobalTheory_diffVanish_pow_int
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_34.hex_d3.Thm_GlobalTheory_multiDiff_pow
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_5c.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_mem_of_cover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
namespace GlobalTheory.Vert
section Length
variable {R : Type*} [CommRing R]
end Length
section Chi
variable {X Y : Scheme.{0}} (R : Type) [CommRing R] [Algebra R Γ(X, ⊤)]
structure FiniteLenCoh (F : X.Modules) : Prop where

  ne_top : ∀ n, Module.length R (coh F n) ≠ ⊤

  eventually_zero : ∃ N, ∀ n, N ≤ n → Subsingleton (coh F n)
def chiLen (F : X.Modules) : ℤ := ∑ᶠ n, (-1 : ℤ) ^ n * (Module.length R (coh F n)).toNat
variable {F G : X.Modules} {S : ShortComplex X.Modules}
theorem chiLen_eq_of_linearEquiv [Algebra R Γ(Y, ⊤)] {H : Y.Modules}
    (e : ∀ n, coh F n ≃ₗ[R] coh H n) : chiLen R F = chiLen R H :=
  finsum_congr fun n => by rw [(e n).length_eq]
theorem chiLen_congr (e : F ≅ G) : chiLen R F = chiLen R G :=
  chiLen_eq_of_linearEquiv R fun n => cohOn.mapIso R ⊤ n e
variable {R}
namespace FiniteLenCoh
end FiniteLenCoh
end Chi
section Twists
variable {X Y : Scheme.{0}} (R : Type) [CommRing R] [Algebra R Γ(X, ⊤)]
def FiniteLenTwists (F : X.Modules) : Prop := ∀ M : LB X, M.IsLB → FiniteLenCoh R (twist F M)
def chiLenPic (F : X.Modules) : Pic X → ℤ :=
  Quotient.lift (fun M => chiLen R (twist F M.1)) fun M N h =>
    (Twist.nonempty_iso_of_lbIso M.2 N.2 h).elim (chiLen_congr R)
def interLen {ι : Type} [Fintype ι] (F : X.Modules) (L : ι → LB X) : ℤ :=
  ∑ S : Finset ι, (-1 : ℤ) ^ S.card * chiLen R (twist F (lbInvProd L S))
variable {F G : X.Modules} {M N : LB X} {S : ShortComplex X.Modules}
variable (F) in

@[simp] theorem chiLenPic_cls (hM : M.IsLB) : chiLenPic R F (cls M hM) = chiLen R (twist F M) := rfl
variable {R}
end Twists
section Sym
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable (G) in

abbrev SymQ : Type _ := SymmetricAlgebra ℚ (ℚ ⊗[ℤ] G)
def symOf : G →+ SymQ G :=
  (SymmetricAlgebra.ι ℚ _).toAddMonoidHom.comp (TensorProduct.mk ℤ ℚ G 1).toAddMonoidHom
theorem symOf_apply (g : G) : symOf g = SymmetricAlgebra.ι ℚ _ ((1 : ℚ) ⊗ₜ[ℤ] g) := rfl
def symLift {A : Type*} [CommRing A] [Algebra ℚ A] (f : G →+ A) : SymQ G →ₐ[ℚ] A :=
  SymmetricAlgebra.lift (LinearMap.liftBaseChange ℚ f.toIntLinearMap)
@[simp] theorem symLift_symOf {A : Type*} [CommRing A] [Algebra ℚ A] (f : G →+ A) (g : G) :
    symLift f (symOf g) = f g := by
  simp [symLift, symOf_apply]
def symMap (f : G →+ H) : SymQ G →ₐ[ℚ] SymQ H := symLift (symOf.comp f)
@[simp] theorem symMap_symOf (f : G →+ H) (g : G) : symMap f (symOf g) = symOf (f g) :=
  symLift_symOf _ g
variable (G) in

def symDeg (n : ℕ) : Submodule ℚ (SymQ G) :=
  Submodule.span ℚ (Set.range fun g : Fin n → G => ∏ i, symOf (g i))
variable {φ ψ : G → ℤ} {d : ℕ}
theorem exists_topForm (h : DiffVanish (d + 1) φ) : ∃ l : SymQ G →ₗ[ℚ] ℚ,
    ∀ (ι : Type) [Fintype ι] (g : ι → G),
      l (∏ i, symOf (g i)) = if Fintype.card ι = d then ((multiDiff g φ 0 : ℤ) : ℚ) else 0 := by
  classical
  let f : Multiset G → ℚ := fun s =>
    if s.card = d then (shiftAct G ℤ (s.map diffElt).prod φ 0 : ℚ) else 0
  have hf (a b : G) (s : Multiset G) : f (s + {a + b}) = f (s + {a}) + f (s + {b}) := by
    simp only [f, Multiset.card_add, Multiset.card_singleton, Multiset.map_add,
      Multiset.map_singleton, Multiset.prod_add, Multiset.prod_singleton]
    split_ifs with hs
    · have : (s.map diffElt).prod * (diffElt a * diffElt b) ∈ diffIdeal G ^ (d + 1) := by
        rw [← hs, add_assoc, pow_add, pow_add, pow_one]
        refine Ideal.mul_mem_mul ?_ (Ideal.mul_mem_mul (diffElt_mem a) (diffElt_mem b))
        induction s using Quotient.inductionOn with
        | h s =>
          have := prod_diffElt_mem Finset.univ s.get
          rw [← List.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get] at this
          simpa using this
      rw [diffElt_add, mul_sub, mul_add, map_sub, map_add, LinearMap.sub_apply,
        h.shiftAct_eq_zero this]
      simp
    · simp
  let l : MvPolynomial G ℚ →ₗ[ℚ] ℚ :=
    (MvPolynomial.basisMonomials G ℚ).constr ℚ fun m => f (Finsupp.toMultiset m)
  have hl (m : G →₀ ℕ) : l (MvPolynomial.monomial m 1) = f (Finsupp.toMultiset m) :=
    (MvPolynomial.basisMonomials G ℚ).constr_basis ℚ _ m
  let J : Ideal (MvPolynomial G ℚ) := Ideal.span (Set.range fun p : G × G =>
    MvPolynomial.X (p.1 + p.2) - (MvPolynomial.X p.1 + MvPolynomial.X p.2))
  have hJ : J.restrictScalars ℚ ≤ LinearMap.ker l := by
    intro x hx
    suffices ∀ r, l (r * x) = 0 by simpa using this 1
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      intro r
      induction r using MvPolynomial.induction_on' with
      | monomial m c =>
        rw [show MvPolynomial.monomial m c = c • MvPolynomial.monomial m (1 : ℚ) by
          simp [MvPolynomial.smul_monomial], smul_mul_assoc, map_smul]
        simp only [mul_sub, mul_add, map_sub, map_add, MvPolynomial.X,
          MvPolynomial.monomial_mul, mul_one, hl, Finsupp.toMultiset_single, one_nsmul, hf]
        simp
      | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
    | zero => simp
    | add x y _ _ hx hy => intro r; rw [mul_add, map_add, hx, hy, add_zero]
    | smul a x _ hx => intro r; rw [smul_eq_mul, ← mul_assoc, hx]
  let c : G →+ MvPolynomial G ℚ ⧸ J := AddMonoidHom.mk' (fun g => Ideal.Quotient.mk J (.X g))
    fun a b => by
      rw [← map_add, Ideal.Quotient.eq]
      exact Ideal.subset_span ⟨(a, b), rfl⟩
  refine ⟨(J.restrictScalars ℚ).liftQ l hJ ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv ℚ J).symm.toLinearMap ∘ₗ (symLift c).toLinearMap,
    fun ι _ g => ?_⟩
  have e : symLift c (∏ i, symOf (g i)) =
      Ideal.Quotient.mk J (MvPolynomial.monomial (∑ i, Finsupp.single (g i) 1) 1) := by
    rw [MvPolynomial.monomial_sum_one, map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => symLift_symOf c _
  refine (congrArg (fun x => (J.restrictScalars ℚ).liftQ l hJ
    ((Submodule.Quotient.restrictScalarsEquiv ℚ J).symm x)) e).trans ((hl _).trans ?_)
  have e' : Finsupp.toMultiset (∑ i, Finsupp.single (g i) 1) = Finset.univ.val.map g := by
    simp only [map_sum, Finsupp.toMultiset_single, one_nsmul]
    rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_map_singleton (Finset.univ.val.map g),
      Multiset.map_map]
    rfl
  simp only [f, e', Multiset.card_map, Multiset.map_map, multiDiff_eq_shiftAct]
  rfl
def topForm (h : DiffVanish (d + 1) φ) : SymQ G →ₗ[ℚ] ℚ := (exists_topForm h).choose
theorem topForm_prod (h : DiffVanish (d + 1) φ) {ι : Type} [Fintype ι] (g : ι → G) :
    topForm h (∏ i, symOf (g i)) = if Fintype.card ι = d then ((multiDiff g φ 0 : ℤ) : ℚ) else 0 :=
  (exists_topForm h).choose_spec ι g
example : topForm (diffVanish_pow_int 2).1 (∏ _i : Fin 2, symOf 1) = 2 ∧
    topForm (diffVanish_pow_int 2).1 (∏ _i : Fin 1, symOf 1) = 0 := by
  rw [topForm_prod, topForm_prod, multiDiff_pow]
  simp
end Sym
section SmallPic
variable {X Y Z : Scheme.{0}}
instance small_pic : Small.{0} (Pic X) := by
  refine small_of_surjective (α := {p : Σ U : X → X.Opens, ∀ i j, Γ(X, U i ⊓ U j)ˣ //
    LB.IsLB ⟨X, p.1, p.2⟩}) (f := fun p => cls _ p.2) fun c => ?_
  obtain ⟨L, hL, rfl⟩ := cls_surj c
  choose j hj using LB.mem_of_cover hL
  have h : LB.IsLB ⟨X, fun x => L.U (j x), fun x y => L.g (j x) (j y)⟩ :=
    ⟨top_le_iff.1 fun x _ => Opens.mem_iSup.2 ⟨x, hj x⟩, fun _ => hL.g_self _,
      fun _ _ _ => hL.cocycle _ _ _⟩
  exact ⟨⟨⟨_, _⟩, h⟩, (cls_eq_iff h hL).2
    (iso_of_chart hL ⟨j, fun _ => le_rfl, fun _ _ _ _ _ => rfl⟩)⟩
variable (X) in

abbrev SmallPic : Type := Shrink.{0} (Pic X)
variable (X) in

def smallPicEquiv : SmallPic X ≃+ Pic X := Shrink.addEquiv
def smallCls (L : LB X) (hL : L.IsLB) : SmallPic X := (smallPicEquiv X).symm (cls L hL)
def smallPull (f : Y ⟶ X) : SmallPic X →+ SmallPic Y :=
  (smallPicEquiv Y).symm.toAddMonoidHom.comp ((pull f).comp (smallPicEquiv X).toAddMonoidHom)
variable (X) in

abbrev PicSym : Type := SymQ (SmallPic X)
def c1 (L : LB X) (hL : L.IsLB) : PicSym X := symOf (smallCls L hL)
def firstChernPic : Pic X →+ PicSym X := symOf.comp (smallPicEquiv X).symm.toAddMonoidHom
def picSymPull (f : Y ⟶ X) : PicSym X →ₐ[ℚ] PicSym Y := symMap (smallPull f)
variable {d : ℕ} {φ ψ : Pic X → ℤ}
def picForm (h : DiffVanish (d + 1) φ) : PicSym X →ₗ[ℚ] ℚ :=
  topForm (h.comap (smallPicEquiv X).toAddMonoidHom)
end SmallPic
end GlobalTheory.Vert


