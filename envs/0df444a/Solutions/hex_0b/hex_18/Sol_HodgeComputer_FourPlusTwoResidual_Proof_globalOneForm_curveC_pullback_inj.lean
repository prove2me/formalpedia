-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveC_pullback_inj
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:59:11.474121+00:00
-- url     : https://prove2.me/submissions/7ff7f523-df8a-4a84-8483-6965d34fb7fd

import Definitions.hex_87.hex_62.Def_HodgeComputerFPT_GlobalOneForm_CurveCDeRham

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial IntermediateField

namespace FptGlobalOneForm

section CurveCPullbackInjProof

open FptNormContactSeed FptNormContactMap CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

private lemma curveC_res01_right (U V : curveC.Opens)
    (hU : U = curveOpen false ⊓ curveOpen true) (hV : V = curveOpen true)
    (hle : U ≤ V) (s : OInfRing) :
    ((secEqAlgEquiv sC hU).trans secEquivCurve0Inf)
      (HodgeComputer.CechDeRham.secRes sC hle ((secEqAlgEquiv sC hV).symm (secEquivCurveInf.symm s))) =
      overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT s) := by
  subst hU; subst hV
  change secEquivCurve0Inf (HodgeComputer.CechDeRham.secRes sC hle (secEquivCurveInf.symm s)) = _
  rw [secEquivCurve0Inf_res_right, AlgEquiv.apply_symm_apply]

private lemma curveC_res01_left (U V : curveC.Opens)
    (hU : U = curveOpen false ⊓ curveOpen true) (hV : V = curveOpen false)
    (hle : U ≤ V) (s : O0Ring) :
    ((secEqAlgEquiv sC hU).trans secEquivCurve0Inf)
      (HodgeComputer.CechDeRham.secRes sC hle ((secEqAlgEquiv sC hV).symm (secEquivCurve0.symm s))) =
      algebraMap O0Ring O0AwayT s := by
  subst hU; subst hV
  change secEquivCurve0Inf (HodgeComputer.CechDeRham.secRes sC hle (secEquivCurve0.symm s)) = _
  rw [secEquivCurve0Inf_res_left, AlgEquiv.apply_symm_apply]

private lemma curveC_cocycle_diag_zero
    (c : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totObj 1)
    (hc : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 1 c = 0)
    (v : Fin covCurveC.m) :
    c 0 1 ⟨rfl⟩ (![v, v] : Fin 2 → Fin covCurveC.m) = 0 := by
  let γ3 : Fin 3 → Fin covCurveC.m := ![v, v, v]
  let γ2 : Fin 2 → Fin covCurveC.m := ![v, v]
  have h02 : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 1 c 0 2 ⟨rfl⟩ γ3 = 0 :=
    congrFun (congrFun (congrFun (congrFun hc 0) 2) ⟨rfl⟩) γ3
  have ht : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 1 c 0 2 ⟨rfl⟩ γ3 =
      ∑ m : Fin 3, (-1 : ℤ) ^ m.1 •
        HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ γ3 m) 0
          (c 0 1 ⟨rfl⟩ (γ3 ∘ m.succAbove)) :=
    congrFun (HodgeComputer.CechDeRham.KBicomplex.totD_zero_succ (B := HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC) (n := 1) (q := 1) ⟨rfl⟩ c) γ3
  rw [ht, Fin.sum_univ_three] at h02
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    Fin.val_two, show (-1 : ℤ) ^ 2 = 1 by decide, ← sub_eq_add_neg] at h02
  have hf0 : γ3 ∘ (0 : Fin 3).succAbove = γ2 := by funext m; fin_cases m <;> rfl
  have hf1 : γ3 ∘ (1 : Fin 3).succAbove = γ2 := by funext m; fin_cases m <;> rfl
  have hf2 : γ3 ∘ (2 : Fin 3).succAbove = γ2 := by funext m; fin_cases m <;> rfl
  have hle : HodgeComputer.CechDeRham.opensInter covCurveC.open_ γ3 = HodgeComputer.CechDeRham.opensInter covCurveC.open_ γ2 := by
    apply Opens.ext; ext z
    rw [SetLike.mem_coe, SetLike.mem_coe, HodgeComputer.CechDeRham.mem_opensInter (q := 2) covCurveC.open_ γ3 z,
      HodgeComputer.CechDeRham.mem_opensInter (q := 1) covCurveC.open_ γ2 z]
    exact ⟨fun hz m => by fin_cases m <;> simpa [γ2, γ3] using hz 0,
      fun hz m => by fin_cases m <;> simpa [γ2, γ3] using hz 0⟩
  rw [deRhamSecRes_face_congr sC covCurveC (fun β => c 0 1 ⟨rfl⟩ β) hf0 (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ γ3 0) hle.le,
    deRhamSecRes_face_congr sC covCurveC (fun β => c 0 1 ⟨rfl⟩ β) hf1 (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ γ3 1) hle.le,
    deRhamSecRes_face_congr sC covCurveC (fun β => c 0 1 ⟨rfl⟩ β) hf2 (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ γ3 2) hle.le,
    sub_self, zero_add] at h02
  have hinj : ∀ (U V : curveC.Opens) (hUV : U = V) (hle' : U ≤ V),
      Function.Injective (HodgeComputer.CechDeRham.deRhamSecRes sC hle' 0) := by
    intro U V hUV hle'; subst hUV
    intro u₁ u₂ huv; simpa [HodgeComputer.CechDeRham.deRhamSecRes, HodgeComputer.CechDeRham.secRes_id, deRhamMap_id_apply] using huv
  exact hinj _ _ hle hle.le (h02.trans (map_zero _).symm)

private lemma totD_02_add_eq_zero {M : Type*} [AddCommGroup M] (x : M) (f : Fin 3 → M)
    (hx0 : x = 0) (hx : x = ∑ m : Fin 3, (-1 : ℤ) ^ m.1 • f m) :
    f 0 - f 1 + f 2 = 0 := by
  rw [hx0, Fin.sum_univ_three] at hx
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    Fin.val_two, show (-1 : ℤ) ^ 2 = 1 by decide, ← sub_eq_add_neg] at hx
  exact hx.symm

private lemma curveC_inter_eq_010 :
    covCurveC.inter (![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] : Fin 3 → Fin covCurveC.m) =
      curveOpen false ⊓ curveOpen true := by
  apply Opens.ext; ext z
  rw [SetLike.mem_coe, SetLike.mem_coe]
  change z ∈ HodgeComputer.CechDeRham.opensInter covCurveC.open_ (![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] : Fin 3 → Fin covCurveC.m) ↔ _
  rw [HodgeComputer.CechDeRham.mem_opensInter (q := 2) covCurveC.open_ _ z, Opens.mem_inf]
  exact ⟨fun hz => ⟨by simpa [covCurveC] using hz 0, by simpa [covCurveC] using hz 1⟩,
    fun ⟨h0, h1⟩ m => by fin_cases m <;> simp [covCurveC, h0, h1]⟩

private lemma curveC_deRhamMap0_eq01_res (U V : curveC.Opens)
    (hU : U = curveOpen false ⊓ curveOpen true) (hV : V = curveOpen false ⊓ curveOpen true)
    (hle : U ≤ V) (s : HodgeComputer.CechDeRham.deRhamSec sC V 0) :
    HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC hU).trans secEquivCurve0Inf).toAlgHom 0
        (HodgeComputer.CechDeRham.deRhamSecRes sC hle 0 s) =
      HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC hV).trans secEquivCurve0Inf).toAlgHom 0 s := by
  subst hU; subst hV
  simp [HodgeComputer.CechDeRham.deRhamSecRes, HodgeComputer.CechDeRham.secRes_id, deRhamMap_id_apply]

private lemma add_eq_zero_of_sub_add_eq_zero {M : Type*} [AddCommGroup M]
    {a b c a' c' : M} (h : a - b + c = 0) (ha : a = a') (hb : b = 0) (hc : c = c') :
    a' + c' = 0 := by
  rw [ha, hb, hc, sub_zero] at h
  exact h

private lemma eq_neg_of_map_add_zero {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) {a b : M} {x y : N} (hab : a + b = 0) (ha : f a = x) (hb : f b = y) :
    x = -y := by
  have h := congrArg f hab
  rw [map_add, map_zero, ha, hb] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma curveC_cocycle_010_add_zero
    (c : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totObj 1)
    (hc : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 1 c = 0) :
    let α01 : Fin 2 → Fin covCurveC.m := ![(0 : Fin 2), (1 : Fin 2)]
    let α10 : Fin 2 → Fin covCurveC.m := ![(1 : Fin 2), (0 : Fin 2)]
    let γ010 : Fin 3 → Fin covCurveC.m := ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2)]
    let hle10 : HodgeComputer.CechDeRham.opensInter covCurveC.open_ γ010 ≤ HodgeComputer.CechDeRham.opensInter covCurveC.open_ α10 := by
      change covCurveC.inter γ010 ≤ covCurveC.inter α10; rw [curveC_inter_eq_010, curveC_inter_eq_10 α10 rfl rfl]
    let hle01 : HodgeComputer.CechDeRham.opensInter covCurveC.open_ γ010 ≤ HodgeComputer.CechDeRham.opensInter covCurveC.open_ α01 := by
      change covCurveC.inter γ010 ≤ covCurveC.inter α01; rw [curveC_inter_eq_010, curveC_inter_eq_01 α01 rfl rfl]
    HodgeComputer.CechDeRham.deRhamSecRes sC hle10 0 (c 0 1 ⟨rfl⟩ α10) +
      HodgeComputer.CechDeRham.deRhamSecRes sC hle01 0 (c 0 1 ⟨rfl⟩ α01) = 0 := by
  intro α01 α10 γ010 hle10 hle01
  let α00 : Fin 2 → Fin covCurveC.m := ![(0 : Fin 2), (0 : Fin 2)]
  have hle00 : HodgeComputer.CechDeRham.opensInter covCurveC.open_ γ010 ≤ HodgeComputer.CechDeRham.opensInter covCurveC.open_ α00 := by
    change covCurveC.inter γ010 ≤ covCurveC.inter α00
    rw [curveC_inter_eq_010, curveC_inter_eq_00 α00 rfl rfl]; exact inf_le_left
  have h010 := totD_02_add_eq_zero _ _
    (congrFun (congrFun (congrFun (congrFun hc 0) 2) ⟨rfl⟩) γ010)
    (congrFun (HodgeComputer.CechDeRham.KBicomplex.totD_zero_succ (B := HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC) (n := 1) (q := 1) ⟨rfl⟩ c) γ010)
  have hf0 : γ010 ∘ (0 : Fin 3).succAbove = α10 := by funext m; fin_cases m <;> rfl
  have hf1 : γ010 ∘ (1 : Fin 3).succAbove = α00 := by funext m; fin_cases m <;> rfl
  have hf2 : γ010 ∘ (2 : Fin 3).succAbove = α01 := by funext m; fin_cases m <;> rfl
  exact add_eq_zero_of_sub_add_eq_zero h010
    (deRhamSecRes_face_congr sC covCurveC (fun β => c 0 1 ⟨rfl⟩ β) hf0 (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ γ010 0) hle10)
    ((deRhamSecRes_face_congr sC covCurveC (fun β => c 0 1 ⟨rfl⟩ β) hf1 (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ γ010 1) hle00).trans
      (by rw [curveC_cocycle_diag_zero c hc (0 : Fin 2), map_zero]))
    (deRhamSecRes_face_congr sC covCurveC (fun β => c 0 1 ⟨rfl⟩ β) hf2 (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ γ010 2) hle01)

private lemma curveC_cocycle_10_eq_neg_01
    (c : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totObj 1)
    (hc : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 1 c = 0)
    (g₀₁ : O0AwayT)
    (hg₀₁ : HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_01 (![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin 2) rfl rfl)).trans secEquivCurve0Inf).toAlgHom 0
        (c 0 1 ⟨rfl⟩ (![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin 2)) = deRham0OfVal g₀₁) :
    let α10 : Fin 2 → Fin covCurveC.m := ![(1 : Fin 2), (0 : Fin 2)]
    let eq10 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α10) ≃ₐ[K] O0AwayT :=
      (secEqAlgEquiv sC (curveC_inter_eq_10 α10 rfl rfl)).trans secEquivCurve0Inf
    HodgeComputer.CechDeRham.deRhamMap eq10.toAlgHom 0 (c 0 1 ⟨rfl⟩ α10) = -(deRham0OfVal g₀₁) := by
  intro α10 eq10
  let α01 : Fin 2 → Fin covCurveC.m := ![(0 : Fin 2), (1 : Fin 2)]
  let γ010 : Fin 3 → Fin covCurveC.m := ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2)]
  let eq010 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter γ010) ≃ₐ[K] O0AwayT :=
    (secEqAlgEquiv sC curveC_inter_eq_010).trans secEquivCurve0Inf
  exact eq_neg_of_map_add_zero (HodgeComputer.CechDeRham.deRhamMap eq010.toAlgHom 0).toAddMonoidHom
    (curveC_cocycle_010_add_zero c hc)
    (curveC_deRhamMap0_eq01_res _ _ curveC_inter_eq_010 (curveC_inter_eq_10 α10 rfl rfl) _ _)
    ((curveC_deRhamMap0_eq01_res _ _ curveC_inter_eq_010 (curveC_inter_eq_01 α01 rfl rfl) _ _).trans hg₀₁)

private noncomputable def curveC_zero_cochain (a₀ : O0Ring) (aInf : OInfRing) :
    (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totObj 0 := fun p q _ =>
  match p, q with
  | 0, 0 => fun (α : Fin 1 → Fin covCurveC.m) =>
      if h0 : (α 0).1 = 0 then
        HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_0 α (Fin.ext h0))).symm.toAlgHom.comp secEquivCurve0.symm.toAlgHom) 0
          (deRham0OfVal a₀)
      else
        have h1 : (α 0 : Fin 2) = (1 : Fin 2) := by
          have hlt : (α 0).1 < 2 := (α 0).isLt
          apply Fin.ext; change (α 0).1 = 1; omega
        HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_1 α h1)).symm.toAlgHom.comp secEquivCurveInf.symm.toAlgHom) 0
          (deRham0OfVal aInf)
  | _, _ => 0

private lemma curveC_zero_cochain_00 (a₀ : O0Ring) (aInf : OInfRing) (α : Fin 1 → Fin covCurveC.m) :
    curveC_zero_cochain a₀ aInf 0 0 ⟨rfl⟩ α =
      if h0 : (α 0).1 = 0 then
        HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_0 α (Fin.ext h0))).symm.toAlgHom.comp secEquivCurve0.symm.toAlgHom) 0
          (deRham0OfVal a₀)
      else
        have h1 : (α 0 : Fin 2) = (1 : Fin 2) := by
          have hlt : (α 0).1 < 2 := (α 0).isLt
          apply Fin.ext; change (α 0).1 = 1; omega
        HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_1 α h1)).symm.toAlgHom.comp secEquivCurveInf.symm.toAlgHom) 0
          (deRham0OfVal aInf) := rfl

private lemma deRhamMap_comp_comp_zero {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (f : C →ₐ[K] D) (g : B →ₐ[K] C) (h : A →ₐ[K] B) (a : A) (b : D)
    (hb : f (g (h a)) = b) :
    HodgeComputer.CechDeRham.deRhamMap f 0 (HodgeComputer.CechDeRham.deRhamMap g 0
      (HodgeComputer.CechDeRham.deRhamMap h 0 (deRham0OfVal a))) = deRham0OfVal b := by
  rw [deRhamMap_comp_apply, deRhamMap_comp_apply, deRhamMap_zero_deRham0OfVal,
    AlgHom.comp_apply, AlgHom.comp_apply, hb]

private lemma deRhamMap_comp_eq_kaehler {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (f : B →ₐ[K] C) (g : A →ₐ[K] B) (h : D →ₐ[K] C) (k : A →ₐ[K] D)
    (hcomp : f.comp g = h.comp k) (x : HodgeComputer.CechDeRham.deRhamModule K A 1)
    (ω : KaehlerDifferential K D) (hω : deRham1OfKaehler ω = HodgeComputer.CechDeRham.deRhamMap k 1 x) :
    HodgeComputer.CechDeRham.deRhamMap f 1 (HodgeComputer.CechDeRham.deRhamMap g 1 x) =
      deRham1OfKaehler (HodgeComputer.CechDeRham.kaehlerMap h ω) := by
  rw [deRhamMap_comp_apply, hcomp, ← deRhamMap_comp_apply, ← hω, deRhamMap_one_deRham1OfKaehler]

private lemma totD_11_eq_of_zero {M : Type*} [AddCommGroup M] (x y : M) (f : Fin 2 → M)
    (hx0 : x = 0) (hx : x = y + (-1 : ℤ) ^ (0 + 1) • (∑ m : Fin 2, (-1 : ℤ) ^ m.1 • f m)) :
    y = f 0 - f 1 := by
  rw [hx0, Fin.sum_univ_two] at hx
  simp only [zero_add, pow_one, neg_one_zsmul, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one,
    ← sub_eq_add_neg] at hx
  exact sub_eq_zero.mp hx.symm

private lemma curveC_zero_eval_res01_right (a₀ : O0Ring) (aInf : OInfRing)
    (α : Fin 2 → Fin covCurveC.m) (m : Fin 2)
    (hU : covCurveC.inter α = curveOpen false ⊓ curveOpen true)
    (h1 : (α ∘ m.succAbove) 0 = (1 : Fin 2)) :
    HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC hU).trans secEquivCurve0Inf).toAlgHom 0
      (HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α m) 0
        (curveC_zero_cochain a₀ aInf 0 0 ⟨rfl⟩ (α ∘ m.succAbove))) =
      deRham0OfVal (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT aInf)) := by
  have hnot0 : ((α ∘ m.succAbove) 0).1 ≠ 0 := by rw [congrArg Fin.val h1]; decide
  rw [curveC_zero_cochain_00, dif_neg hnot0]
  exact deRhamMap_comp_comp_zero _ _ _ aInf _
    (curveC_res01_right _ _ hU (curveC_inter_eq_1 _ h1) _ aInf)

private lemma curveC_zero_eval_res01_left (a₀ : O0Ring) (aInf : OInfRing)
    (α : Fin 2 → Fin covCurveC.m) (m : Fin 2)
    (hU : covCurveC.inter α = curveOpen false ⊓ curveOpen true)
    (h0 : ((α ∘ m.succAbove) 0).1 = 0) :
    HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC hU).trans secEquivCurve0Inf).toAlgHom 0
      (HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α m) 0
        (curveC_zero_cochain a₀ aInf 0 0 ⟨rfl⟩ (α ∘ m.succAbove))) =
      deRham0OfVal (algebraMap O0Ring O0AwayT a₀) := by
  rw [curveC_zero_cochain_00, dif_pos h0]
  exact deRhamMap_comp_comp_zero _ _ _ a₀ _
    (curveC_res01_left _ _ hU (curveC_inter_eq_0 _ (Fin.ext h0)) _ a₀)

private lemma curveC_coboundary_01_pair01
    (c : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totObj 1)
    (g₀₁ : O0AwayT)
    (hg₀₁ : HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_01 (![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin 2) rfl rfl)).trans secEquivCurve0Inf).toAlgHom 0
        (c 0 1 ⟨rfl⟩ (![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin 2)) = deRham0OfVal g₀₁)
    (a₀ : O0Ring) (aInf : OInfRing)
    (ha01_diff : overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT aInf) -
        algebraMap O0Ring O0AwayT a₀ = g₀₁) :
    HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ (![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin covCurveC.m) 0) 0
        (curveC_zero_cochain a₀ aInf 0 0 ⟨rfl⟩ ((![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin covCurveC.m) ∘ (0 : Fin 2).succAbove)) -
      HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ (![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin covCurveC.m) 1) 0
        (curveC_zero_cochain a₀ aInf 0 0 ⟨rfl⟩ ((![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin covCurveC.m) ∘ (1 : Fin 2).succAbove)) =
      c 0 1 ⟨rfl⟩ (![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin covCurveC.m) := by
  let α01 : Fin 2 → Fin covCurveC.m := ![(0 : Fin 2), (1 : Fin 2)]
  have hI01 : covCurveC.inter α01 = curveOpen false ⊓ curveOpen true := curveC_inter_eq_01 α01 rfl rfl
  let eq01 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α01) ≃ₐ[K] O0AwayT := (secEqAlgEquiv sC hI01).trans secEquivCurve0Inf
  apply deRhamMap_injective_of_algEquiv eq01 0
  rw [map_sub, show HodgeComputer.CechDeRham.deRhamMap eq01.toAlgHom 0 (c 0 1 ⟨rfl⟩ α01) = deRham0OfVal g₀₁ from hg₀₁,
    curveC_zero_eval_res01_right a₀ aInf α01 0 hI01 rfl,
    curveC_zero_eval_res01_left a₀ aInf α01 1 hI01 rfl]
  exact Subtype.ext (by simp [deRham0OfVal, ← map_sub, ha01_diff])

private lemma curveC_coboundary_01_pair10
    (c : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totObj 1)
    (hc : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 1 c = 0)
    (g₀₁ : O0AwayT)
    (hg₀₁ : HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_01 (![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin 2) rfl rfl)).trans secEquivCurve0Inf).toAlgHom 0
        (c 0 1 ⟨rfl⟩ (![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin 2)) = deRham0OfVal g₀₁)
    (a₀ : O0Ring) (aInf : OInfRing)
    (ha01_diff : overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT aInf) -
        algebraMap O0Ring O0AwayT a₀ = g₀₁) :
    HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ (![(1 : Fin 2), (0 : Fin 2)] : Fin 2 → Fin covCurveC.m) 0) 0
        (curveC_zero_cochain a₀ aInf 0 0 ⟨rfl⟩ ((![(1 : Fin 2), (0 : Fin 2)] : Fin 2 → Fin covCurveC.m) ∘ (0 : Fin 2).succAbove)) -
      HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ (![(1 : Fin 2), (0 : Fin 2)] : Fin 2 → Fin covCurveC.m) 1) 0
        (curveC_zero_cochain a₀ aInf 0 0 ⟨rfl⟩ ((![(1 : Fin 2), (0 : Fin 2)] : Fin 2 → Fin covCurveC.m) ∘ (1 : Fin 2).succAbove)) =
      c 0 1 ⟨rfl⟩ (![(1 : Fin 2), (0 : Fin 2)] : Fin 2 → Fin covCurveC.m) := by
  let α10 : Fin 2 → Fin covCurveC.m := ![(1 : Fin 2), (0 : Fin 2)]
  have hI10 : covCurveC.inter α10 = curveOpen false ⊓ curveOpen true := curveC_inter_eq_10 α10 rfl rfl
  let eq10 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α10) ≃ₐ[K] O0AwayT := (secEqAlgEquiv sC hI10).trans secEquivCurve0Inf
  apply deRhamMap_injective_of_algEquiv eq10 0
  rw [map_sub,
    curveC_zero_eval_res01_left a₀ aInf α10 0 hI10 rfl,
    curveC_zero_eval_res01_right a₀ aInf α10 1 hI10 rfl,
    curveC_cocycle_10_eq_neg_01 c hc g₀₁ hg₀₁]
  exact Subtype.ext (by
    change algebraMap O0AwayT _ (algebraMap O0Ring O0AwayT a₀) -
        algebraMap O0AwayT _ (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT aInf)) =
      -(algebraMap O0AwayT _ g₀₁)
    rw [← map_sub, ← map_neg]; congr 1; linear_combination -ha01_diff)

private lemma curveC_coboundary_01_offdiag
    (c : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totObj 1)
    (hc : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 1 c = 0)
    (g₀₁ : O0AwayT)
    (hg₀₁ : HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_01 (![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin 2) rfl rfl)).trans secEquivCurve0Inf).toAlgHom 0
        (c 0 1 ⟨rfl⟩ (![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin 2)) = deRham0OfVal g₀₁)
    (a₀ : O0Ring) (aInf : OInfRing)
    (ha01_diff : overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT aInf) -
        algebraMap O0Ring O0AwayT a₀ = g₀₁) :
    (HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ (![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin covCurveC.m) 0) 0
        (curveC_zero_cochain a₀ aInf 0 0 ⟨rfl⟩ ((![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin covCurveC.m) ∘ (0 : Fin 2).succAbove)) -
      HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ (![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin covCurveC.m) 1) 0
        (curveC_zero_cochain a₀ aInf 0 0 ⟨rfl⟩ ((![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin covCurveC.m) ∘ (1 : Fin 2).succAbove)) =
      c 0 1 ⟨rfl⟩ (![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin covCurveC.m)) ∧
    (HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ (![(1 : Fin 2), (0 : Fin 2)] : Fin 2 → Fin covCurveC.m) 0) 0
        (curveC_zero_cochain a₀ aInf 0 0 ⟨rfl⟩ ((![(1 : Fin 2), (0 : Fin 2)] : Fin 2 → Fin covCurveC.m) ∘ (0 : Fin 2).succAbove)) -
      HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ (![(1 : Fin 2), (0 : Fin 2)] : Fin 2 → Fin covCurveC.m) 1) 0
        (curveC_zero_cochain a₀ aInf 0 0 ⟨rfl⟩ ((![(1 : Fin 2), (0 : Fin 2)] : Fin 2 → Fin covCurveC.m) ∘ (1 : Fin 2).succAbove)) =
      c 0 1 ⟨rfl⟩ (![(1 : Fin 2), (0 : Fin 2)] : Fin 2 → Fin covCurveC.m)) :=
  ⟨curveC_coboundary_01_pair01 c g₀₁ hg₀₁ a₀ aInf ha01_diff,
   curveC_coboundary_01_pair10 c hc g₀₁ hg₀₁ a₀ aInf ha01_diff⟩

private lemma totD_01_sub {M : Type*} [AddCommGroup M] (x : M) (f : Fin 2 → M)
    (hx : x = ∑ m : Fin 2, (-1 : ℤ) ^ m.1 • f m) : x = f 0 - f 1 := by
  rw [hx, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul, ← sub_eq_add_neg]

private lemma curveC_coboundary_01
    (c : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totObj 1)
    (hc : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 1 c = 0)
    (g₀₁ : O0AwayT)
    (hg₀₁ : HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_01 (![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin 2) rfl rfl)).trans secEquivCurve0Inf).toAlgHom 0
        (c 0 1 ⟨rfl⟩ (![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin 2)) = deRham0OfVal g₀₁)
    (a₀ : O0Ring) (aInf : OInfRing)
    (ha01_diff : overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT aInf) -
        algebraMap O0Ring O0AwayT a₀ = g₀₁)
    (α : Fin 2 → Fin covCurveC.m) :
    (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 0 (curveC_zero_cochain a₀ aInf) 0 1 ⟨rfl⟩ α =
      c 0 1 ⟨rfl⟩ α := by
  have hoff := curveC_coboundary_01_offdiag c hc g₀₁ hg₀₁ a₀ aInf ha01_diff
  have hdV_eq : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 0 (curveC_zero_cochain a₀ aInf) 0 1 ⟨rfl⟩ α =
      HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 0) 0 (curveC_zero_cochain a₀ aInf 0 0 ⟨rfl⟩ (α ∘ (0 : Fin 2).succAbove)) -
      HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 1) 0 (curveC_zero_cochain a₀ aInf 0 0 ⟨rfl⟩ (α ∘ (1 : Fin 2).succAbove)) :=
    totD_01_sub _ _
      (congrFun (HodgeComputer.CechDeRham.KBicomplex.totD_zero_succ (B := HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC) (n := 0) (q := 0) ⟨rfl⟩ (curveC_zero_cochain a₀ aInf)) α)
  rw [hdV_eq]
  have hα0_cases : (α 0 : Fin 2) = (0 : Fin 2) ∨ (α 0 : Fin 2) = (1 : Fin 2) := by
    have hlt : (α 0).1 < 2 := (α 0).isLt
    rcases (by omega : (α 0).1 = 0 ∨ (α 0).1 = 1) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  have hα1_cases : (α 1 : Fin 2) = (0 : Fin 2) ∨ (α 1 : Fin 2) = (1 : Fin 2) := by
    have hlt : (α 1).1 < 2 := (α 1).isLt
    rcases (by omega : (α 1).1 = 0 ∨ (α 1).1 = 1) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  rcases hα0_cases with hα0 | hα0 <;> rcases hα1_cases with hα1 | hα1
  · have hα_eq : α = (![(0 : Fin 2), (0 : Fin 2)] : Fin 2 → Fin covCurveC.m) := by
      funext m; fin_cases m
      · exact hα0
      · exact hα1
    subst hα_eq
    have hf : (![(0 : Fin 2), (0 : Fin 2)] : Fin 2 → Fin covCurveC.m) ∘ (0 : Fin 2).succAbove =
        (![(0 : Fin 2), (0 : Fin 2)] : Fin 2 → Fin covCurveC.m) ∘ (1 : Fin 2).succAbove := by
      funext m; fin_cases m; rfl
    rw [deRhamSecRes_face_congr sC covCurveC (fun β => curveC_zero_cochain a₀ aInf 0 0 ⟨rfl⟩ β) hf
      (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ _ 0) (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ _ 1), sub_self]
    exact (curveC_cocycle_diag_zero c hc (0 : Fin 2)).symm
  · have hα_eq : α = (![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin covCurveC.m) := by
      funext m; fin_cases m
      · exact hα0
      · exact hα1
    subst hα_eq; exact hoff.1
  · have hα_eq : α = (![(1 : Fin 2), (0 : Fin 2)] : Fin 2 → Fin covCurveC.m) := by
      funext m; fin_cases m
      · exact hα0
      · exact hα1
    subst hα_eq; exact hoff.2
  · have hα_eq : α = (![(1 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin covCurveC.m) := by
      funext m; fin_cases m
      · exact hα0
      · exact hα1
    subst hα_eq
    have hf : (![(1 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin covCurveC.m) ∘ (0 : Fin 2).succAbove =
        (![(1 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin covCurveC.m) ∘ (1 : Fin 2).succAbove := by
      funext m; fin_cases m; rfl
    rw [deRhamSecRes_face_congr sC covCurveC (fun β => curveC_zero_cochain a₀ aInf 0 0 ⟨rfl⟩ β) hf
      (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ _ 0) (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ _ 1), sub_self]
    exact (curveC_cocycle_diag_zero c hc (1 : Fin 2)).symm

private lemma curveC_coboundary_10
    (c : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totObj 1)
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hω₀ : HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_0 (![(0 : Fin 2)] : Fin 1 → Fin 2) rfl)).trans secEquivCurve0).toAlgHom 1
        (c 1 0 ⟨rfl⟩ (![(0 : Fin 2)] : Fin 1 → Fin 2)) = deRham1OfKaehler ω₀)
    (hωInf : HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_1 (![(1 : Fin 2)] : Fin 1 → Fin 2) rfl)).trans secEquivCurveInf).toAlgHom 1
        (c 1 0 ⟨rfl⟩ (![(1 : Fin 2)] : Fin 1 → Fin 2)) = deRham1OfKaehler ωInf)
    (a₀ : O0Ring) (aInf : OInfRing)
    (hω₀_D : ω₀ = KaehlerDifferential.D K O0Ring a₀)
    (hωInf_D : ωInf = KaehlerDifferential.D K OInfRing aInf)
    (α : Fin 1 → Fin covCurveC.m) :
    (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 0 (curveC_zero_cochain a₀ aInf) 1 0 ⟨rfl⟩ α =
      c 1 0 ⟨rfl⟩ α := by
  let α0 : Fin 1 → Fin covCurveC.m := ![(0 : Fin 2)]
  let α1 : Fin 1 → Fin covCurveC.m := ![(1 : Fin 2)]
  have hI0 : covCurveC.inter α0 = curveOpen false := curveC_inter_eq_0 α0 rfl
  have hI1 : covCurveC.inter α1 = curveOpen true := curveC_inter_eq_1 α1 rfl
  let eq0 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α0) ≃ₐ[K] O0Ring := (secEqAlgEquiv sC hI0).trans secEquivCurve0
  let eq1 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α1) ≃ₐ[K] OInfRing := (secEqAlgEquiv sC hI1).trans secEquivCurveInf
  have hdH : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 0 (curveC_zero_cochain a₀ aInf) 1 0 ⟨rfl⟩ α =
      HodgeComputer.CechDeRham.deRhamDiff K _ 0 (curveC_zero_cochain a₀ aInf 0 0 ⟨rfl⟩ α) :=
    congrFun (HodgeComputer.CechDeRham.KBicomplex.totD_succ_zero (B := HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC) (n := 0) (p := 0) ⟨rfl⟩ (curveC_zero_cochain a₀ aInf)) α
  rw [hdH]
  have hα0_cases : (α 0 : Fin 2) = (0 : Fin 2) ∨ (α 0 : Fin 2) = (1 : Fin 2) := by
    have hlt : (α 0).1 < 2 := (α 0).isLt
    rcases (by omega : (α 0).1 = 0 ∨ (α 0).1 = 1) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  rcases hα0_cases with hα0 | hα0
  · have hα_eq : α = α0 := by funext m; fin_cases m; exact hα0
    subst hα_eq
    apply deRhamMap_injective_of_algEquiv eq0 1
    rw [HodgeComputer.CechDeRham.deRhamMap_diff, show HodgeComputer.CechDeRham.deRhamMap eq0.toAlgHom 1 (c 1 0 ⟨rfl⟩ α0) = deRham1OfKaehler ω₀ from hω₀]
    have h0 : (α0 0).1 = 0 := rfl
    rw [curveC_zero_cochain_00, dif_pos h0, deRhamMap_comp_apply]
    have hid : eq0.toAlgHom.comp ((secEqAlgEquiv sC (curveC_inter_eq_0 α0 (Fin.ext h0))).symm.toAlgHom.comp secEquivCurve0.symm.toAlgHom) =
        AlgHom.id K O0Ring := AlgHom.ext fun s => by simp [eq0, secEqAlgEquiv]
    rw [hid, deRhamMap_id_apply, deRhamDiff_zero_deRham0OfVal, hω₀_D]
  · have hα_eq : α = α1 := by funext m; fin_cases m; exact hα0
    subst hα_eq
    apply deRhamMap_injective_of_algEquiv eq1 1
    rw [HodgeComputer.CechDeRham.deRhamMap_diff, show HodgeComputer.CechDeRham.deRhamMap eq1.toAlgHom 1 (c 1 0 ⟨rfl⟩ α1) = deRham1OfKaehler ωInf from hωInf]
    have hnot0 : (α1 0).1 ≠ 0 := by change (1 : ℕ) ≠ 0; omega
    rw [curveC_zero_cochain_00, dif_neg hnot0, deRhamMap_comp_apply]
    have hid : eq1.toAlgHom.comp ((secEqAlgEquiv sC (curveC_inter_eq_1 α1 rfl)).symm.toAlgHom.comp secEquivCurveInf.symm.toAlgHom) =
        AlgHom.id K OInfRing := AlgHom.ext fun s => by simp [eq1, secEqAlgEquiv]
    rw [hid, deRhamMap_id_apply, deRhamDiff_zero_deRham0OfVal, hωInf_D]

private lemma curveC_coboundary_eq_of_dvr_primitives
    (c : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totObj 1)
    (hc : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 1 c = 0)
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing) (g₀₁ : O0AwayT)
    (hω₀ : HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_0 (![(0 : Fin 2)] : Fin 1 → Fin 2) rfl)).trans secEquivCurve0).toAlgHom 1
        (c 1 0 ⟨rfl⟩ (![(0 : Fin 2)] : Fin 1 → Fin 2)) = deRham1OfKaehler ω₀)
    (hωInf : HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_1 (![(1 : Fin 2)] : Fin 1 → Fin 2) rfl)).trans secEquivCurveInf).toAlgHom 1
        (c 1 0 ⟨rfl⟩ (![(1 : Fin 2)] : Fin 1 → Fin 2)) = deRham1OfKaehler ωInf)
    (hg₀₁ : HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_01 (![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin 2) rfl rfl)).trans secEquivCurve0Inf).toAlgHom 0
        (c 0 1 ⟨rfl⟩ (![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin 2)) = deRham0OfVal g₀₁)
    (a₀ : O0Ring) (aInf : OInfRing)
    (ha01_diff : overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT aInf) -
        algebraMap O0Ring O0AwayT a₀ = g₀₁)
    (hω₀_D : ω₀ = KaehlerDifferential.D K O0Ring a₀)
    (hωInf_D : ωInf = KaehlerDifferential.D K OInfRing aInf) :
    ∃ a : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totObj 0,
      (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 0 a = c := by
  refine ⟨curveC_zero_cochain a₀ aInf, ?_⟩
  funext p q h α
  rcases h with ⟨hsum⟩
  have hp1 : p ≤ 1 := by omega
  interval_cases p
  · have hq1 : q = 1 := by omega
    subst hq1
    exact curveC_coboundary_01 c hc g₀₁ hg₀₁ a₀ aInf ha01_diff α
  · have hq0 : q = 0 := by omega
    subst hq0
    exact curveC_coboundary_10 c ω₀ ωInf hω₀ hωInf a₀ aInf hω₀_D hωInf_D α

private lemma curveC_cocycle_hres_right
    (c : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totObj 1)
    (ωInf : KaehlerDifferential K OInfRing)
    (hωInf : deRham1OfKaehler ωInf =
      HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_1 (![(1 : Fin 2)] : Fin 1 → Fin covCurveC.m) rfl)).trans secEquivCurveInf).toAlgHom 1
        (c 1 0 ⟨rfl⟩ (![(1 : Fin 2)] : Fin 1 → Fin covCurveC.m))) :
    let α01 : Fin 2 → Fin covCurveC.m := ![(0 : Fin 2), (1 : Fin 2)]
    let eq01 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α01) ≃ₐ[K] O0AwayT :=
      (secEqAlgEquiv sC (curveC_inter_eq_01 α01 rfl rfl)).trans secEquivCurve0Inf
    HodgeComputer.CechDeRham.deRhamMap eq01.toAlgHom 1
      (HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α01 0) 1
        (c 1 0 ⟨rfl⟩ (α01 ∘ (0 : Fin 2).succAbove))) =
      deRham1OfKaehler (HodgeComputer.CechDeRham.kaehlerMap (overlapAlgEquiv.symm.toAlgHom.comp
        (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) ωInf) := by
  intro α01 eq01
  let α1 : Fin 1 → Fin covCurveC.m := ![(1 : Fin 2)]
  have hI1 : covCurveC.inter α1 = curveOpen true := curveC_inter_eq_1 α1 rfl
  have hI01 : covCurveC.inter α01 = curveOpen false ⊓ curveOpen true := curveC_inter_eq_01 α01 rfl rfl
  let eq1 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α1) ≃ₐ[K] OInfRing := (secEqAlgEquiv sC hI1).trans secEquivCurveInf
  have hface0 : α01 ∘ (0 : Fin 2).succAbove = α1 := by funext i; fin_cases i; rfl
  have hle01_1 : HodgeComputer.CechDeRham.opensInter covCurveC.open_ α01 ≤ HodgeComputer.CechDeRham.opensInter covCurveC.open_ α1 := by
    change covCurveC.inter α01 ≤ covCurveC.inter α1; rw [hI01, hI1]; exact inf_le_right
  rw [deRhamSecRes_face_congr sC covCurveC (fun β => c 1 0 ⟨rfl⟩ β) hface0
    (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α01 0) hle01_1]
  have hca : eq01.toAlgHom.comp (HodgeComputer.CechDeRham.secRes sC hle01_1) =
      (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)).comp eq1.toAlgHom := by
    apply AlgHom.ext; intro s
    have hgen : ∀ (U V : curveC.Opens) (hU : U = curveOpen false ⊓ curveOpen true) (hV : V = curveOpen true)
        (hle : U ≤ V) (s : HodgeComputer.CechDeRham.Sec sC V),
        ((secEqAlgEquiv sC hU).trans secEquivCurve0Inf) (HodgeComputer.CechDeRham.secRes sC hle s) =
          overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT (((secEqAlgEquiv sC hV).trans secEquivCurveInf) s)) := by
      intro U V hU hV hle s; subst hU; subst hV
      change secEquivCurve0Inf (HodgeComputer.CechDeRham.secRes sC hle s) = overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT (secEquivCurveInf s))
      exact secEquivCurve0Inf_res_right s
    exact hgen _ _ hI01 hI1 hle01_1 s
  exact deRhamMap_comp_eq_kaehler eq01.toAlgHom (HodgeComputer.CechDeRham.secRes sC hle01_1)
    (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) eq1.toAlgHom
    hca (c 1 0 ⟨rfl⟩ α1) ωInf hωInf

private lemma curveC_cocycle_hres_left
    (c : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totObj 1)
    (ω₀ : KaehlerDifferential K O0Ring)
    (hω₀ : deRham1OfKaehler ω₀ =
      HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_0 (![(0 : Fin 2)] : Fin 1 → Fin covCurveC.m) rfl)).trans secEquivCurve0).toAlgHom 1
        (c 1 0 ⟨rfl⟩ (![(0 : Fin 2)] : Fin 1 → Fin covCurveC.m))) :
    let α01 : Fin 2 → Fin covCurveC.m := ![(0 : Fin 2), (1 : Fin 2)]
    let eq01 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α01) ≃ₐ[K] O0AwayT :=
      (secEqAlgEquiv sC (curveC_inter_eq_01 α01 rfl rfl)).trans secEquivCurve0Inf
    HodgeComputer.CechDeRham.deRhamMap eq01.toAlgHom 1
      (HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α01 1) 1
        (c 1 0 ⟨rfl⟩ (α01 ∘ (1 : Fin 2).succAbove))) =
      deRham1OfKaehler (HodgeComputer.CechDeRham.kaehlerMap (IsScalarTower.toAlgHom K O0Ring O0AwayT) ω₀) := by
  intro α01 eq01
  let α0 : Fin 1 → Fin covCurveC.m := ![(0 : Fin 2)]
  have hI0 : covCurveC.inter α0 = curveOpen false := curveC_inter_eq_0 α0 rfl
  have hI01 : covCurveC.inter α01 = curveOpen false ⊓ curveOpen true := curveC_inter_eq_01 α01 rfl rfl
  let eq0 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α0) ≃ₐ[K] O0Ring := (secEqAlgEquiv sC hI0).trans secEquivCurve0
  have hface1 : α01 ∘ (1 : Fin 2).succAbove = α0 := by funext i; fin_cases i; rfl
  have hle01_0 : HodgeComputer.CechDeRham.opensInter covCurveC.open_ α01 ≤ HodgeComputer.CechDeRham.opensInter covCurveC.open_ α0 := by
    change covCurveC.inter α01 ≤ covCurveC.inter α0; rw [hI01, hI0]; exact inf_le_left
  rw [deRhamSecRes_face_congr sC covCurveC (fun β => c 1 0 ⟨rfl⟩ β) hface1
    (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α01 1) hle01_0]
  have hca : eq01.toAlgHom.comp (HodgeComputer.CechDeRham.secRes sC hle01_0) =
      (IsScalarTower.toAlgHom K O0Ring O0AwayT).comp eq0.toAlgHom := by
    apply AlgHom.ext; intro s
    have hgen : ∀ (U V : curveC.Opens) (hU : U = curveOpen false ⊓ curveOpen true) (hV : V = curveOpen false)
        (hle : U ≤ V) (s : HodgeComputer.CechDeRham.Sec sC V),
        ((secEqAlgEquiv sC hU).trans secEquivCurve0Inf) (HodgeComputer.CechDeRham.secRes sC hle s) =
          algebraMap O0Ring O0AwayT (((secEqAlgEquiv sC hV).trans secEquivCurve0) s) := by
      intro U V hU hV hle s; subst hU; subst hV
      change secEquivCurve0Inf (HodgeComputer.CechDeRham.secRes sC hle s) = algebraMap O0Ring O0AwayT (secEquivCurve0 s)
      exact secEquivCurve0Inf_res_left s
    exact hgen _ _ hI01 hI0 hle01_0 s
  exact deRhamMap_comp_eq_kaehler eq01.toAlgHom (HodgeComputer.CechDeRham.secRes sC hle01_0)
    (IsScalarTower.toAlgHom K O0Ring O0AwayT) eq0.toAlgHom
    hca (c 1 0 ⟨rfl⟩ α0) ω₀ hω₀

private lemma curveC_cocycle_hdg01
    (c : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totObj 1)
    (hc : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 1 c = 0)
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing) (g₀₁ : O0AwayT)
    (hω₀ : deRham1OfKaehler ω₀ =
      HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_0 (![(0 : Fin 2)] : Fin 1 → Fin covCurveC.m) rfl)).trans secEquivCurve0).toAlgHom 1
        (c 1 0 ⟨rfl⟩ (![(0 : Fin 2)] : Fin 1 → Fin covCurveC.m)))
    (hωInf : deRham1OfKaehler ωInf =
      HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_1 (![(1 : Fin 2)] : Fin 1 → Fin covCurveC.m) rfl)).trans secEquivCurveInf).toAlgHom 1
        (c 1 0 ⟨rfl⟩ (![(1 : Fin 2)] : Fin 1 → Fin covCurveC.m)))
    (hg₀₁ : deRham0OfVal g₀₁ =
      HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_01 (![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin covCurveC.m) rfl rfl)).trans secEquivCurve0Inf).toAlgHom 0
        (c 0 1 ⟨rfl⟩ (![(0 : Fin 2), (1 : Fin 2)] : Fin 2 → Fin covCurveC.m))) :
    KaehlerDifferential.D K O0AwayT g₀₁ =
      HodgeComputer.CechDeRham.kaehlerMap (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) ωInf -
      HodgeComputer.CechDeRham.kaehlerMap (IsScalarTower.toAlgHom K O0Ring O0AwayT) ω₀ := by
  let α01 : Fin 2 → Fin covCurveC.m := ![(0 : Fin 2), (1 : Fin 2)]
  have hI01 : covCurveC.inter α01 = curveOpen false ⊓ curveOpen true := curveC_inter_eq_01 α01 rfl rfl
  let eq01 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α01) ≃ₐ[K] O0AwayT := (secEqAlgEquiv sC hI01).trans secEquivCurve0Inf
  have hc11 : HodgeComputer.CechDeRham.deRhamDiff K _ 0 (c 0 1 ⟨rfl⟩ α01) =
      HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α01 0) 1
          (c 1 0 ⟨rfl⟩ (α01 ∘ (0 : Fin 2).succAbove)) -
        HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α01 1) 1
          (c 1 0 ⟨rfl⟩ (α01 ∘ (1 : Fin 2).succAbove)) :=
    totD_11_eq_of_zero _ _ _
      (congrFun (congrFun (congrFun (congrFun hc 1) 1) ⟨rfl⟩) α01)
      (congrFun (HodgeComputer.CechDeRham.KBicomplex.totD_succ_succ
        (B := HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC) (n := 1) (p := 0) (q := 0) ⟨rfl⟩ c) α01)
  have hmap := congrArg (HodgeComputer.CechDeRham.deRhamMap eq01.toAlgHom 1) hc11
  rw [HodgeComputer.CechDeRham.deRhamMap_diff, ← hg₀₁, deRhamDiff_zero_deRham0OfVal, map_sub,
    curveC_cocycle_hres_right c ωInf hωInf, curveC_cocycle_hres_left c ω₀ hω₀] at hmap
  exact deRham1OfKaehler_injective (by
    rw [hmap]
    exact Subtype.ext (by
      change ExteriorAlgebra.ι O0AwayT _ - ExteriorAlgebra.ι O0AwayT _ = ExteriorAlgebra.ι O0AwayT (_ - _)
      rw [map_sub]))

private lemma curveC_cocycle_hωInf_L
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing) (g₀₁ : O0AwayT)
    (fL : LGamma)
    (hω₀_L : KaehlerDifferential.map K K O0Ring LGamma ω₀ = KaehlerDifferential.D K LGamma fL)
    (hdg01 : KaehlerDifferential.D K O0AwayT g₀₁ =
      HodgeComputer.CechDeRham.kaehlerMap (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) ωInf -
      HodgeComputer.CechDeRham.kaehlerMap (IsScalarTower.toAlgHom K O0Ring O0AwayT) ω₀) :
    KaehlerDifferential.map K K OInfRing LGammaInf ωInf =
      KaehlerDifferential.D K LGammaInf (lGammaEquivInf (fL + o0AwayTToLGamma g₀₁)) := by
  have hL1 := congrArg (HodgeComputer.CechDeRham.kaehlerMap o0AwayTToLGammaAlg) hdg01
  rw [HodgeComputer.CechDeRham.kaehlerMap_D, map_sub, ← LinearMap.comp_apply, ← HodgeComputer.CechDeRham.kaehlerMap_comp,
    ← LinearMap.comp_apply, ← HodgeComputer.CechDeRham.kaehlerMap_comp] at hL1
  have hc0 : o0AwayTToLGammaAlg.comp (IsScalarTower.toAlgHom K O0Ring O0AwayT) =
      IsScalarTower.toAlgHom K O0Ring LGamma :=
    AlgHom.ext fun a => by
      change o0AwayTToLGamma (algebraMap O0Ring O0AwayT a) = algebraMap O0Ring LGamma a
      exact IsLocalization.Away.lift_eq tO0 _ a
  have hc1 : o0AwayTToLGammaAlg.comp (overlapAlgEquiv.symm.toAlgHom.comp
      (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) =
      lGammaAlgEquivInf.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing LGammaInf) :=
    AlgHom.ext fun a => o0AwayTToLGammaAlg_comp_overlap_symm a
  rw [hc0, hc1, kaehlerMap_toAlgHom_eq, hω₀_L, HodgeComputer.CechDeRham.kaehlerMap_comp, LinearMap.comp_apply,
    kaehlerMap_toAlgHom_eq] at hL1
  have hL2 := congrArg (HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.toAlgHom) hL1
  rw [HodgeComputer.CechDeRham.kaehlerMap_D, map_sub, HodgeComputer.CechDeRham.kaehlerMap_D, ← LinearMap.comp_apply, ← HodgeComputer.CechDeRham.kaehlerMap_comp,
    show lGammaAlgEquivInf.toAlgHom.comp lGammaAlgEquivInf.symm.toAlgHom = AlgHom.id K LGammaInf from
      AlgHom.ext fun z => lGammaAlgEquivInf.apply_symm_apply z,
    HodgeComputer.CechDeRham.kaehlerMap_id, LinearMap.id_apply] at hL2
  change KaehlerDifferential.D K LGammaInf (lGammaEquivInf (o0AwayTToLGamma g₀₁)) =
    KaehlerDifferential.map K K OInfRing LGammaInf ωInf - KaehlerDifferential.D K LGammaInf (lGammaEquivInf fL) at hL2
  rw [map_add, map_add]
  exact (eq_add_of_sub_eq hL2.symm).trans (add_comm _ _)

private lemma curveC_pullback_hω₀_R1
    (ρ : Fin covCurveU1.m → Fin covCurveC.m) (hρ0 : ρ ⟨0, by decide⟩ = ⟨0, by decide⟩)
    (hρ : ∀ i : Fin covCurveU1.m, covCurveU1.open_ i ≤ curveU1.ι ⁻¹ᵁ covCurveC.open_ (ρ i))
    (c : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totObj 1)
    (u : (HodgeComputer.CechDeRham.cechDeRhamBicomplex (curveU1.ι ≫ sC) covCurveU1).totObj 0)
    (ω₀ : KaehlerDifferential K O0Ring) (f₁ : R1)
    (hβ0_top : covCurveU1.inter (![(0 : Fin 1)] : Fin 1 → Fin covCurveU1.m) = ⊤)
    (hω₀ : deRham1OfKaehler ω₀ =
      HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_0 (![(0 : Fin 2)] : Fin 1 → Fin covCurveC.m) rfl)).trans secEquivCurve0).toAlgHom 1
        (c 1 0 ⟨rfl⟩ (![(0 : Fin 2)] : Fin 1 → Fin covCurveC.m)))
    (hf₁ : deRham0OfVal f₁ =
      HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv (curveU1.ι ≫ sC) hβ0_top).trans secEquivCurveU1Top).toAlgHom 0
        (u 0 0 ⟨rfl⟩ (![(0 : Fin 1)] : Fin 1 → Fin covCurveU1.m)))
    (hdu : (HodgeComputer.CechDeRham.cechDeRhamBicomplex (curveU1.ι ≫ sC) covCurveU1).totD 0 u 1 0 ⟨rfl⟩ (![(0 : Fin 1)] : Fin 1 → Fin covCurveU1.m) =
      (HodgeComputer.CechDeRham.pullbackChainMap (f := curveU1.ι) rfl covCurveU1 covCurveC ρ hρ).f 1 c 1 0 ⟨rfl⟩ (![(0 : Fin 1)] : Fin 1 → Fin covCurveU1.m)) :
    HodgeComputer.CechDeRham.kaehlerMap (IsScalarTower.toAlgHom K O0Ring R1) ω₀ = KaehlerDifferential.D K R1 f₁ := by
  let α0 : Fin 1 → Fin covCurveC.m := ![(0 : Fin 2)]
  let β0 : Fin 1 → Fin covCurveU1.m := ![(0 : Fin 1)]
  have hI0 : covCurveC.inter α0 = curveOpen false := curveC_inter_eq_0 α0 rfl
  let eq0 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α0) ≃ₐ[K] O0Ring := (secEqAlgEquiv sC hI0).trans secEquivCurve0
  let eqU1 : HodgeComputer.CechDeRham.Sec (curveU1.ι ≫ sC) (covCurveU1.inter β0) ≃ₐ[K] R1 :=
    (secEqAlgEquiv (curveU1.ι ≫ sC) hβ0_top).trans secEquivCurveU1Top
  apply deRham1OfKaehler_injective
  have hL : HodgeComputer.CechDeRham.deRhamMap eqU1.toAlgHom 1
      ((HodgeComputer.CechDeRham.cechDeRhamBicomplex (curveU1.ι ≫ sC) covCurveU1).totD 0 u 1 0 ⟨rfl⟩ β0) =
      deRham1OfKaehler (KaehlerDifferential.D K R1 f₁) := by
    have hdt : (HodgeComputer.CechDeRham.cechDeRhamBicomplex (curveU1.ι ≫ sC) covCurveU1).totD 0 u 1 0 ⟨rfl⟩ β0 =
        HodgeComputer.CechDeRham.deRhamDiff K _ 0 (u 0 0 ⟨rfl⟩ β0) :=
      congrFun (HodgeComputer.CechDeRham.KBicomplex.totD_succ_zero (B := HodgeComputer.CechDeRham.cechDeRhamBicomplex (curveU1.ι ≫ sC) covCurveU1) (n := 0) (p := 0) ⟨rfl⟩ u) β0
    rw [hdt, HodgeComputer.CechDeRham.deRhamMap_diff, ← hf₁, deRhamDiff_zero_deRham0OfVal]
  have hR : HodgeComputer.CechDeRham.deRhamMap eqU1.toAlgHom 1
      ((HodgeComputer.CechDeRham.pullbackChainMap (f := curveU1.ι) rfl covCurveU1 covCurveC ρ hρ).f 1 c 1 0 ⟨rfl⟩ β0) =
      deRham1OfKaehler (HodgeComputer.CechDeRham.kaehlerMap (IsScalarTower.toAlgHom K O0Ring R1) ω₀) := by
    have hρβ : ρ ∘ β0 = α0 := by funext i; fin_cases i; exact hρ0
    have hle_pb : covCurveU1.inter β0 ≤ curveU1.ι ⁻¹ᵁ covCurveC.inter α0 := by
      have h0 := hρ ⟨0, by decide⟩
      rw [hρ0] at h0
      rw [hβ0_top, hI0]
      exact h0
    have hpb_eq : (HodgeComputer.CechDeRham.pullbackChainMap (f := curveU1.ι) rfl covCurveU1 covCurveC ρ hρ).f 1 c 1 0 ⟨rfl⟩ β0 =
        HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secPullback (f := curveU1.ι) rfl hle_pb) 1 (c 1 0 ⟨rfl⟩ α0) := by
      change HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secPullback (f := curveU1.ι) rfl _) 1 (c 1 0 ⟨rfl⟩ (ρ ∘ β0)) = _
      have hstep : ∀ (γ₁ γ₂ : Fin 1 → Fin covCurveC.m) (_ : γ₁ = γ₂)
          (h₁ : covCurveU1.inter β0 ≤ curveU1.ι ⁻¹ᵁ covCurveC.inter γ₁)
          (h₂ : covCurveU1.inter β0 ≤ curveU1.ι ⁻¹ᵁ covCurveC.inter γ₂),
          HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secPullback (f := curveU1.ι) rfl h₁) 1 (c 1 0 ⟨rfl⟩ γ₁) =
          HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secPullback (f := curveU1.ι) rfl h₂) 1 (c 1 0 ⟨rfl⟩ γ₂) := by
        intro γ₁ γ₂ hγ _ _; subst hγ; rfl
      exact hstep (ρ ∘ β0) α0 hρβ _ hle_pb
    rw [hpb_eq]
    have hcomp_alg : eqU1.toAlgHom.comp (HodgeComputer.CechDeRham.secPullback (f := curveU1.ι) rfl hle_pb) =
        (IsScalarTower.toAlgHom K O0Ring R1).comp eq0.toAlgHom := by
      apply AlgHom.ext; intro s
      have h0_gen : ∀ (U : curveC.Opens) (hU : U = curveOpen false)
          (V : curveU1.toScheme.Opens) (hV : V = ⊤)
          (hle : V ≤ curveU1.ι ⁻¹ᵁ U) (s : HodgeComputer.CechDeRham.Sec sC U),
          ((secEqAlgEquiv (curveU1.ι ≫ sC) hV).trans secEquivCurveU1Top)
            (HodgeComputer.CechDeRham.secPullback (f := curveU1.ι) rfl hle s) =
          algebraMap O0Ring R1 (((secEqAlgEquiv sC hU).trans secEquivCurve0) s) := by
        intro U hU V hV hle s; subst hU; subst hV
        change secEquivCurveU1Top (HodgeComputer.CechDeRham.secPullback (f := curveU1.ι) rfl hle s) = algebraMap O0Ring R1 (secEquivCurve0 s)
        exact secEquivCurveU1Top_pullback hle s
      exact h0_gen _ hI0 _ hβ0_top hle_pb s
    exact deRhamMap_comp_eq_kaehler eqU1.toAlgHom (HodgeComputer.CechDeRham.secPullback (f := curveU1.ι) rfl hle_pb)
      (IsScalarTower.toAlgHom K O0Ring R1) eq0.toAlgHom hcomp_alg (c 1 0 ⟨rfl⟩ α0) ω₀ hω₀
  rw [← hR, ← hdu, hL]

/-- **Full Injectivity of Restriction `H¹_{dR}(C / K) ↪ H¹_{dR}(U₁ / K)`:**
Any algebraic de Rham 1-class on the smooth proper curve `curveC` whose pullback to the affine
open `curveU1 = Spec R₁` vanishes is ALREADY zero in `H¹_{dR}(curveC / K)`! -/
theorem H_dR_pullback_curveU1_injective
    (hC : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveC))
    (hU1 : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveU1.toScheme)) :
    haveI : curveU1.toScheme.IsSeparated :=
      ⟨by rw [← Limits.terminal.comp_from curveU1.ι]; infer_instance⟩
    Function.Injective (HodgeComputer.CechDeRham.H_dR_pullback (f := curveU1.ι)
      (sX := curveU1.ι ≫ sC) (sY := sC) rfl hU1 hC 1) := by
  have _ : curveU1.toScheme.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from curveU1.ι]; infer_instance⟩
  let ρ : Fin covCurveU1.m → Fin covCurveC.m := fun _ => ⟨0, by decide⟩
  have hρ : ∀ i : Fin covCurveU1.m, covCurveU1.open_ i ≤ curveU1.ι ⁻¹ᵁ covCurveC.open_ (ρ i) := by
    intro i x _
    dsimp only [covCurveC, ρ]
    exact curveU1_le_curveOpen_false x.2
  rw [HodgeComputer.CechDeRham.H_dR_pullback_eq_pullbackChainMap (f := curveU1.ι) rfl hU1 hC covCurveU1 covCurveC ρ hρ 1]
  intro x₁ x₂ h
  suffices hker : ∀ x : HodgeComputer.CechDeRham.H_dR sC hC 1,
      ((HodgeComputer.CechDeRham.H_dR_equiv (curveU1.ι ≫ sC) hU1 covCurveU1 1).toLinearMap ∘ₗ
        (HodgeComputer.CechDeRham.pullbackChainMap (f := curveU1.ι) rfl covCurveU1 covCurveC ρ hρ).mapH 1 ∘ₗ
        (HodgeComputer.CechDeRham.H_dR_equiv sC hC covCurveC 1).symm.toLinearMap) x = 0 → x = 0 by
    exact sub_eq_zero.mp (hker (x₁ - x₂) (by rw [map_sub, h, sub_self]))
  intro x hx
  let y := (HodgeComputer.CechDeRham.H_dR_equiv sC hC covCurveC 1).symm x
  suffices hy0 : y = 0 by
    apply (HodgeComputer.CechDeRham.H_dR_equiv sC hC covCurveC 1).symm.injective
    simpa [y] using hy0
  have hpb0 : (HodgeComputer.CechDeRham.pullbackChainMap (f := curveU1.ι) rfl covCurveU1 covCurveC ρ hρ).mapH 1 y = 0 := by
    apply (HodgeComputer.CechDeRham.H_dR_equiv (curveU1.ι ≫ sC) hU1 covCurveU1 1).injective
    simpa [y, map_zero] using hx
  clear hx
  revert hpb0
  induction y using Submodule.Quotient.induction_on with | H c =>
  rcases c with ⟨c, hc⟩
  intro hpb0
  change (HodgeComputer.CechDeRham.cechDeRhamComplex sC covCurveC).mkH 1 c hc = 0
  refine (HodgeComputer.CechDeRham.KComplex.mkH_eq_zero_iff (HodgeComputer.CechDeRham.cechDeRhamComplex sC covCurveC) 1 c hc).mpr
    ((HodgeComputer.CechDeRham.KComplex.mem_boundaries_succ_iff (HodgeComputer.CechDeRham.cechDeRhamComplex sC covCurveC) 0 c).mpr ?_)
  have hpb0_mk : (HodgeComputer.CechDeRham.cechDeRhamComplex (curveU1.ι ≫ sC) covCurveU1).mkH 1
      ((HodgeComputer.CechDeRham.pullbackChainMap (f := curveU1.ι) rfl covCurveU1 covCurveC ρ hρ).f 1 c)
      (by
        rw [(HodgeComputer.CechDeRham.pullbackChainMap (f := curveU1.ι) rfl covCurveU1 covCurveC ρ hρ).comm_apply, hc, map_zero]) = 0 :=
    hpb0
  have hpb0_mem := (HodgeComputer.CechDeRham.KComplex.mkH_eq_zero_iff (HodgeComputer.CechDeRham.cechDeRhamComplex (curveU1.ι ≫ sC) covCurveU1) 1 _ _).mp hpb0_mk
  obtain ⟨u, hu⟩ := (HodgeComputer.CechDeRham.KComplex.mem_boundaries_succ_iff (HodgeComputer.CechDeRham.cechDeRhamComplex (curveU1.ι ≫ sC) covCurveU1) 0 _).mp hpb0_mem
  let α0 : Fin 1 → Fin covCurveC.m := ![(0 : Fin 2)]
  let α1 : Fin 1 → Fin covCurveC.m := ![(1 : Fin 2)]
  let α01 : Fin 2 → Fin covCurveC.m := ![(0 : Fin 2), (1 : Fin 2)]
  have hI0 : covCurveC.inter α0 = curveOpen false := curveC_inter_eq_0 α0 rfl
  have hI1 : covCurveC.inter α1 = curveOpen true := curveC_inter_eq_1 α1 rfl
  have hI01 : covCurveC.inter α01 = curveOpen false ⊓ curveOpen true := curveC_inter_eq_01 α01 rfl rfl
  let eq0 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α0) ≃ₐ[K] O0Ring := (secEqAlgEquiv sC hI0).trans secEquivCurve0
  let eq1 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α1) ≃ₐ[K] OInfRing := (secEqAlgEquiv sC hI1).trans secEquivCurveInf
  let eq01 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α01) ≃ₐ[K] O0AwayT := (secEqAlgEquiv sC hI01).trans secEquivCurve0Inf
  obtain ⟨ω₀, hω₀⟩ := deRham1_surj (HodgeComputer.CechDeRham.deRhamMap eq0.toAlgHom 1 (c 1 0 ⟨rfl⟩ α0))
  obtain ⟨ωInf, hωInf⟩ := deRham1_surj (HodgeComputer.CechDeRham.deRhamMap eq1.toAlgHom 1 (c 1 0 ⟨rfl⟩ α1))
  obtain ⟨g₀₁, hg₀₁⟩ := deRham0_surj (HodgeComputer.CechDeRham.deRhamMap eq01.toAlgHom 0 (c 0 1 ⟨rfl⟩ α01))
  let β0 : Fin 1 → Fin covCurveU1.m := ![(0 : Fin 1)]
  have hβ0_top : covCurveU1.inter β0 = ⊤ := by
    apply Opens.ext; ext z
    change z ∈ HodgeComputer.CechDeRham.opensInter covCurveU1.open_ β0 ↔ z ∈ (⊤ : curveU1.toScheme.Opens)
    rw [HodgeComputer.CechDeRham.mem_opensInter (q := 0) covCurveU1.open_ β0 z]
    simp [covCurveU1]
  let eqU1 : HodgeComputer.CechDeRham.Sec (curveU1.ι ≫ sC) (covCurveU1.inter β0) ≃ₐ[K] R1 :=
    (secEqAlgEquiv (curveU1.ι ≫ sC) hβ0_top).trans secEquivCurveU1Top
  obtain ⟨f₁, hf₁⟩ := deRham0_surj (HodgeComputer.CechDeRham.deRhamMap eqU1.toAlgHom 0 (u 0 0 ⟨rfl⟩ β0))
  have hdu : (HodgeComputer.CechDeRham.cechDeRhamBicomplex (curveU1.ι ≫ sC) covCurveU1).totD 0 u 1 0 ⟨rfl⟩ β0 =
      (HodgeComputer.CechDeRham.pullbackChainMap (f := curveU1.ι) rfl covCurveU1 covCurveC ρ hρ).f 1 c 1 0 ⟨rfl⟩ β0 := by
    exact congrFun (congrFun (congrFun (congrFun hu 1) 0) ⟨rfl⟩) β0
  have hω₀_R1 : HodgeComputer.CechDeRham.kaehlerMap (IsScalarTower.toAlgHom K O0Ring R1) ω₀ = KaehlerDifferential.D K R1 f₁ :=
    curveC_pullback_hω₀_R1 ρ rfl hρ c u ω₀ f₁ hβ0_top hω₀ hf₁ hdu
  have hdg01 : KaehlerDifferential.D K O0AwayT g₀₁ =
      HodgeComputer.CechDeRham.kaehlerMap (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) ωInf -
      HodgeComputer.CechDeRham.kaehlerMap (IsScalarTower.toAlgHom K O0Ring O0AwayT) ω₀ :=
    curveC_cocycle_hdg01 c hc ω₀ ωInf g₀₁ hω₀ hωInf hg₀₁
  let fL : LGamma := r1ToLGamma f₁
  have hω₀_L : KaehlerDifferential.map K K O0Ring LGamma ω₀ = KaehlerDifferential.D K LGamma fL := by
    let r1Alg : R1 →ₐ[K] LGamma :=
      { __ := r1ToLGamma
        commutes' := fun c => by
          change r1ToLGamma (algebraMap O0Ring R1 (algebraMap K O0Ring c)) = algebraMap K LGamma c
          rw [r1ToLGamma_algebraMap, ← IsScalarTower.algebraMap_apply K O0Ring LGamma] }
    have hcomp : r1Alg.comp (IsScalarTower.toAlgHom K O0Ring R1) = IsScalarTower.toAlgHom K O0Ring LGamma :=
      AlgHom.ext fun a => r1ToLGamma_algebraMap a
    rw [← kaehlerMap_toAlgHom_eq, ← hcomp, HodgeComputer.CechDeRham.kaehlerMap_comp, LinearMap.comp_apply, hω₀_R1,
      HodgeComputer.CechDeRham.kaehlerMap_D]
    rfl
  obtain ⟨a₀, ha₀⟩ := mem_domain_of_dvr_regular_exact LGamma_kaehler_nontrivial fL ω₀ hω₀_L
  have hωInf_L : KaehlerDifferential.map K K OInfRing LGammaInf ωInf =
      KaehlerDifferential.D K LGammaInf (lGammaEquivInf (fL + o0AwayTToLGamma g₀₁)) :=
    curveC_cocycle_hωInf_L ω₀ ωInf g₀₁ fL hω₀_L hdg01
  obtain ⟨aInf, haInf⟩ :=
    mem_domain_of_dvr_regular_exact LGammaInf_kaehler_nontrivial (lGammaEquivInf (fL + o0AwayTToLGamma g₀₁)) ωInf hωInf_L
  have ha01_diff : overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT aInf) -
      algebraMap O0Ring O0AwayT a₀ = g₀₁ := by
    apply o0AwayTToLGamma_injective
    change o0AwayTToLGammaAlg (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT aInf) -
        algebraMap O0Ring O0AwayT a₀) = o0AwayTToLGammaAlg g₀₁
    rw [map_sub, o0AwayTToLGammaAlg_comp_overlap_symm, haInf,
      show lGammaAlgEquivInf.symm (lGammaEquivInf (fL + o0AwayTToLGamma g₀₁)) = fL + o0AwayTToLGamma g₀₁ from
        lGammaEquivInf.symm_apply_apply _,
      show o0AwayTToLGammaAlg (algebraMap O0Ring O0AwayT a₀) = algebraMap O0Ring LGamma a₀ from by
        change o0AwayTToLGamma (algebraMap O0Ring O0AwayT a₀) = algebraMap O0Ring LGamma a₀
        exact IsLocalization.Away.lift_eq tO0 _ a₀, ha₀]
    rw [add_sub_cancel_left]
    rfl
  have hω₀_D : ω₀ = KaehlerDifferential.D K O0Ring a₀ :=
    o0_kaehler_map_injective (by rw [KaehlerDifferential.map_D, ha₀, hω₀_L])
  have hωInf_D : ωInf = KaehlerDifferential.D K OInfRing aInf :=
    oInf_kaehler_map_injective (by rw [KaehlerDifferential.map_D, haInf, hωInf_L])
  exact curveC_coboundary_eq_of_dvr_primitives c hc ω₀ ωInf g₀₁ hω₀.symm hωInf.symm hg₀₁.symm
    a₀ aInf ha01_diff hω₀_D hωInf_D

end CurveCPullbackInjProof

end FptGlobalOneForm

end

open FptNormContactSeed FptNormContactMap FptGlobalOneForm CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

theorem solution
    (hC : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveC))
    (hU1 : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveU1.toScheme)) :
    haveI : curveU1.toScheme.IsSeparated :=
      ⟨by rw [← Limits.terminal.comp_from curveU1.ι]; infer_instance⟩
    Function.Injective (HodgeComputer.CechDeRham.H_dR_pullback (f := curveU1.ι)
      (sX := curveU1.ι ≫ sC) (sY := sC) rfl hU1 hC 1) :=
  FptGlobalOneForm.H_dR_pullback_curveU1_injective hC hU1
