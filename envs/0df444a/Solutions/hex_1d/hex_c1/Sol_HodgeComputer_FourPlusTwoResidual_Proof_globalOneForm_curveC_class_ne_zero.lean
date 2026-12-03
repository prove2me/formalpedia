-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveC_class_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:02:30.980056+00:00
-- url     : https://prove2.me/submissions/44dde918-55bd-4a91-850b-12f82ccd82eb

import Definitions.hex_e9.hex_1d.Def_HodgeComputerFPT_GlobalOneForm_CurveCClass

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial IntermediateField

namespace FptGlobalOneForm

section CurveCClassNZProof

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

private lemma curveC_global_oneForm_cochain_10
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (α : Fin 1 → Fin covCurveC.m) :
    curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ α =
      if h0 : (α 0).1 = 0 then
        HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_0 α (Fin.ext h0))).symm.toAlgHom.comp secEquivCurve0.symm.toAlgHom) 1
          (deRham1OfKaehler ω₀)
      else
        have h1 : (α 0 : Fin 2) = (1 : Fin 2) := by
          have hlt : (α 0).1 < 2 := (α 0).isLt
          apply Fin.ext; change (α 0).1 = 1; omega
        HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_1 α h1)).symm.toAlgHom.comp secEquivCurveInf.symm.toAlgHom) 1
          (deRham1OfKaehler ωInf) := rfl

private lemma curveC_hglue_O0Away
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hglue : KaehlerDifferential.map K K O0Ring LGamma ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.symm.toAlgHom (KaehlerDifferential.map K K OInfRing LGammaInf ωInf)) :
    HodgeComputer.CechDeRham.kaehlerMap (IsScalarTower.toAlgHom K O0Ring O0AwayT) ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) ωInf := by
  apply o0AwayT_kaehler_map_injective
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← HodgeComputer.CechDeRham.kaehlerMap_comp, ← HodgeComputer.CechDeRham.kaehlerMap_comp]
  have hc0 : o0AwayTToLGammaAlg.comp (IsScalarTower.toAlgHom K O0Ring O0AwayT) =
      IsScalarTower.toAlgHom K O0Ring LGamma :=
    AlgHom.ext fun a => by
      change o0AwayTToLGamma (algebraMap O0Ring O0AwayT a) = algebraMap O0Ring LGamma a
      exact IsLocalization.Away.lift_eq tO0 _ a
  have hc1 : o0AwayTToLGammaAlg.comp (overlapAlgEquiv.symm.toAlgHom.comp
      (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) =
      lGammaAlgEquivInf.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing LGammaInf) :=
    AlgHom.ext fun a => o0AwayTToLGammaAlg_comp_overlap_symm a
  rw [hc0, hc1, kaehlerMap_toAlgHom_eq, HodgeComputer.CechDeRham.kaehlerMap_comp, LinearMap.comp_apply,
    kaehlerMap_toAlgHom_eq, hglue]

private lemma curveC_global_oneForm_cochain_closed_11_01
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hglue_O0Away : HodgeComputer.CechDeRham.kaehlerMap (IsScalarTower.toAlgHom K O0Ring O0AwayT) ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) ωInf)
    (α : Fin 2 → Fin covCurveC.m)
    (hα0 : (α 0 : Fin 2) = (0 : Fin 2)) (hα1 : (α 1 : Fin 2) = (1 : Fin 2)) :
    HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 0) 1
        (curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ (α ∘ (0 : Fin 2).succAbove)) =
      HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 1) 1
        (curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ (α ∘ (1 : Fin 2).succAbove)) := by
  let eq01 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α) ≃ₐ[K] O0AwayT :=
    (secEqAlgEquiv sC (curveC_inter_eq_01 α hα0 hα1)).trans secEquivCurve0Inf
  apply deRhamMap_injective_of_algEquiv eq01 1
  have h1 : (α ∘ (0 : Fin 2).succAbove) 0 = (1 : Fin 2) := hα1
  have h0 : ((α ∘ (1 : Fin 2).succAbove) 0).1 = 0 := congrArg Fin.val hα0
  have hnot0 : ((α ∘ (0 : Fin 2).succAbove) 0).1 ≠ 0 := by
    change (α 1).1 ≠ 0; rw [congrArg Fin.val hα1]; decide
  change HodgeComputer.CechDeRham.deRhamMap eq01.toAlgHom 1
      (HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 0)) 1 _) =
    HodgeComputer.CechDeRham.deRhamMap eq01.toAlgHom 1
      (HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 1)) 1 _)
  rw [curveC_global_oneForm_cochain_10, curveC_global_oneForm_cochain_10,
    dif_neg hnot0, dif_pos h0,
    deRhamMap_comp_apply, deRhamMap_comp_apply,
    deRhamMap_comp_apply, deRhamMap_comp_apply, deRhamMap_one_deRham1OfKaehler,
    deRhamMap_one_deRham1OfKaehler]
  have hR : (eq01.toAlgHom.comp (HodgeComputer.CechDeRham.secRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 0))).comp
      ((secEqAlgEquiv sC (curveC_inter_eq_1 _ h1)).symm.toAlgHom.comp secEquivCurveInf.symm.toAlgHom) =
      overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT) :=
    AlgHom.ext fun s => curveC_res01_right _ _ (curveC_inter_eq_01 α hα0 hα1) (curveC_inter_eq_1 _ h1)
      (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 0) s
  have hL : (eq01.toAlgHom.comp (HodgeComputer.CechDeRham.secRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 1))).comp
      ((secEqAlgEquiv sC (curveC_inter_eq_0 _ (Fin.ext h0))).symm.toAlgHom.comp secEquivCurve0.symm.toAlgHom) =
      IsScalarTower.toAlgHom K O0Ring O0AwayT :=
    AlgHom.ext fun s => curveC_res01_left _ _ (curveC_inter_eq_01 α hα0 hα1) (curveC_inter_eq_0 _ (Fin.ext h0))
      (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 1) s
  rw [hR, hL, hglue_O0Away]

private lemma curveC_global_oneForm_cochain_closed_11_10
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hglue_O0Away : HodgeComputer.CechDeRham.kaehlerMap (IsScalarTower.toAlgHom K O0Ring O0AwayT) ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) ωInf)
    (α : Fin 2 → Fin covCurveC.m)
    (hα0 : (α 0 : Fin 2) = (1 : Fin 2)) (hα1 : (α 1 : Fin 2) = (0 : Fin 2)) :
    HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 0) 1
        (curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ (α ∘ (0 : Fin 2).succAbove)) =
      HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 1) 1
        (curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ (α ∘ (1 : Fin 2).succAbove)) := by
  let eq10 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α) ≃ₐ[K] O0AwayT :=
    (secEqAlgEquiv sC (curveC_inter_eq_10 α hα0 hα1)).trans secEquivCurve0Inf
  apply deRhamMap_injective_of_algEquiv eq10 1
  have h0 : ((α ∘ (0 : Fin 2).succAbove) 0).1 = 0 := congrArg Fin.val hα1
  have h1 : (α ∘ (1 : Fin 2).succAbove) 0 = (1 : Fin 2) := hα0
  have hnot0 : ((α ∘ (1 : Fin 2).succAbove) 0).1 ≠ 0 := by
    change (α 0).1 ≠ 0; rw [congrArg Fin.val hα0]; decide
  change HodgeComputer.CechDeRham.deRhamMap eq10.toAlgHom 1
      (HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 0)) 1 _) =
    HodgeComputer.CechDeRham.deRhamMap eq10.toAlgHom 1
      (HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 1)) 1 _)
  rw [curveC_global_oneForm_cochain_10, curveC_global_oneForm_cochain_10,
    dif_pos h0, dif_neg hnot0,
    deRhamMap_comp_apply, deRhamMap_comp_apply,
    deRhamMap_comp_apply, deRhamMap_comp_apply, deRhamMap_one_deRham1OfKaehler,
    deRhamMap_one_deRham1OfKaehler]
  have hL : (eq10.toAlgHom.comp (HodgeComputer.CechDeRham.secRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 0))).comp
      ((secEqAlgEquiv sC (curveC_inter_eq_0 _ (Fin.ext h0))).symm.toAlgHom.comp secEquivCurve0.symm.toAlgHom) =
      IsScalarTower.toAlgHom K O0Ring O0AwayT :=
    AlgHom.ext fun s => curveC_res01_left _ _ (curveC_inter_eq_10 α hα0 hα1) (curveC_inter_eq_0 _ (Fin.ext h0))
      (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 0) s
  have hR : (eq10.toAlgHom.comp (HodgeComputer.CechDeRham.secRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 1))).comp
      ((secEqAlgEquiv sC (curveC_inter_eq_1 _ h1)).symm.toAlgHom.comp secEquivCurveInf.symm.toAlgHom) =
      overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT) :=
    AlgHom.ext fun s => curveC_res01_right _ _ (curveC_inter_eq_10 α hα0 hα1) (curveC_inter_eq_1 _ h1)
      (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 1) s
  rw [hL, hR, hglue_O0Away]

private lemma curveC_global_oneForm_cochain_closed_11
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hglue : KaehlerDifferential.map K K O0Ring LGamma ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.symm.toAlgHom (KaehlerDifferential.map K K OInfRing LGammaInf ωInf))
    (α : Fin 2 → Fin covCurveC.m) :
    HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 0) 1
        (curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ (α ∘ (0 : Fin 2).succAbove)) =
      HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 1) 1
        (curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ (α ∘ (1 : Fin 2).succAbove)) := by
  have hglue_O0Away := curveC_hglue_O0Away ω₀ ωInf hglue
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
  · have hf : α ∘ (0 : Fin 2).succAbove = α ∘ (1 : Fin 2).succAbove := by
      funext m; fin_cases m; change α 1 = α 0; rw [hα1, hα0]
    exact deRhamSecRes_face_congr sC covCurveC (fun β => curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ β) hf _ _
  · exact curveC_global_oneForm_cochain_closed_11_01 ω₀ ωInf hglue_O0Away α hα0 hα1
  · exact curveC_global_oneForm_cochain_closed_11_10 ω₀ ωInf hglue_O0Away α hα0 hα1
  · have hf : α ∘ (0 : Fin 2).succAbove = α ∘ (1 : Fin 2).succAbove := by
      funext m; fin_cases m; change α 1 = α 0; rw [hα1, hα0]
    exact deRhamSecRes_face_congr sC covCurveC (fun β => curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ β) hf _ _

theorem curveC_global_oneForm_class_ne_zero (hC : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveC))
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hglue : KaehlerDifferential.map K K O0Ring LGamma ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.symm.toAlgHom (KaehlerDifferential.map K K OInfRing LGammaInf ωInf))
    (hω₀ : ω₀ ≠ 0) :
    curveC_global_oneForm_class hC ω₀ ωInf hglue ≠ 0 := by
  intro hz
  have hmk0 : (HodgeComputer.CechDeRham.cechDeRhamComplex sC covCurveC).mkH 1
      (curveC_global_oneForm_cochain ω₀ ωInf) (curveC_global_oneForm_cochain_closed ω₀ ωInf hglue) = 0 :=
    (HodgeComputer.CechDeRham.H_dR_equiv sC hC covCurveC 1).injective (by simpa [curveC_global_oneForm_class, map_zero] using hz)
  have hmemB := (HodgeComputer.CechDeRham.KComplex.mkH_eq_zero_iff (HodgeComputer.CechDeRham.cechDeRhamComplex sC covCurveC) 1
    (curveC_global_oneForm_cochain ω₀ ωInf) (curveC_global_oneForm_cochain_closed ω₀ ωInf hglue)).mp hmk0
  obtain ⟨u, hu⟩ := (HodgeComputer.CechDeRham.KComplex.mem_boundaries_succ_iff (HodgeComputer.CechDeRham.cechDeRhamComplex sC covCurveC) 0 _).mp hmemB
  let α0 : Fin 1 → Fin covCurveC.m := ![(0 : Fin 2)]
  let α1 : Fin 1 → Fin covCurveC.m := ![(1 : Fin 2)]
  let α01 : Fin 2 → Fin covCurveC.m := ![(0 : Fin 2), (1 : Fin 2)]
  have hI0 : covCurveC.inter α0 = curveOpen false := curveC_inter_eq_0 α0 rfl
  have hI1 : covCurveC.inter α1 = curveOpen true := curveC_inter_eq_1 α1 rfl
  have hI01 : covCurveC.inter α01 = curveOpen false ⊓ curveOpen true := curveC_inter_eq_01 α01 rfl rfl
  let eq0 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α0) ≃ₐ[K] O0Ring := (secEqAlgEquiv sC hI0).trans secEquivCurve0
  let eq1 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α1) ≃ₐ[K] OInfRing := (secEqAlgEquiv sC hI1).trans secEquivCurveInf
  let eq01 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α01) ≃ₐ[K] O0AwayT := (secEqAlgEquiv sC hI01).trans secEquivCurve0Inf
  obtain ⟨a₀, ha₀⟩ := deRham0_surj (HodgeComputer.CechDeRham.deRhamMap eq0.toAlgHom 0 (u 0 0 ⟨rfl⟩ α0))
  obtain ⟨aInf, haInf⟩ := deRham0_surj (HodgeComputer.CechDeRham.deRhamMap eq1.toAlgHom 0 (u 0 0 ⟨rfl⟩ α1))
  have h01 : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 0 u 0 1 ⟨rfl⟩ α01 = 0 :=
    congrFun (congrFun (congrFun (congrFun hu 0) 1) ⟨rfl⟩) α01
  have hface0 : α01 ∘ (0 : Fin 2).succAbove = α1 := by funext i; fin_cases i; rfl
  have hface1 : α01 ∘ (1 : Fin 2).succAbove = α0 := by funext i; fin_cases i; rfl
  have hle01_1 : covCurveC.inter α01 ≤ covCurveC.inter α1 := by rw [hI01, hI1]; exact inf_le_right
  have hle01_0 : covCurveC.inter α01 ≤ covCurveC.inter α0 := by rw [hI01, hI0]; exact inf_le_left
  have h01' : HodgeComputer.CechDeRham.deRhamSecRes sC hle01_1 0 (u 0 0 ⟨rfl⟩ α1) -
      HodgeComputer.CechDeRham.deRhamSecRes sC hle01_0 0 (u 0 0 ⟨rfl⟩ α0) = 0 := by
    have ht : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 0 u 0 1 ⟨rfl⟩ α01 =
        ∑ m : Fin 2, (-1 : ℤ) ^ m.1 •
          HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α01 m) 0
            (u 0 0 ⟨rfl⟩ (α01 ∘ m.succAbove)) :=
      congrFun (HodgeComputer.CechDeRham.KBicomplex.totD_zero_succ (B := HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC) (n := 0) (q := 0) ⟨rfl⟩ u) α01
    rw [ht, Fin.sum_univ_two] at h01
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul, ← sub_eq_add_neg] at h01
    rw [← deRhamSecRes_face_congr sC covCurveC (fun β => u 0 0 ⟨rfl⟩ β) hface0 _ hle01_1,
      ← deRhamSecRes_face_congr sC covCurveC (fun β => u 0 0 ⟨rfl⟩ β) hface1 _ hle01_0]
    exact h01
  have hmatch : algebraMap O0Ring LGamma a₀ = lGammaAlgEquivInf.symm (algebraMap OInfRing LGammaInf aInf) := by
    have hmap := congrArg (HodgeComputer.CechDeRham.deRhamMap eq01.toAlgHom 0) (sub_eq_zero.mp h01')
    have hR : HodgeComputer.CechDeRham.deRhamMap eq01.toAlgHom 0
        (HodgeComputer.CechDeRham.deRhamSecRes sC hle01_1 0 (u 0 0 ⟨rfl⟩ α1)) =
        deRham0OfVal (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT aInf)) := by
      change HodgeComputer.CechDeRham.deRhamMap eq01.toAlgHom 0 (HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secRes sC hle01_1) 0 _) = _
      rw [deRhamMap_comp_apply]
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
      rw [hca, ← deRhamMap_comp_apply, ← haInf, deRhamMap_zero_deRham0OfVal]; rfl
    have hL : HodgeComputer.CechDeRham.deRhamMap eq01.toAlgHom 0
        (HodgeComputer.CechDeRham.deRhamSecRes sC hle01_0 0 (u 0 0 ⟨rfl⟩ α0)) =
        deRham0OfVal (algebraMap O0Ring O0AwayT a₀) := by
      change HodgeComputer.CechDeRham.deRhamMap eq01.toAlgHom 0 (HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secRes sC hle01_0) 0 _) = _
      rw [deRhamMap_comp_apply]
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
      rw [hca, ← deRhamMap_comp_apply, ← ha₀, deRhamMap_zero_deRham0OfVal]; rfl
    rw [hR, hL] at hmap
    have heq := congrArg o0AwayTToLGammaAlg (deRham0OfVal_injective hmap)
    rw [o0AwayTToLGammaAlg_comp_overlap_symm] at heq
    have hlift : o0AwayTToLGammaAlg (algebraMap O0Ring O0AwayT a₀) = algebraMap O0Ring LGamma a₀ := by
      change o0AwayTToLGamma (algebraMap O0Ring O0AwayT a₀) = algebraMap O0Ring LGamma a₀
      exact IsLocalization.Away.lift_eq tO0 _ a₀
    exact hlift.symm.trans heq.symm
  have h10 : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 0 u 1 0 ⟨rfl⟩ α0 =
      curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ α0 :=
    congrFun (congrFun (congrFun (congrFun hu 1) 0) ⟨rfl⟩) α0
  have hd0 : HodgeComputer.CechDeRham.deRhamDiff K _ 0 (u 0 0 ⟨rfl⟩ α0) = curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ α0 := by
    have ht : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 0 u 1 0 ⟨rfl⟩ α0 =
        HodgeComputer.CechDeRham.deRhamDiff K _ 0 (u 0 0 ⟨rfl⟩ α0) :=
      congrFun (HodgeComputer.CechDeRham.KBicomplex.totD_succ_zero (B := HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC) (n := 0) (p := 0) ⟨rfl⟩ u) α0
    rwa [← ht]
  have hω₀_eq : ω₀ = KaehlerDifferential.D K O0Ring a₀ := by
    have hm := congrArg (HodgeComputer.CechDeRham.deRhamMap eq0.toAlgHom 1) hd0
    rw [HodgeComputer.CechDeRham.deRhamMap_diff, ← ha₀, deRhamDiff_zero_deRham0OfVal,
      curveC_global_oneForm_cochain_10, dif_pos (show (α0 0).1 = 0 from rfl), deRhamMap_comp_apply] at hm
    have hid : eq0.toAlgHom.comp ((secEqAlgEquiv sC (curveC_inter_eq_0 α0 rfl)).symm.toAlgHom.comp secEquivCurve0.symm.toAlgHom) =
        AlgHom.id K O0Ring := AlgHom.ext fun s => by simp [eq0, secEqAlgEquiv]
    rw [hid, deRhamMap_id_apply] at hm
    exact (deRham1OfKaehler_injective hm).symm
  have halg : IsAlgebraic K (algebraMap O0Ring LGamma a₀) :=
    globalFunc_isAlgebraic_over_K a₀ aInf (by
      have h1 := congrArg lGammaAlgEquivInf hmatch
      rw [AlgEquiv.apply_symm_apply] at h1
      exact h1)
  have h0 : ω₀ = 0 := o0_kaehler_map_injective (by
    rw [hω₀_eq, KaehlerDifferential.map_D, kaehler_D_eq_zero_of_isAlgebraic halg, map_zero])
  exact hω₀ h0

end CurveCClassNZProof

end FptGlobalOneForm

end

open FptNormContactSeed FptNormContactMap FptGlobalOneForm CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

theorem solution (hC : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveC))
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hglue : KaehlerDifferential.map K K O0Ring LGamma ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.symm.toAlgHom (KaehlerDifferential.map K K OInfRing LGammaInf ωInf))
    (hω₀ : ω₀ ≠ 0) :
    curveC_global_oneForm_class hC ω₀ ωInf hglue ≠ 0 :=
  FptGlobalOneForm.curveC_global_oneForm_class_ne_zero hC ω₀ ωInf hglue hω₀
