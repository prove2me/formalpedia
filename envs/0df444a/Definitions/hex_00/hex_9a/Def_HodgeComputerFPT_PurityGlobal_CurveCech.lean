-- Prove2me | Definitions.hex_00.hex_9a.Def_HodgeComputerFPT_PurityGlobal_CurveCech
-- name    : HodgeComputerFPT_PurityGlobal_CurveCech
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:42:09.550755+00:00
-- url     : https://prove2.me/theorems/009adbe7-31d1-5fc2-ad5b-be1b492ef560
-- title:
--   PurityGlobal CurveCech: Two-Open Čech Cover, Chart Equivalences, and `mkCurve0Cochain`
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_PurityGlobal_CurveCech` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptPurityGlobal.lean

import Definitions.hex_3e.hex_30.Def_HodgeComputerFPT_PurityGlobal_CurveCharts
import Definitions.hex_73.hex_6d.Def_HodgeComputerFPT_PurityGlobal_CurveAlg

/-!
# PurityGlobal CurveCech: Two-Open Čech Cover, Chart Equivalences, and `mkCurve0Cochain`
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed FptGysinClass FptPurityBadLocus

namespace FptPurityGlobal

private lemma deRhamMap_sub_deRham0Equiv {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (φ : A →ₐ[K] C) (ψ : B →ₐ[K] C) (a : A) (b : B) :
    deRhamMap φ 0 (deRham0Equiv A a) - deRhamMap ψ 0 (deRham0Equiv B b) =
      deRham0Equiv C (φ a - ψ b) := by
  rw [deRhamMap_deRham0Equiv, deRhamMap_deRham0Equiv, ← map_sub]

/-! ### 1.5: `curveC_H0_restrict_bijective`, `curveC_H1_restrict_injective`, `curveC_support_vanish_below_two` -/

/-- Reducible 2-open cover `{V₀, V_∞}` of `curveC` (so `covC2.m` reduces to `2`). -/
abbrev covC2 : FinAffineCover curveC where
  m := 2
  open_ i := if i.1 = 0 then curveOpen false else curveOpen true
  isAffine i := by split_ifs <;> exact isAffineOpen_curveOpen _
  covers := curveCover2.covers

/-- Reducible 1-open cover `{⊤}` of `curveU1.toScheme` (so `covU1.m` reduces to `1`). -/
abbrev covU1 : FinAffineCover curveU1.toScheme where
  m := 1
  open_ _ := ⊤
  isAffine := curveU1Cover1.isAffine
  covers := curveU1Cover1.covers

/-- Canonical refinement map `Fin 1 → Fin 2` sending `0 ↦ 0` (`curveU1 ≤ curveOpen false`). -/
def ρU1 : Fin 1 → Fin 2 := fun _ => 0

lemma hρU1 (i : Fin 1) :
    covU1.open_ i ≤ curveU1.ι ⁻¹ᵁ covC2.open_ (ρU1 i) := fun x _ =>
  curveU1_le_curveOpen_false x.2

lemma ρU1_comp_zero : ρU1 ∘ (![0] : Fin 1 → Fin 1) = ![0] := by
  funext i; fin_cases i; rfl

lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

lemma covC2_inter_0 :
    covC2.inter (![0] : Fin 1 → Fin 2) = curveOpen false := by
  ext x
  change x ∈ opensInter covC2.open_ ![0] ↔ x ∈ curveOpen false
  rw [mem_opensInter]
  simp

lemma covC2_inter_1 :
    covC2.inter (![1] : Fin 1 → Fin 2) = curveOpen true := by
  ext x
  change x ∈ opensInter covC2.open_ ![1] ↔ x ∈ curveOpen true
  rw [mem_opensInter]
  simp

lemma covC2_inter_01 :
    covC2.inter (![0, 1] : Fin 2 → Fin 2) = curveOpen false ⊓ curveOpen true := by
  ext x
  change x ∈ opensInter covC2.open_ ![0, 1] ↔ x ∈ curveOpen false ⊓ curveOpen true
  rw [mem_opensInter]
  simp [Fin.forall_fin_two]

lemma covC2_inter_10 :
    covC2.inter (![1, 0] : Fin 2 → Fin 2) = curveOpen false ⊓ curveOpen true := by
  ext x
  change x ∈ opensInter covC2.open_ ![1, 0] ↔ x ∈ curveOpen false ⊓ curveOpen true
  rw [mem_opensInter]
  constructor
  · intro h; exact ⟨h 1, h 0⟩
  · rintro ⟨h0, h1⟩ k; fin_cases k <;> assumption

lemma covU1_inter_0 :
    covU1.inter (![0] : Fin 1 → Fin 1) = ⊤ := by
  ext x
  change x ∈ opensInter covU1.open_ ![0] ↔ x ∈ (⊤ : curveU1.toScheme.Opens)
  rw [mem_opensInter]
  simp

/-- Transport sections across equal opens `U = V`. -/
def secEq {X : Scheme.{0}} (sX : X ⟶ SpecK) {U V : X.Opens} (h : U = V) :
    Sec sX U ≃ₐ[K] Sec sX V :=
  AlgEquiv.ofAlgHom (secRes sX (le_of_eq h.symm)) (secRes sX (le_of_eq h))
    (by
      ext x
      exact (AlgHom.congr_fun (secRes_comp sX (le_of_eq h.symm) (le_of_eq h)) x).trans
        (AlgHom.congr_fun (secRes_id sX V) x))
    (by
      ext x
      exact (AlgHom.congr_fun (secRes_comp sX (le_of_eq h) (le_of_eq h.symm)) x).trans
        (AlgHom.congr_fun (secRes_id sX U) x))

def eCov0 : O0Ring ≃ₐ[K] Sec sC (covC2.inter (![0] : Fin 1 → Fin 2)) :=
  o0SecEquiv.trans (secEq sC covC2_inter_0.symm)

def eCov1 : OInfRing ≃ₐ[K] Sec sC (covC2.inter (![1] : Fin 1 → Fin 2)) :=
  oInfSecEquiv.trans (secEq sC covC2_inter_1.symm)

def eCov01 : O0AwayT ≃ₐ[K] Sec sC (covC2.inter (![0, 1] : Fin 2 → Fin 2)) :=
  o0AwayTSecEquiv.trans (secEq sC covC2_inter_01.symm)

def eCovU1 : R1 ≃ₐ[K] Sec (curveU1.ι ≫ sC) (covU1.inter (![0] : Fin 1 → Fin 1)) :=
  r1SecEquiv.trans (secEq (curveU1.ι ≫ sC) covU1_inter_0.symm)

lemma covU1_inter_0_le_preimage :
    covU1.inter (![0] : Fin 1 → Fin 1) ≤ curveU1.ι ⁻¹ᵁ covC2.inter (![0] : Fin 1 → Fin 2) := by
  rw [covU1_inter_0, covC2_inter_0]
  exact top_le_preimage_curveU1.trans (curveU1.ι.preimage_mono curveU1_le_curveOpen_false)

lemma pullbackChainMap_U1_at_0_deg0
    (c : (cechDeRhamComplex sC covC2).obj 0) :
    (pullbackChainMap (f := curveU1.ι) (sY := sC) rfl covU1 covC2 ρU1 hρU1).f 0 c 0 0 ⟨rfl⟩ ![0] =
      deRhamMap (secPullback (f := curveU1.ι) (sY := sC) rfl covU1_inter_0_le_preimage) 0
        (c 0 0 ⟨rfl⟩ ![0]) := by
  have haux : ∀ (β : Fin 1 → Fin 2) (hβ : β = ![0])
      (h1 : covU1.inter (![0] : Fin 1 → Fin 1) ≤ curveU1.ι ⁻¹ᵁ covC2.inter β),
      deRhamMap (secPullback (f := curveU1.ι) (sY := sC) rfl h1) 0 (c 0 0 ⟨rfl⟩ β) =
        deRhamMap (secPullback (f := curveU1.ι) (sY := sC) rfl covU1_inter_0_le_preimage) 0
          (c 0 0 ⟨rfl⟩ ![0]) := by
    intro β hβ h1; subst hβ; rfl
  exact haux (ρU1 ∘ ![0]) ρU1_comp_zero _

lemma pullbackChainMap_U1_at_0_deg1
    (c : (cechDeRhamComplex sC covC2).obj 1) :
    (pullbackChainMap (f := curveU1.ι) (sY := sC) rfl covU1 covC2 ρU1 hρU1).f 1 c (0 + 1) 0 ⟨rfl⟩ ![0] =
      deRhamMap (secPullback (f := curveU1.ι) (sY := sC) rfl covU1_inter_0_le_preimage) 1
        (c 1 0 ⟨rfl⟩ ![0]) := by
  have haux : ∀ (β : Fin 1 → Fin 2) (hβ : β = ![0])
      (h1 : covU1.inter (![0] : Fin 1 → Fin 1) ≤ curveU1.ι ⁻¹ᵁ covC2.inter β),
      deRhamMap (secPullback (f := curveU1.ι) (sY := sC) rfl h1) 1 (c 1 0 ⟨rfl⟩ β) =
        deRhamMap (secPullback (f := curveU1.ι) (sY := sC) rfl covU1_inter_0_le_preimage) 1
          (c 1 0 ⟨rfl⟩ ![0]) := by
    intro β hβ h1; subst hβ; rfl
  exact haux (ρU1 ∘ ![0]) ρU1_comp_zero _

lemma deRhamSecRes_face_congr {X : Scheme.{0}} {sX : X ⟶ SpecK} {U : FinAffineCover X}
    {q p : ℕ} {α : Fin (q + 2) → Fin U.m} {k : Fin (q + 2)} {β : Fin (q + 1) → Fin U.m}
    (hβ : α ∘ k.succAbove = β) (hle : U.inter α ≤ U.inter β)
    (f : ∀ γ : Fin (q + 1) → Fin U.m, deRhamModule K (Sec sX (U.inter γ)) p) :
    deRhamSecRes sX (opensInter_le_face U.open_ α k) p (f (α ∘ k.succAbove)) =
      deRhamSecRes sX hle p (f β) := by
  subst hβ; rfl

lemma secPullback_eCov0 (hle : covU1.inter (![0] : Fin 1 → Fin 1) ≤
      curveU1.ι ⁻¹ᵁ covC2.inter (![0] : Fin 1 → Fin 2)) (a : O0Ring) :
    secPullback (f := curveU1.ι) (sY := sC) rfl hle (eCov0 a) =
      eCovU1 (algebraMap O0Ring R1 a) := by
  change secPullback rfl hle (secRes sC (le_of_eq covC2_inter_0) (o0SecEquiv a)) =
    secRes (curveU1.ι ≫ sC) (le_of_eq covU1_inter_0) (r1SecEquiv (algebraMap O0Ring R1 a))
  rw [← r1SecEquiv_eq_pullback, ← secRes_o0_to_u1]
  have h1 : secPullback (f := curveU1.ι) (sY := sC) rfl hle
      (secRes sC (le_of_eq covC2_inter_0) (o0SecEquiv a)) =
    secPullback (f := curveU1.ι) (sY := sC) rfl
      (hle.trans (curveU1.ι.preimage_mono (le_of_eq covC2_inter_0))) (o0SecEquiv a) := by
    change (curveC.presheaf.map _ ≫ curveU1.ι.appLE _ _ _).hom (o0SecEquiv a) = _
    rw [Scheme.Hom.map_appLE]; rfl
  have h2 : secRes (curveU1.ι ≫ sC) (le_of_eq covU1_inter_0)
      (secPullback (f := curveU1.ι) (sY := sC) rfl top_le_preimage_curveU1
        (secRes sC curveU1_le_curveOpen_false (o0SecEquiv a))) =
    secPullback (f := curveU1.ι) (sY := sC) rfl
      ((le_of_eq covU1_inter_0).trans
        (top_le_preimage_curveU1.trans (curveU1.ι.preimage_mono curveU1_le_curveOpen_false)))
      (o0SecEquiv a) := by
    change ((curveC.presheaf.map _ ≫ curveU1.ι.appLE _ _ _) ≫
      curveU1.toScheme.presheaf.map _).hom (o0SecEquiv a) = _
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]; rfl
  rw [h1, h2]

lemma secRes_eCov0_to_01
    (hle : covC2.inter (![0, 1] : Fin 2 → Fin 2) ≤ covC2.inter (![0] : Fin 1 → Fin 2)) (a : O0Ring) :
    secRes sC hle (eCov0 a) = eCov01 (algebraMap O0Ring O0AwayT a) := by
  change secRes sC hle (secRes sC (le_of_eq covC2_inter_0) (o0SecEquiv a)) =
    secRes sC (le_of_eq covC2_inter_01) (o0AwayTSecEquiv _)
  rw [← secRes_o0_to_overlap]
  exact (AlgHom.congr_fun (secRes_comp sC _ _) (o0SecEquiv a)).trans
    (AlgHom.congr_fun (secRes_comp sC _ _) (o0SecEquiv a)).symm

lemma secRes_eCov1_to_01
    (hle : covC2.inter (![0, 1] : Fin 2 → Fin 2) ≤ covC2.inter (![1] : Fin 1 → Fin 2)) (b : OInfRing) :
    secRes sC hle (eCov1 b) =
      eCov01 (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT b)) := by
  change secRes sC hle (secRes sC (le_of_eq covC2_inter_1) (oInfSecEquiv b)) =
    secRes sC (le_of_eq covC2_inter_01) (o0AwayTSecEquiv _)
  rw [← secRes_oInf_to_overlap]
  exact (AlgHom.congr_fun (secRes_comp sC _ _) (oInfSecEquiv b)).trans
    (AlgHom.congr_fun (secRes_comp sC _ _) (oInfSecEquiv b)).symm

/-- Build a 0-cochain on `covC2` from a pair `(g₀ ∈ O0Ring, gInf ∈ OInfRing)`. -/
def mkCurve0Cochain (g₀ : O0Ring) (gInf : OInfRing) :
    (cechDeRhamBicomplex sC covC2).totObj 0 := fun p q hpq =>
  match p, q, hpq with
  | 0, 0, _ => fun α =>
      if h0 : α 0 = 0 then
        have hα : covC2.inter α = curveOpen false := by
          have h : α = ![0] := by funext i; fin_cases i; exact h0
          rw [h, covC2_inter_0]
        deRhamMap (secEq sC hα.symm).toAlgHom 0 (deRham0Equiv _ (o0SecEquiv g₀))
      else
        have hα : covC2.inter α = curveOpen true := by
          have h1 : α 0 = 1 := (fin_two_cases (α 0)).resolve_left h0
          have h : α = ![1] := by funext i; fin_cases i; exact h1
          rw [h, covC2_inter_1]
        deRhamMap (secEq sC hα.symm).toAlgHom 0 (deRham0Equiv _ (oInfSecEquiv gInf))
  | _ + 1, _, h => absurd h.down (by omega)
  | 0, _ + 1, h => absurd h.down (by omega)

lemma mkCurve0Cochain_zero (g₀ : O0Ring) (gInf : OInfRing) :
    mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩ ![0] = deRham0Equiv _ (eCov0 g₀) := by
  dsimp [mkCurve0Cochain]; rw [deRhamMap_deRham0Equiv]; rfl

lemma mkCurve0Cochain_one (g₀ : O0Ring) (gInf : OInfRing) :
    mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩ ![1] = deRham0Equiv _ (eCov1 gInf) := by
  dsimp [mkCurve0Cochain]; rw [deRhamMap_deRham0Equiv]; rfl

lemma mkCurve0Cochain_totD_10_0 (g₀ : O0Ring) (gInf : OInfRing) :
    KBicomplex.totD (cechDeRhamBicomplex sC covC2) 0 (mkCurve0Cochain g₀ gInf) 1 0 ⟨rfl⟩ ![0] =
      deRham1Equiv _ (kaehlerMap eCov0.toAlgHom (KaehlerDifferential.D K O0Ring g₀)) := by
  rw [KBicomplex.totD_succ_zero]
  change deRhamDiff K _ 0 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩ ![0]) = _
  rw [mkCurve0Cochain_zero, deRhamDiff_deRham0Equiv]
  change deRham1Equiv _ (KaehlerDifferential.D K _ (eCov0.toAlgHom g₀)) = _
  rw [← kaehlerMap_D]

lemma mkCurve0Cochain_totD_10_1 (g₀ : O0Ring) (gInf : OInfRing) :
    KBicomplex.totD (cechDeRhamBicomplex sC covC2) 0 (mkCurve0Cochain g₀ gInf) 1 0 ⟨rfl⟩ ![1] =
      deRham1Equiv _ (kaehlerMap eCov1.toAlgHom (KaehlerDifferential.D K OInfRing gInf)) := by
  rw [KBicomplex.totD_succ_zero]
  change deRhamDiff K _ 0 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩ ![1]) = _
  rw [mkCurve0Cochain_one, deRhamDiff_deRham0Equiv]
  change deRham1Equiv _ (KaehlerDifferential.D K _ (eCov1.toAlgHom gInf)) = _
  rw [← kaehlerMap_D]

lemma mkCurve0Cochain_totD_01_00 (g₀ : O0Ring) (gInf : OInfRing) :
    KBicomplex.totD (cechDeRhamBicomplex sC covC2) 0 (mkCurve0Cochain g₀ gInf) 0 1 ⟨rfl⟩ ![0, 0] = 0 := by
  rw [KBicomplex.totD_zero_succ]
  change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 • deRhamSecRes sC
      (opensInter_le_face covC2.open_ ![0, 0] k) 0 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩ (![0, 0] ∘ k.succAbove)) = 0
  rw [Fin.sum_univ_two]
  have hf0 : (![0, 0] : Fin 2 → Fin 2) ∘ (0 : Fin 2).succAbove = ![0] := by funext i; fin_cases i; rfl
  have hf1 : (![0, 0] : Fin 2 → Fin 2) ∘ (1 : Fin 2).succAbove = ![0] := by funext i; fin_cases i; rfl
  have hle0 : covC2.inter (![0, 0] : Fin 2 → Fin 2) ≤ covC2.inter ![0] := by
    rw [← hf0]; exact opensInter_le_face covC2.open_ ![0, 0] 0
  rw [deRhamSecRes_face_congr hf0 hle0 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩),
    deRhamSecRes_face_congr hf1 hle0 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩)]
  simp

lemma mkCurve0Cochain_totD_01_11 (g₀ : O0Ring) (gInf : OInfRing) :
    KBicomplex.totD (cechDeRhamBicomplex sC covC2) 0 (mkCurve0Cochain g₀ gInf) 0 1 ⟨rfl⟩ ![1, 1] = 0 := by
  rw [KBicomplex.totD_zero_succ]
  change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 • deRhamSecRes sC
      (opensInter_le_face covC2.open_ ![1, 1] k) 0 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩ (![1, 1] ∘ k.succAbove)) = 0
  rw [Fin.sum_univ_two]
  have hf0 : (![1, 1] : Fin 2 → Fin 2) ∘ (0 : Fin 2).succAbove = ![1] := by funext i; fin_cases i; rfl
  have hf1 : (![1, 1] : Fin 2 → Fin 2) ∘ (1 : Fin 2).succAbove = ![1] := by funext i; fin_cases i; rfl
  have hle1 : covC2.inter (![1, 1] : Fin 2 → Fin 2) ≤ covC2.inter ![1] := by
    rw [← hf0]; exact opensInter_le_face covC2.open_ ![1, 1] 0
  rw [deRhamSecRes_face_congr hf0 hle1 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩),
    deRhamSecRes_face_congr hf1 hle1 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩)]
  simp

lemma mkCurve0Cochain_totD_01_01 (g₀ : O0Ring) (gInf : OInfRing) :
    KBicomplex.totD (cechDeRhamBicomplex sC covC2) 0 (mkCurve0Cochain g₀ gInf) 0 1 ⟨rfl⟩ ![0, 1] =
      deRham0Equiv _ (eCov01 (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT gInf) -
        algebraMap O0Ring O0AwayT g₀)) := by
  rw [KBicomplex.totD_zero_succ]
  change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 • deRhamSecRes sC
      (opensInter_le_face covC2.open_ ![0, 1] k) 0 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩ (![0, 1] ∘ k.succAbove)) = _
  rw [Fin.sum_univ_two]
  have hf0 : (![0, 1] : Fin 2 → Fin 2) ∘ (0 : Fin 2).succAbove = ![1] := by funext i; fin_cases i; rfl
  have hf1 : (![0, 1] : Fin 2 → Fin 2) ∘ (1 : Fin 2).succAbove = ![0] := by funext i; fin_cases i; rfl
  have hle0 : covC2.inter (![0, 1] : Fin 2 → Fin 2) ≤ covC2.inter ![1] := by
    rw [← hf0]; exact opensInter_le_face covC2.open_ ![0, 1] 0
  have hle1 : covC2.inter (![0, 1] : Fin 2 → Fin 2) ≤ covC2.inter ![0] := by
    rw [← hf1]; exact opensInter_le_face covC2.open_ ![0, 1] 1
  rw [deRhamSecRes_face_congr hf0 hle0 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩),
    deRhamSecRes_face_congr hf1 hle1 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩)]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, neg_smul,
    one_smul, ← sub_eq_add_neg]
  exact (congrArg₂ Sub.sub
      (congrArg (deRhamSecRes sC hle0 0) (mkCurve0Cochain_one g₀ gInf))
      (congrArg (deRhamSecRes sC hle1 0) (mkCurve0Cochain_zero g₀ gInf))).trans
    ((deRhamMap_sub_deRham0Equiv (secRes sC hle0) (secRes sC hle1) (eCov1 gInf) (eCov0 g₀)).trans
      (congrArg (deRham0Equiv _) (by rw [secRes_eCov1_to_01, secRes_eCov0_to_01, ← map_sub])))

lemma mkCurve0Cochain_totD_01_10 (g₀ : O0Ring) (gInf : OInfRing) :
    KBicomplex.totD (cechDeRhamBicomplex sC covC2) 0 (mkCurve0Cochain g₀ gInf) 0 1 ⟨rfl⟩ ![1, 0] =
      deRham0Equiv _ (secRes sC (le_of_eq covC2_inter_10) (o0AwayTSecEquiv
        (algebraMap O0Ring O0AwayT g₀ - overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT gInf)))) := by
  rw [KBicomplex.totD_zero_succ]
  change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 • deRhamSecRes sC
      (opensInter_le_face covC2.open_ ![1, 0] k) 0 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩ (![1, 0] ∘ k.succAbove)) = _
  rw [Fin.sum_univ_two]
  have hf0 : (![1, 0] : Fin 2 → Fin 2) ∘ (0 : Fin 2).succAbove = ![0] := by funext i; fin_cases i; rfl
  have hf1 : (![1, 0] : Fin 2 → Fin 2) ∘ (1 : Fin 2).succAbove = ![1] := by funext i; fin_cases i; rfl
  have hle0 : covC2.inter (![1, 0] : Fin 2 → Fin 2) ≤ covC2.inter ![0] := by
    rw [← hf0]; exact opensInter_le_face covC2.open_ ![1, 0] 0
  have hle1 : covC2.inter (![1, 0] : Fin 2 → Fin 2) ≤ covC2.inter ![1] := by
    rw [← hf1]; exact opensInter_le_face covC2.open_ ![1, 0] 1
  rw [deRhamSecRes_face_congr hf0 hle0 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩),
    deRhamSecRes_face_congr hf1 hle1 (mkCurve0Cochain g₀ gInf 0 0 ⟨rfl⟩)]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, neg_smul,
    one_smul, ← sub_eq_add_neg]
  have h0 : secRes sC hle0 (eCov0 g₀) =
      secRes sC (le_of_eq covC2_inter_10) (o0AwayTSecEquiv (algebraMap O0Ring O0AwayT g₀)) := by
    rw [← secRes_o0_to_overlap]
    exact (AlgHom.congr_fun (secRes_comp sC _ _) (o0SecEquiv g₀)).trans
      (AlgHom.congr_fun (secRes_comp sC _ _) (o0SecEquiv g₀)).symm
  have h1 : secRes sC hle1 (eCov1 gInf) =
      secRes sC (le_of_eq covC2_inter_10)
        (o0AwayTSecEquiv (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT gInf))) := by
    rw [← secRes_oInf_to_overlap]
    exact (AlgHom.congr_fun (secRes_comp sC _ _) (oInfSecEquiv gInf)).trans
      (AlgHom.congr_fun (secRes_comp sC _ _) (oInfSecEquiv gInf)).symm
  exact (congrArg₂ Sub.sub
      (congrArg (deRhamSecRes sC hle0 0) (mkCurve0Cochain_zero g₀ gInf))
      (congrArg (deRhamSecRes sC hle1 0) (mkCurve0Cochain_one g₀ gInf))).trans
    ((deRhamMap_sub_deRham0Equiv (secRes sC hle0) (secRes sC hle1) (eCov0 g₀) (eCov1 gInf)).trans
      (congrArg (deRham0Equiv _) (by rw [h0, h1, ← map_sub, ← map_sub])))

/-- Intermediate bundle for `curveC_H0_restrict_bijective`. -/
structure PurityGlobalCurveH0Bundle : Prop where
  curveC_H0_restrict_bijective :
    Function.Bijective (H_dR_pullback (f := curveU1.ι) (sY := sC) rfl ⟨curveU1Cover1⟩ ⟨curveCover2⟩ 0)

end FptPurityGlobal

end


