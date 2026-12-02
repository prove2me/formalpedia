-- Prove2me | Definitions.hex_94.hex_3b.Def_HodgeComputerFPT_CechOmegaLift_Charts
-- name    : HodgeComputerFPT_CechOmegaLift_Charts
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:12:28.502602+00:00
-- url     : https://prove2.me/theorems/943b3475-f666-5f05-9e83-85bf102a7109
-- title:
--   HodgeComputer definitions: CechOmegaLift Charts
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_CechOmegaLift_Charts` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCechOmegaLift.lean

import Definitions.hex_df.hex_c5.Def_HodgeComputerFPT_CechOmegaLift_Ext5API
import Definitions.hex_61.hex_ec.Def_HodgeComputerFormal_CechDeRham_BicomplexAPI
import Definitions.hex_8e.hex_cf.Def_HodgeComputerFormal_CechDeRham_LocalAPI
import Definitions.hex_ff.hex_6c.Def_HodgeComputerFormal_CechDeRham_ComplexAPI
import Definitions.hex_23.hex_b6.Def_HodgeComputerFPT_NormContactMap_CyclicRing
import Mathlib.RingTheory.Kaehler.Polynomial

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCechOmegaLift

section GeneralCY3

open FptNormContactMap

theorem mv_pderiv_isHomogeneous {K : Type*} [CommRing K] {p : MvPolynomial (Fin 4) K} {n : ℕ}
    (hp : p.IsHomogeneous n) (j : Fin 4) : (MvPolynomial.pderiv j p).IsHomogeneous (n - 1) := by
  intro m hm
  have hne : (MvPolynomial.pderiv j p).coeff m ≠ 0 := hm
  rw [MvPolynomial.coeff_pderiv] at hne
  have hpne : p.coeff (m + Finsupp.single j 1) ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
  have hdeg := hp hpne
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg ⊢
  simp only [Pi.one_apply, smul_eq_mul, mul_one, Finsupp.add_apply, Finsupp.single_apply] at hdeg ⊢
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq] at hdeg
  simp only [Finset.mem_univ, ↓reduceIte] at hdeg
  omega

section WeightedRingData

variable {K : Type} [CommRing K]
variable (H : MvPolynomial (Fin 4) K)

def Z_hom : Fin 5 → CyclicGradRing K H :=
  ![CyclicGradRing.ofBase (MvPolynomial.X 0),
    CyclicGradRing.ofBase (MvPolynomial.X 1),
    CyclicGradRing.ofBase (MvPolynomial.X 2),
    CyclicGradRing.ofBase (MvPolynomial.X 3),
    CyclicGradRing.uGen]

lemma Z_hom_castSucc (k : Fin 4) : Z_hom H k.castSucc = CyclicGradRing.ofBase (MvPolynomial.X k) := by
  fin_cases k <;> rfl

lemma Z_hom_last : Z_hom H 4 = CyclicGradRing.uGen := rfl

lemma Z_hom_mem (s : Fin 5) : Z_hom H s ∈ CyclicGradRing.grade K H (wt5 s) := by
  fin_cases s
  · exact ⟨MvPolynomial.isHomogeneous_X K 0,
      by simp [Z_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [Z_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · exact ⟨MvPolynomial.isHomogeneous_X K 1,
      by simp [Z_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [Z_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · exact ⟨MvPolynomial.isHomogeneous_X K 2,
      by simp [Z_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [Z_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · exact ⟨MvPolynomial.isHomogeneous_X K 3,
      by simp [Z_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [Z_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · refine ⟨by simp [Z_hom, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero], ?_, ?_⟩
    · change (if 2 ≤ 2 then (1 : MvPolynomial (Fin 4) K).IsHomogeneous (2 - 2) else _)
      simp only [le_refl, ↓reduceIte, tsub_self]
      simpa using MvPolynomial.isHomogeneous_C (Fin 4) (1 : K)
    · simp [Z_hom, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero]

lemma Z_hom_mem_one (k : Fin 4) : Z_hom H k.castSucc ∈ CyclicGradRing.grade K H 1 := by
  have hwk : wt5 k.castSucc = 1 := by fin_cases k <;> decide
  exact hwk ▸ Z_hom_mem H k.castSucc

/-- The 5 Jacobian partial derivatives `(∂₀H, ∂₁H, ∂₂H, ∂₃H, 3u²)` of `u³ + H = 0`. -/
def G_hom : Fin 5 → CyclicGradRing K H :=
  ![CyclicGradRing.ofBase (MvPolynomial.pderiv 0 H),
    CyclicGradRing.ofBase (MvPolynomial.pderiv 1 H),
    CyclicGradRing.ofBase (MvPolynomial.pderiv 2 H),
    CyclicGradRing.ofBase (MvPolynomial.pderiv 3 H),
    (3 : K) • (CyclicGradRing.uGen ^ 2)]

lemma G_hom_castSucc (k : Fin 4) : G_hom H k.castSucc = CyclicGradRing.ofBase (MvPolynomial.pderiv k H) := by
  fin_cases k <;> rfl

lemma G_hom_last : G_hom H 4 = (3 : K) • (CyclicGradRing.uGen ^ 2) := rfl

lemma G_hom_mem {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) (i : Fin 5) :
    G_hom H i ∈ CyclicGradRing.grade K H (6 - wt5 i) := by
  fin_cases i
  · exact ⟨mv_pderiv_isHomogeneous hH 0,
      by simp [G_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [G_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · exact ⟨mv_pderiv_isHomogeneous hH 1,
      by simp [G_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [G_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · exact ⟨mv_pderiv_isHomogeneous hH 2,
      by simp [G_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [G_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · exact ⟨mv_pderiv_isHomogeneous hH 3,
      by simp [G_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [G_hom, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · refine ⟨by simp [G_hom, CyclicGradRing.uGen, pow_two, MvPolynomial.isHomogeneous_zero], ?_, ?_⟩
    · simp [G_hom, CyclicGradRing.uGen, pow_two, MvPolynomial.isHomogeneous_zero]
    · have h1 : ((3 : K) • (CyclicGradRing.uGen (K := K) (H := H)) ^ 2).p2 = MvPolynomial.C (3 : K) := by
        simp [CyclicGradRing.uGen, pow_two, MvPolynomial.C_eq_smul_one]
      change (if 4 ≤ 4 then ((3 : K) • (CyclicGradRing.uGen (K := K) (H := H)) ^ 2).p2.IsHomogeneous (4 - 4) else _)
      simp only [le_refl, ↓reduceIte, tsub_self, h1]
      exact MvPolynomial.isHomogeneous_C (Fin 4) (3 : K)

def R_hom (P4 : MvPolynomial (Fin 4) K) : CyclicGradRing K H :=
  CyclicGradRing.ofBase P4 * CyclicGradRing.uGen

lemma R_hom_mem {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4) :
    R_hom H P4 ∈ CyclicGradRing.grade K H 6 := by
  refine ⟨by simp [R_hom, CyclicGradRing.ofBase, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero], ?_, ?_⟩
  · simp only [show (2 : ℕ) ≤ 6 by decide, ↓reduceIte]
    simpa [R_hom, CyclicGradRing.ofBase, CyclicGradRing.uGen] using hP4
  · simp [R_hom, CyclicGradRing.ofBase, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero]

/-- Partial derivatives `∂_s R` of `R = P₄ · u` (`s ∈ Fin 5`, degree `6 - wt5 s`). -/
def R_deriv (P4 : MvPolynomial (Fin 4) K) : Fin 5 → CyclicGradRing K H :=
  ![CyclicGradRing.ofBase (MvPolynomial.pderiv 0 P4) * CyclicGradRing.uGen,
    CyclicGradRing.ofBase (MvPolynomial.pderiv 1 P4) * CyclicGradRing.uGen,
    CyclicGradRing.ofBase (MvPolynomial.pderiv 2 P4) * CyclicGradRing.uGen,
    CyclicGradRing.ofBase (MvPolynomial.pderiv 3 P4) * CyclicGradRing.uGen,
    CyclicGradRing.ofBase P4]

lemma R_deriv_castSucc (P4 : MvPolynomial (Fin 4) K) (k : Fin 4) :
    R_deriv H P4 k.castSucc = CyclicGradRing.ofBase (MvPolynomial.pderiv k P4) * CyclicGradRing.uGen := by
  fin_cases k <;> rfl

lemma R_deriv_last (P4 : MvPolynomial (Fin 4) K) :
    R_deriv H P4 4 = CyclicGradRing.ofBase P4 := rfl

lemma R_deriv_mem {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4) (s : Fin 5) :
    R_deriv H P4 s ∈ CyclicGradRing.grade K H (6 - wt5 s) := by
  fin_cases s
  · refine ⟨by simp [R_deriv, CyclicGradRing.ofBase, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero], ?_, ?_⟩
    · change (if 2 ≤ 5 then (CyclicGradRing.ofBase (H := H) (MvPolynomial.pderiv 0 P4) * CyclicGradRing.uGen).p1.IsHomogeneous (5 - 2) else _)
      simp only [show (2 : ℕ) ≤ 5 by decide, ↓reduceIte]
      simpa [CyclicGradRing.ofBase, CyclicGradRing.uGen] using mv_pderiv_isHomogeneous hP4 0
    · simp [R_deriv, CyclicGradRing.ofBase, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero]
  · refine ⟨by simp [R_deriv, CyclicGradRing.ofBase, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero], ?_, ?_⟩
    · change (if 2 ≤ 5 then (CyclicGradRing.ofBase (H := H) (MvPolynomial.pderiv 1 P4) * CyclicGradRing.uGen).p1.IsHomogeneous (5 - 2) else _)
      simp only [show (2 : ℕ) ≤ 5 by decide, ↓reduceIte]
      simpa [CyclicGradRing.ofBase, CyclicGradRing.uGen] using mv_pderiv_isHomogeneous hP4 1
    · simp [R_deriv, CyclicGradRing.ofBase, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero]
  · refine ⟨by simp [R_deriv, CyclicGradRing.ofBase, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero], ?_, ?_⟩
    · change (if 2 ≤ 5 then (CyclicGradRing.ofBase (H := H) (MvPolynomial.pderiv 2 P4) * CyclicGradRing.uGen).p1.IsHomogeneous (5 - 2) else _)
      simp only [show (2 : ℕ) ≤ 5 by decide, ↓reduceIte]
      simpa [CyclicGradRing.ofBase, CyclicGradRing.uGen] using mv_pderiv_isHomogeneous hP4 2
    · simp [R_deriv, CyclicGradRing.ofBase, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero]
  · refine ⟨by simp [R_deriv, CyclicGradRing.ofBase, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero], ?_, ?_⟩
    · change (if 2 ≤ 5 then (CyclicGradRing.ofBase (H := H) (MvPolynomial.pderiv 3 P4) * CyclicGradRing.uGen).p1.IsHomogeneous (5 - 2) else _)
      simp only [show (2 : ℕ) ≤ 5 by decide, ↓reduceIte]
      simpa [CyclicGradRing.ofBase, CyclicGradRing.uGen] using mv_pderiv_isHomogeneous hP4 3
    · simp [R_deriv, CyclicGradRing.ofBase, CyclicGradRing.uGen, MvPolynomial.isHomogeneous_zero]
  · exact ⟨hP4, by simp [R_deriv, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [R_deriv, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩

def G_deriv (i s : Fin 5) : CyclicGradRing K H :=
  if hi : i.val < 4 then
    if hs : s.val < 4 then
      CyclicGradRing.ofBase (MvPolynomial.pderiv ⟨s.val, hs⟩ (MvPolynomial.pderiv ⟨i.val, hi⟩ H))
    else 0
  else
    if s = 4 then (6 : K) • CyclicGradRing.uGen else 0

lemma G_deriv_mem {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) (i s : Fin 5) :
    G_deriv H i s ∈ CyclicGradRing.grade K H (6 - wt5 i - wt5 s) := by
  unfold G_deriv
  by_cases hi : i.val < 4
  · by_cases hs : s.val < 4
    · simp only [hi, hs, ↓reduceDIte]
      have hwi : wt5 i = 1 := by revert hi; fin_cases i <;> decide
      have hws : wt5 s = 1 := by revert hs; fin_cases s <;> decide
      rw [hwi, hws]
      exact ⟨mv_pderiv_isHomogeneous (mv_pderiv_isHomogeneous hH ⟨i.val, hi⟩) ⟨s.val, hs⟩,
        by simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
        by simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
    · simp only [hi, hs, ↓reduceDIte]; exact zero_mem _
  · by_cases hs4 : s = 4
    · subst hs4
      have hi4 : i = 4 := Fin.ext (by omega)
      subst hi4
      simp only [hi, ↓reduceDIte, ↓reduceIte]
      have hdeg : 6 - wt5 (4 : Fin 5) - wt5 (4 : Fin 5) = 2 := by decide
      rw [hdeg]
      exact (CyclicGradRing.grade K H 2).smul_mem (6 : K) (Z_hom_mem H 4)
    · simp only [hi, hs4, ↓reduceDIte, ↓reduceIte]; exact zero_mem _

end WeightedRingData

section SmoothThreefold

variable {K : Type} [CommRing K]
variable {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)

def gradZeroEquiv {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    K ≃+* CyclicGradRing.grade K H 0 := by
  letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  exact
    { toFun := fun c => ⟨CyclicGradRing.ofBase (MvPolynomial.C c), by
        refine ⟨MvPolynomial.isHomogeneous_C (Fin 4) c, ?_, ?_⟩
        · change (if 2 ≤ 0 then _ else (0 : MvPolynomial (Fin 4) K) = 0); simp
        · change (if 4 ≤ 0 then _ else (0 : MvPolynomial (Fin 4) K) = 0); simp⟩
      invFun := fun x => x.1.p0.coeff 0
      left_inv := fun c => by simp [CyclicGradRing.ofBase, MvPolynomial.coeff_C]
      right_inv := fun x => by
        apply Subtype.ext; apply CyclicGradRing.ext
        · ext m
          by_cases hm : m = 0
          · subst hm; simp [CyclicGradRing.ofBase, MvPolynomial.coeff_C]
          · have hne0 : (0 : Fin 4 →₀ ℕ) ≠ m := Ne.symm hm
            change (MvPolynomial.C (x.1.p0.coeff 0)).coeff m = x.1.p0.coeff m
            rw [MvPolynomial.coeff_C]; simp only [hne0, ↓reduceIte]
            symm; by_contra hne
            have hdeg := x.2.1 hne
            rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
            simp only [Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_eq_zero_iff] at hdeg
            exact hm (Finsupp.ext fun i => if hmem : i ∈ m.support then hdeg i hmem else Finsupp.notMem_support_iff.mp hmem)
        · have hp1 := x.2.2.1
          simp only [Nat.not_le.mpr (by omega : 0 < 2), ↓reduceIte] at hp1
          exact hp1.symm
        · have hp2 := x.2.2.2
          simp only [Nat.not_le.mpr (by omega : 0 < 4), ↓reduceIte] at hp2
          exact hp2.symm
      map_mul' := fun c d => Subtype.ext (by
        apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase, CyclicGradRing.mul_p0,
          CyclicGradRing.mul_p1, CyclicGradRing.mul_p2])
      map_add' := fun c d => Subtype.ext (by
        apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase]) }

/-- Weighted-projective CY3 threefold `T_H = Proj (CyclicGradRing.grade K H)` over `Spec K`. -/
abbrev THScheme {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) : Scheme.{0} :=
  @Proj _ _ _ _ _ (CyclicGradRing.grade K H) (CyclicGradRing.gradedRing hH)

/-- Structure morphism `sTH : T_H ⟶ Spec K` (definitionally equal to `FptNormContactMap.sTK`
when `H = genericH`). -/
def sTH {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) :
    THScheme hH ⟶ Spec (CommRingCat.of K) :=
  letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  Proj.toSpecZero (CyclicGradRing.grade K H) ≫
    Spec.map (CommRingCat.ofHom (gradZeroEquiv hH).toRingHom)

/-- Index equivalence `Fin 16 ≃ { p : Fin 5 × Fin 4 // p.1.val ≠ p.2.val }`. -/
def idx16Equiv : Fin 16 ≃ { p : Fin 5 × Fin 4 // p.1.val ≠ p.2.val } :=
  (Equiv.cast (by
    have hc : Fintype.card { p : Fin 5 × Fin 4 // p.1.val ≠ p.2.val } = 16 := by decide
    rw [hc])).trans (Fintype.equivFin { p : Fin 5 × Fin 4 // p.1.val ≠ p.2.val }).symm

/-- First index `i ∈ Fin 5` (which Jacobian partial `G_i` is inverted) for `α : Fin 16`. -/
def idxI (α : Fin 16) : Fin 5 := (idx16Equiv α).1.1

/-- Second index `k ∈ Fin 4` (which coordinate `x_k` is inverted) for `α : Fin 16`. -/
def idxK (α : Fin 16) : Fin 4 := (idx16Equiv α).1.2

lemma idxI_ne_idxK (α : Fin 16) : (idxI α).val ≠ (idxK α).val := (idx16Equiv α).2

lemma idxI_ne_idxK_castSucc (α : Fin 16) : idxI α ≠ (idxK α).castSucc := fun h =>
  idxI_ne_idxK α (congrArg Fin.val h)

/-- Homogeneous degree of `G_i * x_k`: `7 - wt5 i` (`6` for `i < 4`, `5` for `i = 4`). -/
def gkDeg (i : Fin 5) : ℕ := (6 - wt5 i) + 1

lemma gkDeg_pos (i : Fin 5) : 0 < gkDeg i := by fin_cases i <;> decide

lemma gk_mem (hH : H.IsHomogeneous 6) (i : Fin 5) (k : Fin 4) :
    G_hom H i * Z_hom H k.castSucc ∈ CyclicGradRing.grade K H (gkDeg i) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  exact SetLike.mul_mem_graded (G_hom_mem hH i) (Z_hom_mem_one H k)

def awayToSec {f : CyclicGradRing K H} {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) f) :
    letI := CyclicGradRing.gradedRing hH
    HomogeneousLocalization.Away (CyclicGradRing.grade K H) f →+* Sec (sTH hH) U :=
  letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  (Proj.awayToSection (CyclicGradRing.grade K H) f ≫
    (THScheme hH).presheaf.map (homOfLE hU).op).hom

def secOf (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} (f : CyclicGradRing K H) (hf : f ∈ CyclicGradRing.grade K H d) : Sec (sTH hH) U :=
  letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  awayToSec hH hU (HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H)
    (Z_hom_mem_one H k) d f (by rw [smul_eq_mul, mul_one]; exact hf))

def zSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (s : Fin 5) :
    Sec (sTH hH) U :=
  secOf hH k hU (Z_hom H s) (Z_hom_mem H s)

def GSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (i : Fin 5) :
    Sec (sTH hH) U :=
  secOf hH k hU (G_hom H i) (G_hom_mem hH i)

def GInvSec (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc)) :
    Sec (sTH hH) U :=
  letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  have hwk : wt5 k.castSucc = 1 := by fin_cases k <;> decide
  have hZk : Z_hom H k.castSucc ∈ CyclicGradRing.grade K H 1 := hwk ▸ Z_hom_mem H k.castSucc
  have hnum : (Z_hom H k.castSucc) ^ (gkDeg i) ∈ CyclicGradRing.grade K H (1 • gkDeg i) := by
    simpa using SetLike.pow_mem_graded (gkDeg i) hZk
  awayToSec hH hU (HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H)
    (gk_mem hH i k) 1 ((Z_hom H k.castSucc) ^ (gkDeg i)) hnum)

lemma basicOpen_gk_le_Z (i : Fin 5) (k : Fin 4) :
    letI := CyclicGradRing.gradedRing hH
    Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc) ≤
      Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc) :=
  letI := CyclicGradRing.gradedRing hH
  Proj.basicOpen_mono (CyclicGradRing.grade K H) _ _ ⟨G_hom H i, mul_comm _ _⟩

end SmoothThreefold

/-- Bundled Part 2A–2D chart & local coordinate theorems for `T_H`. -/
structure ChartsBundle : Prop where
  kaehler_D_pow : ∀ {K A : Type} [CommRing K] [CommRing A] [Algebra K A] (a : A) (n : ℕ),
    KaehlerDifferential.D K A (a ^ n) = ((n : A) * a ^ (n - 1)) • KaehlerDifferential.D K A a
  kaehler_D_aeval : ∀ {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (x : Fin 4 → A) (p : MvPolynomial (Fin 4) K),
    KaehlerDifferential.D K A (MvPolynomial.aeval x p) =
      ∑ j : Fin 4, MvPolynomial.aeval x (MvPolynomial.pderiv j p) • KaehlerDifferential.D K A (x j)
  euler_G_hom : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (_hH : H.IsHomogeneous 6),
    ∑ s : Fin 5, ((wt5 s : ℕ) : K) • (Z_hom H s * G_hom H s) = 0
  euler_R_hom : ∀ {K : Type} [CommRing K] (H : MvPolynomial (Fin 4) K)
    {P4 : MvPolynomial (Fin 4) K} (_hP4 : P4.IsHomogeneous 4),
    ∑ s : Fin 5, ((wt5 s : ℕ) : K) • (Z_hom H s * R_deriv H P4 s) = (6 : K) • R_hom H P4
  G_deriv_symm : ∀ {K : Type} [CommRing K] (H : MvPolynomial (Fin 4) K) (i s : Fin 5),
    G_deriv H i s = G_deriv H s i
  euler_G_deriv : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (_hH : H.IsHomogeneous 6) (i : Fin 5),
    ∑ s : Fin 5, ((wt5 s : ℕ) : K) • (Z_hom H s * G_deriv H i s) = ((6 - wt5 i : ℕ) : K) • G_hom H i
  cov16_covers : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (_h6 : IsUnit (6 : K))
    (_hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)),
    (⨆ α : Fin 16,
      letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
      Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H (idxI α) * Z_hom H (idxK α).castSucc)) = ⊤
  awayToSec_res : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {f : CyclicGradRing K H} {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hU : letI := CyclicGradRing.gradedRing hH; U ≤ Proj.basicOpen (CyclicGradRing.grade K H) f)
    (x : letI := CyclicGradRing.gradedRing hH; HomogeneousLocalization.Away (CyclicGradRing.grade K H) f),
    secRes (sTH hH) hVU (awayToSec hH hU x) = awayToSec hH (hVU.trans hU) x
  awayToSec_awayMap : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {f g y : CyclicGradRing K H} {dg : ℕ}
    (hg : g ∈ CyclicGradRing.grade K H dg) (_hg_pos : 0 < dg) (hy : y = f * g)
    {U : (THScheme hH).Opens}
    (hUy : letI := CyclicGradRing.gradedRing hH; U ≤ Proj.basicOpen (CyclicGradRing.grade K H) y)
    (x : letI := CyclicGradRing.gradedRing hH; HomogeneousLocalization.Away (CyclicGradRing.grade K H) f),
    letI := CyclicGradRing.gradedRing hH
    awayToSec hH hUy (HomogeneousLocalization.awayMap (CyclicGradRing.grade K H) hg hy x) =
      awayToSec hH (hUy.trans (Proj.basicOpen_mono (CyclicGradRing.grade K H) f y ⟨g, hy⟩)) x
  awayToSec_fromZero : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {f : CyclicGradRing K H} {df : ℕ}
    (_hf : f ∈ CyclicGradRing.grade K H df) (_hdf : 0 < df)
    {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH; U ≤ Proj.basicOpen (CyclicGradRing.grade K H) f) (c : K),
    letI := CyclicGradRing.gradedRing hH
    awayToSec hH hU (HomogeneousLocalization.fromZeroRingHom (CyclicGradRing.grade K H)
      (Submonoid.powers f) (gradZeroEquiv hH c)) = algebraMap K (Sec (sTH hH) U) c
  awayToSec_surjective : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {f : CyclicGradRing K H} {df : ℕ} (_hf : f ∈ CyclicGradRing.grade K H df) (_hdf : 0 < df),
    letI := CyclicGradRing.gradedRing hH
    Function.Surjective (awayToSec hH (le_refl (Proj.basicOpen (CyclicGradRing.grade K H) f)))
  secOf_res : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k : Fin 4) {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} (f : CyclicGradRing K H) (hf : f ∈ CyclicGradRing.grade K H d),
    secRes (sTH hH) hVU (secOf hH k hU f hf) = secOf hH k (hVU.trans hU) f hf
  secOf_zero : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (d : ℕ),
    secOf hH k hU (d := d) (0 : CyclicGradRing K H) (zero_mem (CyclicGradRing.grade K H d)) = 0
  secOf_one : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)),
    secOf hH k hU (1 : CyclicGradRing K H) (letI := CyclicGradRing.gradedRing hH; SetLike.one_mem_graded _) = 1
  secOf_add : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} {f g : CyclicGradRing K H}
    (hf : f ∈ CyclicGradRing.grade K H d) (hg : g ∈ CyclicGradRing.grade K H d),
    secOf hH k hU (f + g) (add_mem hf hg) = secOf hH k hU f hf + secOf hH k hU g hg
  secOf_mul : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d₁ d₂ : ℕ} {f g : CyclicGradRing K H}
    (hf : f ∈ CyclicGradRing.grade K H d₁) (hg : g ∈ CyclicGradRing.grade K H d₂),
    secOf hH k hU (f * g) (letI := CyclicGradRing.gradedRing hH; SetLike.mul_mem_graded hf hg) =
      secOf hH k hU f hf * secOf hH k hU g hg
  secOf_pow : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} {f : CyclicGradRing K H} (hf : f ∈ CyclicGradRing.grade K H d) (n : ℕ),
    secOf hH k hU (f ^ n) (letI := CyclicGradRing.gradedRing hH; SetLike.pow_mem_graded n hf) =
      (secOf hH k hU f hf) ^ n
  secOf_smul : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} (c : K) {f : CyclicGradRing K H} (hf : f ∈ CyclicGradRing.grade K H d),
    secOf hH k hU (c • f) ((CyclicGradRing.grade K H d).smul_mem c hf) = c • secOf hH k hU f hf
  secOf_Z_self : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)),
    secOf hH k hU (Z_hom H k.castSucc) (Z_hom_mem H k.castSucc) = 1
  secOf_chart_change : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k l : Fin 4) {U : (THScheme hH).Opens}
    (hUk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    (hUl : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H l.castSucc))
    {d : ℕ} (f : CyclicGradRing K H) (hf : f ∈ CyclicGradRing.grade K H d),
    secOf hH l hUl f hf =
      (secOf hH l hUl (Z_hom H k.castSucc) (Z_hom_mem H k.castSucc)) ^ d * secOf hH k hUk f hf
  secOf_ofBase_eq_aeval : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} (p : MvPolynomial (Fin 4) K) (hp : p.IsHomogeneous d),
    secOf hH k hU (CyclicGradRing.ofBase p)
      ⟨hp, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
        by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩ =
      MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hU j.castSucc) p
  GSec_castSucc : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (j : Fin 4),
    GSec hH k hU j.castSucc =
      MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc) (MvPolynomial.pderiv j H)
  GSec_last : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)),
    GSec hH k hU 4 = (3 : K) • (zSec hH k hU 4) ^ 2
  euler_GSec : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)),
    ∑ s : Fin 5, (wt5 s : Sec (sTH hH) U) * zSec hH k hU s * GSec hH k hU s = 0
  hypersurf_zSec : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)),
    (zSec hH k hU 4) ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hU j.castSucc) H = 0
  sum_GSec_dzSec : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)),
    ∑ s : Fin 5, GSec hH k hU s • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU s) = 0
  GSec_mul_GInvSec : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc)),
    GSec hH k (hU.trans (basicOpen_gk_le_Z hH i k)) i * GInvSec hH i k hU = 1
  deRhamSec_four_eq_zero_on_open : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (i : Fin 5) (k : Fin 4) (_hik : i ≠ k.castSucc)
    (ω : letI := CyclicGradRing.gradedRing hH
      deRhamSec (sTH hH) (Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc)) 4),
    ω = 0

end GeneralCY3

end FptCechOmegaLift


