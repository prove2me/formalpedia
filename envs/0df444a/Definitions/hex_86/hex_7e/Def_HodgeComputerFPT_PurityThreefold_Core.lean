-- Prove2me | Definitions.hex_86.hex_7e.Def_HodgeComputerFPT_PurityThreefold_Core
-- name    : HodgeComputerFPT_PurityThreefold_Core
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:50:23.66379+00:00
-- url     : https://prove2.me/theorems/867e014e-5607-5846-adc7-68bc0d90d125
-- title:
--   HodgeComputer definitions: PurityThreefold Core
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_PurityThreefold_Core` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptPurityThreefold.lean

import Definitions.hex_30.hex_47.Def_HodgeComputerFPT_NormContactMapAPI
import Definitions.hex_e9.hex_ef.Def_HodgeComputerFormal_CechDeRham_SupportAPI
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open FptNormContactMap

namespace FptCech

open HodgeComputer.CechDeRham

universe u

def cyclicZeroEquiv (K : Type u) [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) :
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
        apply Subtype.ext
        apply CyclicGradRing.ext
        · ext m
          by_cases hm : m = 0
          · subst hm; simp [CyclicGradRing.ofBase, MvPolynomial.coeff_C]
          · have hne0 : (0 : Fin 4 →₀ ℕ) ≠ m := Ne.symm hm
            change (MvPolynomial.C (x.1.p0.coeff 0)).coeff m = x.1.p0.coeff m
            rw [MvPolynomial.coeff_C]; simp only [hne0, ↓reduceIte]
            symm
            by_contra hne
            have hdeg := x.2.1 hne
            rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
            simp only [Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_eq_zero_iff] at hdeg
            exact hm (Finsupp.ext fun i =>
              if hmem : i ∈ m.support then hdeg i hmem else Finsupp.notMem_support_iff.mp hmem)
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

/-- Structure morphism `sTH : Proj (CyclicGradRing.grade K H) ⟶ Spec K` for any homogeneous sextic
`H : MvPolynomial (Fin 4) K`, matching `FptNormContactMap.sTK`. -/
def sTH {K : Type u} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    Proj (CyclicGradRing.grade K H) ⟶ Spec (CommRingCat.of K) :=
  letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  Proj.toSpecZero (CyclicGradRing.grade K H) ≫
    Spec.map (CommRingCat.ofHom (cyclicZeroEquiv K hH).toRingHom)

/-- Exact agreement `sTH genericH_isHomogeneous = sTK`. -/
theorem sTH_genericH_eq_sTK :
    sTH FptNormContactMap.genericH_isHomogeneous = FptNormContactMap.sTK := by
  unfold sTH FptNormContactMap.sTK
  congr 1

/-- Main codimension-2 algebraic de Rham purity theorem on smooth cyclic triple covers `T_H`. -/
structure PurityThreefoldMainBundle : Prop where
  H_dR_support_vanish_cyclicThreefold :
    ∀ {K : Type u} [Field K] [CharZero K]
      {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6),
      (∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
        Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) →
      ∀ {F G : MvPolynomial (Fin 4) K} {dF dG : ℕ},
      F.IsHomogeneous dF → G.IsHomogeneous dG → 0 < dF → 0 < dG →
      IsRelPrime F G → IsRelPrime H G →
      letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
      let U_FG : (Proj (CyclicGradRing.grade K H)).Opens :=
        Proj.basicOpen (CyclicGradRing.grade K H) (CyclicGradRing.ofBase (H := H) (H * F)) ⊔
        Proj.basicOpen (CyclicGradRing.grade K H) (CyclicGradRing.ofBase (H := H) G)
      ∀ (hTH : Nonempty (FinAffineCover (Proj (CyclicGradRing.grade K H))))
        (hUFG : Nonempty (FinAffineCover U_FG.toScheme)) (q : ℤ), q < 4 →
        Subsingleton (H_dR_support (j := U_FG.ι) (sX := sTH hH) rfl hTH hUFG q)

end FptCech


