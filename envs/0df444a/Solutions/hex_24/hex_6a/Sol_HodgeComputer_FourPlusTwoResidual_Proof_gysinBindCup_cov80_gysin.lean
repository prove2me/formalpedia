-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_cov80_gysin
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:55:13.936451+00:00
-- url     : https://prove2.me/submissions/1365c7dc-d393-4e36-9ee3-dd57503369f1

import Definitions.hex_14.hex_db.Def_HodgeComputerFPT_GysinBindCup_Cov80

set_option autoImplicit false

noncomputable section

namespace FptGysinBindCup

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open FptSymbols FptMonomials FptNormContactSeed FptNormContactMap
open HodgeComputer.CechDeRham FptCech FptGysinClass FptGysinBindAlg FptGysinBindChart
open FptCechOmegaLift hiding wt5 wt5_le_two
open scoped BigOperators

private lemma open80_inf_rectOpen_eq_basicOpen (rb : Fin 5 × Fin 16) (k0 : Fin 4) :
    open80 rb ⊓ rectOpen k0 = U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k0)
      (coordRect k0 (idxK rb.2) * fRect k0 rb.1.castSucc * GRect k0 (idxI rb.2))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_pullback.open80_inf_rectOpen_eq_basicOpen rb k0

lemma cov80_opensInter_isLocalization {q : ℕ} (α : Fin (q + 1) → Fin 80) :
    let k0 := idxK (e80.symm (α 0)).2
    ∃ g : Sec sU1xTK (rectOpen k0),
      letI : Algebra (Sec sU1xTK (rectOpen k0)) (Sec sU1xTK (opensInter cov80.open_ α)) :=
        (secRes sU1xTK ((opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _))).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xTK (opensInter cov80.open_ α)) :=
  isLocalization_away_basicOpen_inter (isAffineOpen_rectOpen (idxK (e80.symm (α 0)).2))
    (fun i => cov80.open_ (α i))
    (fun i => ⟨_, open80_inf_rectOpen_eq_basicOpen (e80.symm (α i)) (idxK (e80.symm (α 0)).2)⟩)
    (open80_le_rectOpen (e80.symm (α 0)))

private lemma refinementMap_apply_80_20 (n p q : ℕ) (h : PLift (p + q = n))
    (c : (cechDeRhamBicomplex sU1xTK cov20).totObj n) (α : Fin (q + 1) → Fin 80) :
    (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat n) c p q h α =
      deRhamSecRes sU1xTK
        (show opensInter cov80.open_ α ≤ opensInter cov20.open_ (ρ80_20 ∘ α) from
          le_iInf fun k => (opensInter_le cov80.open_ α k).trans (hρ80_20 (α k)))
        p (c p q h (ρ80_20 ∘ α)) :=
  refinementMap_apply sU1xTK cov20 cov80 ρ80_20 hρ80_20 n p q h c α

lemma gysin80_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 4))
    (h22 : ¬ (p = 2 ∧ q = 2)) (h31 : ¬ (p = 3 ∧ q = 1)) (α : Fin (q + 1) → Fin 80) :
    gysin80 p q hpq α = 0 := by
  change (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 4)
    gysinDataU1xTK.cocycle p q hpq α = 0
  rw [refinementMap_apply_80_20]
  have h0 : gysinDataU1xTK.cocycle p q hpq (ρ80_20 ∘ α) = 0 := by
    unfold FiveOpenGysinData.cocycle
    split_ifs with hp2 hq2 hp3 hq1
    · exact (h22 ⟨hp2, hq2⟩).elim
    · rfl
    · exact (h31 ⟨hp3, hq1⟩).elim
    · rfl
    · rfl
  rw [h0, map_zero]

lemma omega80_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 3))
    (h30 : ¬ (p = 3 ∧ q = 0)) (h21 : ¬ (p = 2 ∧ q = 1)) (α : Fin (q + 1) → Fin 80) :
    omega80 p q hpq α = 0 := by
  have h0 : omegaR_cochain genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth
      p q hpq (ρ80_16 ∘ α) = 0 := by
    unfold omegaR_cochain
    match p, q with
    | 3, 0 => exact (h30 ⟨rfl, rfl⟩).elim
    | 2, 1 => exact (h21 ⟨rfl, rfl⟩).elim
    | 0, _ | 1, _ | 2, 0 | 2, _ + 2 | 3, _ + 1 | _ + 4, _ => rfl
  change deRhamMap (secPullback π₂TH_comp_sTH _) p
    (omegaR_cochain genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth
      p q hpq (ρ80_16 ∘ α)) = 0
  rw [h0, map_zero]

/-- Explicit evaluation of `gysin80 2 2` in chart `k0 = idxK (e80.symm (α 0)).2`. -/
lemma gysin80_22_eq (α : Fin 3 → Fin 80) :
    let k0 := idxK (e80.symm (α 0)).2
    let hk0 : opensInter cov80.open_ α ≤ rectOpen k0 :=
      (opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _)
    gysin80 2 2 ⟨rfl⟩ α =
      gysinA (K := K) (secRes sU1xTK hk0 ∘ fRect k0)
        (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1 := by
  intro k0 hk0
  change (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 4)
    gysinDataU1xTK.cocycle 2 2 ⟨rfl⟩ α = _
  rw [refinementMap_apply_80_20]
  have hc : gysinDataU1xTK.cocycle 2 2 ⟨rfl⟩ (ρ80_20 ∘ α) = gysinDataU1xTK.compA (ρ80_20 ∘ α) := rfl
  rw [hc]
  have htag : ∀ m : Fin 3, gysinDataU1xTK.tag ((ρ80_20 ∘ α) m) = (e80.symm (α m)).1 := fun m => by
    dsimp only [Function.comp_apply, gysinDataU1xTK, ρ80_20]
    rw [Equiv.symm_apply_apply]
  have hle : opensInter cov80.open_ α ≤ opensInter cov20.open_ (ρ80_20 ∘ α) :=
    le_iInf fun k => (opensInter_le cov80.open_ α k).trans (hρ80_20 (α k))
  have hmap := gysinA_map (K := K) (secRes sU1xTK hle) (gysinDataU1xTK.interF (ρ80_20 ∘ α))
    (gysinDataU1xTK.interF_unit (ρ80_20 ∘ α) 0)
    (gysinDataU1xTK.interF_unit (ρ80_20 ∘ α) 1)
    (gysinDataU1xTK.interF_unit (ρ80_20 ∘ α) 2)
  change deRhamMap (secRes sU1xTK hle) 2
      (gysinA (K := K) (gysinDataU1xTK.interF (ρ80_20 ∘ α))
        (gysinDataU1xTK.tag ((ρ80_20 ∘ α) 0)) (gysinDataU1xTK.tag ((ρ80_20 ∘ α) 1))
        (gysinDataU1xTK.tag ((ρ80_20 ∘ α) 2))) = _
  rw [hmap, htag 0, htag 1, htag 2]
  have hf_eq : (secRes sU1xTK hle ∘ gysinDataU1xTK.interF (ρ80_20 ∘ α)) =
      (secRes sU1xTK hk0 ∘ fRect k0) := by
    funext i
    have he : e20.symm ((ρ80_20 ∘ α) 0) = ((e80.symm (α 0)).1, k0) := Equiv.symm_apply_apply e20 _
    have haux : ∀ (p : Fin 5 × Fin 4) (hp : p = ((e80.symm (α 0)).1, k0))
        (h1 : opensInter cov20.open_ (ρ80_20 ∘ α) ≤ open20 p),
        secRes sU1xTK hle (secRes sU1xTK h1 (secRes sU1xTK (open20_le_rectOpen p) (fRect p.2 i))) =
          secRes sU1xTK hk0 (fRect k0 i) := by
      intro p hp h1; subst hp
      rw [← AlgHom.comp_apply, secRes_comp, ← AlgHom.comp_apply, secRes_comp]
    exact haux (e20.symm ((ρ80_20 ∘ α) 0)) he (opensInter_le cov20.open_ (ρ80_20 ∘ α) 0)
  rw [hf_eq]

/-- Explicit evaluation of `gysin80 3 1` in chart `k0 = idxK (e80.symm (α 0)).2`. -/
lemma gysin80_31_eq (α : Fin 2 → Fin 80) :
    let k0 := idxK (e80.symm (α 0)).2
    let hk0 : opensInter cov80.open_ α ≤ rectOpen k0 :=
      (opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _)
    gysin80 3 1 ⟨rfl⟩ α =
      gysinB (K := K) (secRes sU1xTK hk0 ∘ fRect k0)
        (e80.symm (α 0)).1 (e80.symm (α 1)).1 := by
  intro k0 hk0
  change (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 4)
    gysinDataU1xTK.cocycle 3 1 ⟨rfl⟩ α = _
  rw [refinementMap_apply_80_20]
  have hc : gysinDataU1xTK.cocycle 3 1 ⟨rfl⟩ (ρ80_20 ∘ α) = gysinDataU1xTK.compB (ρ80_20 ∘ α) := rfl
  rw [hc]
  have htag : ∀ m : Fin 2, gysinDataU1xTK.tag ((ρ80_20 ∘ α) m) = (e80.symm (α m)).1 := fun m => by
    dsimp only [Function.comp_apply, gysinDataU1xTK, ρ80_20]
    rw [Equiv.symm_apply_apply]
  have hle : opensInter cov80.open_ α ≤ opensInter cov20.open_ (ρ80_20 ∘ α) :=
    le_iInf fun k => (opensInter_le cov80.open_ α k).trans (hρ80_20 (α k))
  have hmap := gysinB_map (K := K) (secRes sU1xTK hle) (gysinDataU1xTK.interF (ρ80_20 ∘ α))
    (gysinDataU1xTK.interF_unit (ρ80_20 ∘ α) 0)
    (gysinDataU1xTK.interF_unit (ρ80_20 ∘ α) 1)
  change deRhamMap (secRes sU1xTK hle) 3
      (gysinB (K := K) (gysinDataU1xTK.interF (ρ80_20 ∘ α))
        (gysinDataU1xTK.tag ((ρ80_20 ∘ α) 0)) (gysinDataU1xTK.tag ((ρ80_20 ∘ α) 1))) = _
  rw [hmap, htag 0, htag 1]
  have hf_eq : (secRes sU1xTK hle ∘ gysinDataU1xTK.interF (ρ80_20 ∘ α)) =
      (secRes sU1xTK hk0 ∘ fRect k0) := by
    funext i
    have he : e20.symm ((ρ80_20 ∘ α) 0) = ((e80.symm (α 0)).1, k0) := Equiv.symm_apply_apply e20 _
    have haux : ∀ (p : Fin 5 × Fin 4) (hp : p = ((e80.symm (α 0)).1, k0))
        (h1 : opensInter cov20.open_ (ρ80_20 ∘ α) ≤ open20 p),
        secRes sU1xTK hle (secRes sU1xTK h1 (secRes sU1xTK (open20_le_rectOpen p) (fRect p.2 i))) =
          secRes sU1xTK hk0 (fRect k0 i) := by
      intro p hp h1; subst hp
      rw [← AlgHom.comp_apply, secRes_comp, ← AlgHom.comp_apply, secRes_comp]
    exact haux (e20.symm ((ρ80_20 ∘ α) 0)) he (opensInter_le cov20.open_ (ρ80_20 ∘ α) 0)
  rw [hf_eq]

end FptGysinBindCup

end

theorem solution : FptGysinBindCup.GysinBindCupCov80GysinBundle where
  cov80_opensInter_isLocalization := FptGysinBindCup.cov80_opensInter_isLocalization
  gysin80_eq_zero_of_ne := FptGysinBindCup.gysin80_eq_zero_of_ne
  omega80_eq_zero_of_ne := FptGysinBindCup.omega80_eq_zero_of_ne
  gysin80_22_eq := FptGysinBindCup.gysin80_22_eq
  gysin80_31_eq := FptGysinBindCup.gysin80_31_eq
