-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:47:17.585851+00:00
-- url     : https://prove2.me/submissions/0729527f-e7a3-40b6-9187-749622df4c38

import Definitions.hex_c5.hex_01.Def_HodgeComputerFPT_GysinBindP3_Geom
import Theorems.hex_56.hex_f8.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_tk_omega

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

private lemma idOmegaU1_comp_sU1xTK : idOmegaU1 ≫ sU1xTK = sU1xTK :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_tk_omega.idOmegaU1_comp_sU1xTK
private lemma idOmegaU1_preimage_rectOpen (k : Fin 4) : idOmegaU1 ⁻¹ᵁ rectOpen k = rectOpen k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_tk_omega.idOmegaU1_preimage_rectOpen k
private lemma secPullback_idOmegaU1_fromR1 (k : Fin 4) (a : R1) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (fromR1 k a) = fromR1 k a :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_tk_omega.secPullback_idOmegaU1_fromR1 k a
private lemma secPullback_idOmegaU1_coordRect (k j : Fin 4) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (coordRect k j) = coordRect k j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_tk_omega.secPullback_idOmegaU1_coordRect k j
private lemma secPullback_idOmegaU1_uRect (k : Fin 4) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (uRect k) = zeta3K • uRect k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_tk_omega.secPullback_idOmegaU1_uRect k
private lemma secPullback_idOmegaU1_dehom (k : Fin 4) (P : MvPolynomial (Fin 4) R1) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (dehom k P) = dehom k P :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_tk_omega.secPullback_idOmegaU1_dehom k P

lemma secPullback_idOmegaU1_z5Rect (k : Fin 4) (s : Fin 5) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (z5Rect k s) =
      (if s = 4 then zeta3K else 1) • z5Rect k s := by
  refine Fin.lastCases ?_ (fun j => ?_) s
  · have hl : z5Rect k (Fin.last 4) = uRect k := rfl
    rw [hl]
    simp only [show Fin.last 4 = (4 : Fin 5) from rfl, ↓reduceIte]
    exact secPullback_idOmegaU1_uRect k
  · have hc : z5Rect k j.castSucc = coordRect k j := z5Rect_castSucc k j
    rw [hc]
    have hne : j.castSucc ≠ (4 : Fin 5) := Fin.castSucc_ne_last j
    simp only [hne, ↓reduceIte, one_smul]
    exact secPullback_idOmegaU1_coordRect k j

lemma secPullback_idOmegaU1_v5Rect (k : Fin 4) (s : Fin 5) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (v5Rect k s) =
      (if s = 4 then zeta3K else 1) • v5Rect k s := by
  dsimp only [v5Rect]
  rw [map_mul, map_natCast, secPullback_idOmegaU1_z5Rect, mul_smul_comm]

/-- **`ω_T`-Eigenvalue of the Volume 3-Form `Ω_{T_K}`:**
`(id × ω_T)^* (omegaTK3Rect k) = ζ₃ • omegaTK3Rect k`! -/
theorem deRhamPullback_idOmegaU1_omegaTK3Rect (k : Fin 4) :
    deRhamMap (secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm)) 3
        (omegaTK3Rect k) =
      zeta3K • omegaTK3Rect k := by
  let φ := secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm)
  apply Subtype.ext
  change deRhamAlgMap φ (omegaTK3Rect k).1 = zeta3K • (omegaTK3Rect k).1
  rw [omegaTK3Rect_val, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [deRhamAlgMap_smul, deRhamAlgMap_phiFormVal]
  have hc : φ (cRect k j) = cRect k j := secPullback_idOmegaU1_dehom k _
  rw [hc, ← smul_comm]
  congr 1
  have hv : ∀ s : Fin 5, φ (v5Rect k s) = (if s = 4 then zeta3K else 1) • v5Rect k s :=
    secPullback_idOmegaU1_v5Rect k
  have hD : ∀ s : Fin 5, kaehlerMap φ (KaehlerDifferential.D K _ (z5Rect k s)) =
      (if s = 4 then zeta3K else 1) • KaehlerDifferential.D K _ (z5Rect k s) := fun s => by
    rw [kaehlerMap_D, secPullback_idOmegaU1_z5Rect]
    exact LinearMap.map_smul (KaehlerDifferential.D K (Sec sU1xTK (rectOpen k))).toLinearMap _ _
  have hι_smul : ∀ (c : K) (v : KaehlerDifferential K (Sec sU1xTK (rectOpen k))),
      ExteriorAlgebra.ι (Sec sU1xTK (rectOpen k)) (c • v) =
        c • ExteriorAlgebra.ι (Sec sU1xTK (rectOpen k)) v := fun c v =>
    LinearMap.map_smul_of_tower (ExteriorAlgebra.ι (Sec sU1xTK (rectOpen k))) c v
  dsimp only [phiFormVal, sumTriplesVal]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hpqr
  · simp only [Function.comp_apply, hv, hD, hι_smul]
    rw [Finset.sum_smul, Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases heps : eps5 ![m, j.castSucc, p, q, r] = 0
    · simp [heps]
    · have hne : Function.Injective ![m, j.castSucc, p, q, r] := by
        intro a b hab
        by_contra hne_ab
        exact heps (eps5_eq_zero_of_eq hne_ab hab)
      have hsurj : Function.Surjective ![m, j.castSucc, p, q, r] :=
        Finite.injective_iff_surjective.mp hne
      obtain ⟨idx, hidx⟩ := hsurj 4
      have h4_mem : m = 4 ∨ p = 4 ∨ q = 4 ∨ r = 4 := by
        fin_cases idx
        · exact Or.inl hidx
        · exact absurd hidx (Fin.castSucc_ne_last j)
        · exact Or.inr (Or.inl hidx)
        · exact Or.inr (Or.inr (Or.inl hidx))
        · exact Or.inr (Or.inr (Or.inr hidx))
      have hmp : m ≠ p := fun h => by
        have := hne (show (![m, j.castSucc, p, q, r] 0) = (![m, j.castSucc, p, q, r] 2) from h)
        exact absurd this (by decide)
      have hmq : m ≠ q := fun h => by
        have := hne (show (![m, j.castSucc, p, q, r] 0) = (![m, j.castSucc, p, q, r] 3) from h)
        exact absurd this (by decide)
      have hmr : m ≠ r := fun h => by
        have := hne (show (![m, j.castSucc, p, q, r] 0) = (![m, j.castSucc, p, q, r] 4) from h)
        exact absurd this (by decide)
      have hpq : p ≠ q := ne_of_lt hpqr.1
      have hpr : p ≠ r := ne_of_lt (hpqr.1.trans hpqr.2)
      have hqr : q ≠ r := ne_of_lt hpqr.2
      rcases h4_mem with rfl | rfl | rfl | rfl
      · simp only [↓reduceIte, hmp.symm, hmq.symm, hmr.symm, one_smul, smul_mul_assoc, smul_assoc]
      · simp only [↓reduceIte, hmp, hpq.symm, hpr.symm, one_smul, smul_mul_assoc]
        rw [smul_comm]
      · simp only [↓reduceIte, hmq, hpq, hqr.symm, one_smul, mul_smul_comm, smul_mul_assoc]
        rw [smul_comm]
      · simp only [↓reduceIte, hmr, hpr, hqr, one_smul, mul_smul_comm]
        rw [smul_comm]
  · simp

end FptGysinBindP3

end

theorem solution : FptGysinBindP3.GysinBindP3OmegaBundle where
  idOmegaU1_comp_ι := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_tk_omega.idOmegaU1_comp_ι
  idOmegaU1_comp_π₁ := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_tk_omega.idOmegaU1_comp_π₁
  idOmegaU1_comp_π₂ := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_tk_omega.idOmegaU1_comp_π₂
  idOmegaU1_comp_sU1xTK := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_tk_omega.idOmegaU1_comp_sU1xTK
  idOmegaU1_preimage_rectOpen := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_tk_omega.idOmegaU1_preimage_rectOpen
  secPullback_idOmegaU1_fromR1 := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_tk_omega.secPullback_idOmegaU1_fromR1
  secPullback_idOmegaU1_coordRect := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_tk_omega.secPullback_idOmegaU1_coordRect
  secPullback_idOmegaU1_uRect := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_tk_omega.secPullback_idOmegaU1_uRect
  secPullback_idOmegaU1_dehom := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_tk_omega.secPullback_idOmegaU1_dehom
  secPullback_idOmegaU1_z5Rect := FptGysinBindP3.secPullback_idOmegaU1_z5Rect
  secPullback_idOmegaU1_v5Rect := FptGysinBindP3.secPullback_idOmegaU1_v5Rect
  deRhamPullback_idOmegaU1_omegaTK3Rect := FptGysinBindP3.deRhamPullback_idOmegaU1_omegaTK3Rect
