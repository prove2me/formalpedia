-- Prove2me | solution 1 for ReplParity.theorem_3_6_decoding
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T06:20:53.763706+00:00
-- url     : https://prove2.me/submissions/53bd2d55-5f45-4b5d-af5d-7e7c1550f172

import Mathlib
import Definitions.hex_36.hex_6c.Def_ReplParity_parity
import Definitions.hex_cc.hex_cf.Def_ReplParity_err
import Definitions.hex_b8.hex_b7.Def_ReplParity_massOutside

open ReplParity

theorem solution (d : ℕ) (Z : Subsp (d + 1)) :
    (∀ zs : Vec d, Z ≤ hyperplaneG zs → eLast d ∉ Z) ∧
    (eLast d ∉ Z → ∃ z : Vec d, Z ≤ hyperplaneG z) ∧
    (∀ (D : PMF (Example d)) (z : Vec d), Z ≤ hyperplaneG z →
      err D (parity z) ≤ massOutside (D.map lift) Z) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro zs hZ hmem
    have h := hZ hmem
    change zs ⬝ᵥ Fin.init (eLast d) = eLast d (Fin.last d) at h
    have h0 : (Fin.init (eLast d) : Vec d) = 0 := by
      funext i
      simp [Fin.init, eLast, Pi.single_apply, Fin.castSucc_ne_last]
    have h1 : eLast d (Fin.last d) = 1 := by simp [eLast]
    rw [h0, dotProduct_zero, h1] at h
    exact absurd h (by decide)
  · intro hnot
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem hnot
    refine ⟨fun i => f (Pi.single (Fin.castSucc i) 1), ?_⟩
    intro v hv
    have hfv : f v = 0 := LinearMap.mem_ker.mp (hle hv)
    show ∑ i : Fin d, f (Pi.single i.castSucc 1) * v i.castSucc = v (Fin.last d)
    have hexp := LinearMap.pi_apply_eq_sum_univ f v
    rw [Fin.sum_univ_castSucc] at hexp
    have hlast : f (fun j => if Fin.last d = j then (1 : ZMod 2) else 0) = 1 := by
      have e : (fun j => if Fin.last d = j then (1 : ZMod 2) else 0) = eLast d := by
        funext j
        simp [eLast, Pi.single_apply, eq_comm]
      rw [e]
      have h2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact h2 _ hf
    have hsingle : ∀ i : Fin d,
        (fun j => if Fin.castSucc i = j then (1 : ZMod 2) else 0) =
          Pi.single (Fin.castSucc i) 1 := by
      intro i
      funext j
      simp [Pi.single_apply, eq_comm]
    rw [hfv, hlast] at hexp
    simp only [hsingle, smul_eq_mul, mul_one] at hexp
    have hchar : ∀ a b : ZMod 2, 0 = a + b → a = b := by decide
    have hcomm : ∑ i : Fin d, f (Pi.single i.castSucc 1) * v i.castSucc =
        ∑ i : Fin d, v i.castSucc * f (Pi.single i.castSucc 1) :=
      Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [hcomm]
    exact hchar _ _ hexp
  · intro D z hZ
    unfold err massOutside
    have hinj : Function.Injective (lift : Example d → Vec (d + 1)) := by
      intro e1 e2 h
      unfold lift at h
      have := Fin.snoc_injective2 h
      exact Prod.ext this.1 this.2
    have key : ∀ G : Vec (d + 1) → ℝ, (∀ v, 0 ≤ G v) →
        ∑ e : Example d, G (lift e) ≤ ∑ v, G v := by
      intro G hG
      rw [← Finset.sum_image (f := G) (s := Finset.univ) (g := lift) (fun a _ b _ h => hinj h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hG v)
    refine le_trans ?_ (key _ ?_)
    · apply Finset.sum_le_sum
      intro e _
      beta_reduce
      have hge : (D e).toReal ≤ ((D.map lift) (lift e)).toReal := by
        apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        rw [PMF.map_apply]
        refine le_trans ?_ (ENNReal.le_tsum e)
        simp
      by_cases hp : parity z e.1 ≠ e.2
      · have hnot : lift e ∉ Z := by
          intro hmem
          have h := hZ hmem
          change z ⬝ᵥ Fin.init (lift e) = lift e (Fin.last d) at h
          apply hp
          unfold lift at h
          rw [Fin.init_snoc, Fin.snoc_last] at h
          exact h
        rw [if_pos hp, if_pos hnot]
        exact hge
      · rw [if_neg hp]
        split_ifs
        · exact le_rfl
        · exact ENNReal.toReal_nonneg
    · intro v
      beta_reduce
      split_ifs
      · exact le_rfl
      · exact ENNReal.toReal_nonneg
