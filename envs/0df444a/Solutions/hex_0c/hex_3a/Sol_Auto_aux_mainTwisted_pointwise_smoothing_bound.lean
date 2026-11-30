-- Prove2me | solution 1 for Auto.aux_mainTwisted_pointwise_smoothing_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:56:06.63027+00:00
-- url     : https://prove2.me/submissions/3f2963a7-92ff-4d2c-871d-7ea6bea47ea7

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_52.hex_a1.Thm_Auto_aux_mainTwisted_delta_expand
public import Theorems.hex_ce.hex_46.Thm_Auto_aux_mainTwisted_delta_converges
public import Theorems.hex_bf.hex_a3.Thm_Auto_aux_mainTwisted_jump_norm_le_tsum
public import Theorems.hex_08.hex_d7.Thm_Auto_aux_mainTwisted_s0_expand
public import Theorems.hex_1b.hex_2d.Thm_Auto_aux_mainTwisted_jumpNorm_add_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
namespace Auto
theorem _root_.solution {n J : ℕ} (hn : 2 ≤ n)
    (b : windowBasedBumpFunctions)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (t : aux_scaleChain J) (j : Fin J)
    (hI : MemLp (aux_indicator (Set.Icc (0 : ℝ) 1)) 2 volume)
    (hphi0 : MemLp (fun x ↦ b.phi0 x) 2 volume)
    (hzero : ∀ k : ℤ, MemLp (windowBasedBumpFunctions.phiZero b k) 2 volume)
    (hone : ∀ k : ℤ, MemLp (windowBasedBumpFunctions.phiOne b k) 2 volume)
    (htwo : ∀ k : ℤ, MemLp (windowBasedBumpFunctions.phiTwo b k) 2 volume) :
    aux_mainTwisted_jumpNorm f t j (aux_indicator (Set.Icc (0 : ℝ) 1)) ≤
      aux_mainTwisted_jumpNorm f t j (fun x ↦ b.phi0 x) +
        (aux_mainTwisted_jumpNorm f t j (windowBasedBumpFunctions.phiZero b (-2)) +
          (aux_mainTwisted_jumpNorm f t j (windowBasedBumpFunctions.phiZero b (-1)) +
            aux_mainTwisted_jumpNorm f t j (windowBasedBumpFunctions.phiZero b 0)) +
          ∑' q : ℕ, aux_mainTwisted_jumpNorm f t j
            (windowBasedBumpFunctions.phiZero b ((q + 1 : ℕ) : ℤ))) +
        ∑' q : ℕ, aux_mainTwisted_jumpNorm f t j
          (windowBasedBumpFunctions.phiOne b (-((q + 1 : ℕ) : ℤ))) +
        ∑' q : ℕ, aux_mainTwisted_jumpNorm f t j
          (windowBasedBumpFunctions.phiTwo b (-((q + 1 : ℕ) : ℤ))) := by
  have hs0mem : MemLp (b.smoothingPartialSum 0) 2 volume := by
    rw [aux_mainTwisted_s0_expand]
    exact hphi0.add ((hzero (-2)).add ((hzero (-1)).add (hzero 0)))
  have hresmem : MemLp
      (aux_indicator (Set.Icc (0 : ℝ) 1) - b.smoothingPartialSum 0) 2 volume :=
    hI.sub hs0mem
  have hdeltamem (q : ℕ) : MemLp (aux_mainTwisted_delta b q) 2 volume := by
    rw [aux_mainTwisted_delta_expand]
    have hrest : MemLp
        (windowBasedBumpFunctions.phiOne b (-((q + 1 : ℕ) : ℤ)) +
          windowBasedBumpFunctions.phiTwo b (-((q + 1 : ℕ) : ℤ))) 2 volume :=
      (hone (-((q + 1 : ℕ) : ℤ))).add (htwo (-((q + 1 : ℕ) : ℤ)))
    exact (hzero ((q + 1 : ℕ) : ℤ)).add hrest
  have hresidual : aux_mainTwisted_jumpNorm f t j
      (aux_indicator (Set.Icc (0 : ℝ) 1) - b.smoothingPartialSum 0) ≤
      ∑' q : ℕ, aux_mainTwisted_jumpNorm f t j (aux_mainTwisted_delta b q) := by
    simpa only [aux_mainTwisted_jumpNorm] using
      aux_mainTwisted_jump_norm_le_tsum hn f
        (aux_indicator (Set.Icc (0 : ℝ) 1) - b.smoothingPartialSum 0)
        (aux_mainTwisted_delta b) hresmem hdeltamem (aux_mainTwisted_delta_converges b)
        (t.2.2 _) (t.2.2 _)
  have hdelta (q : ℕ) : aux_mainTwisted_jumpNorm f t j (aux_mainTwisted_delta b q) ≤
      aux_mainTwisted_jumpNorm f t j
          (windowBasedBumpFunctions.phiZero b ((q + 1 : ℕ) : ℤ)) +
        (aux_mainTwisted_jumpNorm f t j
            (windowBasedBumpFunctions.phiOne b (-((q + 1 : ℕ) : ℤ))) +
          aux_mainTwisted_jumpNorm f t j
            (windowBasedBumpFunctions.phiTwo b (-((q + 1 : ℕ) : ℤ)))) := by
    rw [aux_mainTwisted_delta_expand]
    let z : ℝ → ℝ := windowBasedBumpFunctions.phiZero b ((q + 1 : ℕ) : ℤ)
    let o : ℝ → ℝ := windowBasedBumpFunctions.phiOne b (-((q + 1 : ℕ) : ℤ))
    let w : ℝ → ℝ := windowBasedBumpFunctions.phiTwo b (-((q + 1 : ℕ) : ℤ))
    have hz : MemLp z 2 volume := by
      dsimp [z]
      exact hzero _
    have ho : MemLp o 2 volume := by
      dsimp [o]
      exact hone _
    have hw : MemLp w 2 volume := by
      dsimp [w]
      exact htwo _
    change aux_mainTwisted_jumpNorm f t j (z + (o + w)) ≤
      aux_mainTwisted_jumpNorm f t j z +
        (aux_mainTwisted_jumpNorm f t j o + aux_mainTwisted_jumpNorm f t j w)
    exact (aux_mainTwisted_jumpNorm_add_le hn f t j z (o + w) hz (ho.add hw)).trans
      (add_le_add_right (aux_mainTwisted_jumpNorm_add_le hn f t j o w ho hw) _)
  have hsumdelta : ∑' q : ℕ, aux_mainTwisted_jumpNorm f t j (aux_mainTwisted_delta b q) ≤
      (∑' q : ℕ, aux_mainTwisted_jumpNorm f t j
          (windowBasedBumpFunctions.phiZero b ((q + 1 : ℕ) : ℤ))) +
        ((∑' q : ℕ, aux_mainTwisted_jumpNorm f t j
            (windowBasedBumpFunctions.phiOne b (-((q + 1 : ℕ) : ℤ)))) +
          ∑' q : ℕ, aux_mainTwisted_jumpNorm f t j
            (windowBasedBumpFunctions.phiTwo b (-((q + 1 : ℕ) : ℤ)))) := by
    let z : ℕ → ℝ≥0∞ := fun q ↦ aux_mainTwisted_jumpNorm f t j
      (windowBasedBumpFunctions.phiZero b ((q + 1 : ℕ) : ℤ))
    let o : ℕ → ℝ≥0∞ := fun q ↦ aux_mainTwisted_jumpNorm f t j
      (windowBasedBumpFunctions.phiOne b (-((q + 1 : ℕ) : ℤ)))
    let w : ℕ → ℝ≥0∞ := fun q ↦ aux_mainTwisted_jumpNorm f t j
      (windowBasedBumpFunctions.phiTwo b (-((q + 1 : ℕ) : ℤ)))
    change (∑' q : ℕ, aux_mainTwisted_jumpNorm f t j (aux_mainTwisted_delta b q)) ≤
      (∑' q : ℕ, z q) + ((∑' q : ℕ, o q) + ∑' q : ℕ, w q)
    calc
      ∑' q : ℕ, aux_mainTwisted_jumpNorm f t j (aux_mainTwisted_delta b q) ≤
          ∑' q : ℕ, (z q + (o q + w q)) := by
        apply ENNReal.tsum_le_tsum
        intro q
        exact hdelta q
      _ = _ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_add]
  have hs0bound : aux_mainTwisted_jumpNorm f t j (b.smoothingPartialSum 0) ≤
      aux_mainTwisted_jumpNorm f t j (fun x ↦ b.phi0 x) +
        (aux_mainTwisted_jumpNorm f t j (windowBasedBumpFunctions.phiZero b (-2)) +
          (aux_mainTwisted_jumpNorm f t j (windowBasedBumpFunctions.phiZero b (-1)) +
            aux_mainTwisted_jumpNorm f t j (windowBasedBumpFunctions.phiZero b 0))) := by
    rw [aux_mainTwisted_s0_expand]
    let p : ℝ → ℝ := fun x ↦ b.phi0 x
    let z2 : ℝ → ℝ := windowBasedBumpFunctions.phiZero b (-2)
    let z1 : ℝ → ℝ := windowBasedBumpFunctions.phiZero b (-1)
    let z0 : ℝ → ℝ := windowBasedBumpFunctions.phiZero b 0
    have hp : MemLp p 2 volume := by
      dsimp [p]
      exact hphi0
    have hz2 : MemLp z2 2 volume := by
      dsimp [z2]
      exact hzero _
    have hz1 : MemLp z1 2 volume := by
      dsimp [z1]
      exact hzero _
    have hz0 : MemLp z0 2 volume := by
      dsimp [z0]
      exact hzero _
    change aux_mainTwisted_jumpNorm f t j (p + (z2 + (z1 + z0))) ≤
      aux_mainTwisted_jumpNorm f t j p +
        (aux_mainTwisted_jumpNorm f t j z2 +
          (aux_mainTwisted_jumpNorm f t j z1 + aux_mainTwisted_jumpNorm f t j z0))
    exact (aux_mainTwisted_jumpNorm_add_le hn f t j p (z2 + (z1 + z0)) hp
      (hz2.add (hz1.add hz0))).trans
      (add_le_add_right
        ((aux_mainTwisted_jumpNorm_add_le hn f t j z2 (z1 + z0) hz2 (hz1.add hz0)).trans
          (add_le_add_right
            (aux_mainTwisted_jumpNorm_add_le hn f t j z1 z0 hz1 hz0) _)) _)
  have hsplit : aux_mainTwisted_jumpNorm f t j
      (aux_indicator (Set.Icc (0 : ℝ) 1)) ≤
      aux_mainTwisted_jumpNorm f t j (b.smoothingPartialSum 0) +
        aux_mainTwisted_jumpNorm f t j
          (aux_indicator (Set.Icc (0 : ℝ) 1) - b.smoothingPartialSum 0) := by
    calc
      aux_mainTwisted_jumpNorm f t j (aux_indicator (Set.Icc (0 : ℝ) 1)) =
          aux_mainTwisted_jumpNorm f t j (b.smoothingPartialSum 0 +
            (aux_indicator (Set.Icc (0 : ℝ) 1) - b.smoothingPartialSum 0)) := by
        congr 1
        funext x
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      _ ≤ _ := aux_mainTwisted_jumpNorm_add_le hn f t j _ _ hs0mem hresmem
  calc
    aux_mainTwisted_jumpNorm f t j (aux_indicator (Set.Icc (0 : ℝ) 1)) ≤
        aux_mainTwisted_jumpNorm f t j (b.smoothingPartialSum 0) +
          aux_mainTwisted_jumpNorm f t j
            (aux_indicator (Set.Icc (0 : ℝ) 1) - b.smoothingPartialSum 0) := hsplit
    _ ≤ (aux_mainTwisted_jumpNorm f t j (fun x ↦ b.phi0 x) +
          (aux_mainTwisted_jumpNorm f t j (windowBasedBumpFunctions.phiZero b (-2)) +
            (aux_mainTwisted_jumpNorm f t j (windowBasedBumpFunctions.phiZero b (-1)) +
              aux_mainTwisted_jumpNorm f t j (windowBasedBumpFunctions.phiZero b 0)))) +
          ∑' q : ℕ, aux_mainTwisted_jumpNorm f t j (aux_mainTwisted_delta b q) :=
      add_le_add hs0bound hresidual
    _ ≤ (aux_mainTwisted_jumpNorm f t j (fun x ↦ b.phi0 x) +
          (aux_mainTwisted_jumpNorm f t j (windowBasedBumpFunctions.phiZero b (-2)) +
            (aux_mainTwisted_jumpNorm f t j (windowBasedBumpFunctions.phiZero b (-1)) +
              aux_mainTwisted_jumpNorm f t j (windowBasedBumpFunctions.phiZero b 0)))) +
          ((∑' q : ℕ, aux_mainTwisted_jumpNorm f t j
              (windowBasedBumpFunctions.phiZero b ((q + 1 : ℕ) : ℤ))) +
            ((∑' q : ℕ, aux_mainTwisted_jumpNorm f t j
                (windowBasedBumpFunctions.phiOne b (-((q + 1 : ℕ) : ℤ)))) +
              ∑' q : ℕ, aux_mainTwisted_jumpNorm f t j
                (windowBasedBumpFunctions.phiTwo b (-((q + 1 : ℕ) : ℤ))))) :=
      add_le_add_right hsumdelta _
    _ = _ := by ac_rfl
end Auto
