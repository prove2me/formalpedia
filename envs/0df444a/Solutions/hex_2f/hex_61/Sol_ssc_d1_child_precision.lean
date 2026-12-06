-- Prove2me | solution 1 for ssc_d1_child_precision
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:21.058341+00:00
-- url     : https://prove2.me/submissions/5883122c-ee23-41fd-a73a-3cb9fe164e85

import Definitions.hex_3a.hex_a0.Def_SscPrecisionPath
import Theorems.hex_b8.hex_4d.Thm_ssc_d1_active_parameters
import Theorems.hex_98.hex_ed.Thm_ssc_d1_precision_path
import Theorems.hex_6a.hex_e4.Thm_ssc_d1_precision_amplification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


theorem solution (C : ℕ) (hC : 0<C) :
    ∃ L₀ : ℕ, ∀ (s L seed d : ℕ) (M : ℕ → ℕ) (t : ∀ j, Ssc.D1.Grid (Ssc.D1.packetLogSize L j)),
      L₀≤L → L^2≤s → seed≤C*s →
      (∀ j≤d, Ssc.D1.leafThreshold s L<M j ∧ M j*8^j≤C*s) →
      Ssc.D1.gridLevel (t d)<Ssc.D1.phaseWidth L d →
      Ssc.D1.phaseWidth L d * Ssc.D1.pathPrecision L seed M t (d+1) ≤
        41*M d*2^(Ssc.D1.packetLogSize L d-Ssc.D1.gridLevel (t d)) := by
  obtain ⟨L₁,amplify⟩ := ssc_d1_precision_amplification C
  let L₂ := (2*Ssc.D1.taperDenominator)^30*C^10
  refine ⟨max L₁ L₂,?_⟩
  intro s L seed d M t large square start path enabled
  let X := L+1
  let u := Ssc.D1.phaseWidth L d
  let a := Ssc.D1.packetLogSize L d
  let i := Ssc.D1.gridLevel (t d)
  let m := M d
  let D := 2^(a-i)
  let prev := Ssc.D1.previousPacketLog L d
  let P := Ssc.D1.pathPrecision L seed M t d
  have large₂ := (le_max_right L₁ L₂).trans large
  have Lpos : 0<L := lt_of_lt_of_le (by dsimp [L₂]; positivity) large₂
  have x1 : 1≤X := by dsimp [X]; omega
  have cap : 4*(L/Ssc.D1.taperDenominator)≤L := by
    calc
      _ ≤ Ssc.D1.taperDenominator*(L/Ssc.D1.taperDenominator) :=
        Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self ..
  have facts (j : ℕ) (hj : j≤d) := ssc_d1_active_parameters s L (M j) C j hC large₂ (path j hj).1 (path j hj).2
  obtain ⟨depth,up,fifth,logcap⟩ := facts d le_rfl
  have pbound : P≤C*s*(1+40*d*X)*2^prev := by
    apply ssc_d1_precision_path _ _ _ _ _ _ start
    intro j hj
    have hi := facts j hj.le
    exact ⟨(Nat.le_mul_of_pos_right _ (by positivity : 0<8^j)).trans (path j hj.le).2,
      hi.2.1,hi.2.2.2.trans cap⟩
  have short : s≤m*L := by
    have b := (ceilDiv_le_iff_le_mul (Nat.sqrt_pos.mpr Lpos)).mp (path d le_rfl).1.le
    calc
      _ ≤ L.sqrt*m := b
      _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left m (Nat.sqrt_le_self L)
  have Lm : L≤m := by
    apply Nat.le_of_mul_le_mul_left _ Lpos
    calc L*L = L^2 := by ring
         _ ≤ s := square
         _ ≤ L*m := by simpa [Nat.mul_comm] using short
  have uL : u≤L := Nat.div_le_self ..
  have um := uL.trans Lm
  have ux : u≤X := uL.trans (by dsimp [X];omega)
  have ax : a+1≤X := Nat.succ_le_succ (logcap.trans cap)
  have dx : d≤(C+1)*X := by
    calc
      d ≤ 2^d := (show d < 2^d from Nat.lt_two_pow_self).le
      _ ≤ 8^d := Nat.pow_le_pow_left (by decide) _
      _ ≤ C*L.sqrt := depth
      _ ≤ _ := by gcongr <;> first | omega | exact (Nat.sqrt_le_self L).trans (by dsimp [X];omega)
  have big : 1024*(C+1)^2*X^4 ≤ 2^u := amplify L u ((le_max_left ..).trans large) fifth
  have pastExponent : prev+u≤a-i := by
    have step : a=prev+2*u := by
      dsimp [a,prev,u,Ssc.D1.previousPacketLog,Ssc.D1.packetLogSize]
      rw [Finset.sum_range_succ]; ring
    change i<u at enabled
    omega
  have stagger : 2^prev*2^u≤D := by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) pastExponent
  have A1 : 1≤(C+1)*X^2 := Nat.succ_le_of_lt (by positivity : 0<(C+1)*X^2)
  have depthFactor : 1+40*d*X≤41*(C+1)*X^2 := by nlinarith only [Nat.mul_le_mul_right X dx,A1]
  have core : (C*s)*(1+40*d*X)*u ≤ m*2^u := by
    have sb : s≤m*X := short.trans (Nat.mul_le_mul_left _ (by dsimp [X];omega))
    calc
      _ ≤ ((C+1)*(m*X))*(41*(C+1)*X^2)*X := by gcongr; omega
      _ = m*(41*(C+1)^2*X^4) := by ring
      _ ≤ m*(1024*(C+1)^2*X^4) := by gcongr; decide
      _ ≤ _ := Nat.mul_le_mul_left _ big
  have inherited : u*P≤m*D := by
    calc
      _ ≤ u*(C*s*(1+40*d*X)*2^prev) := Nat.mul_le_mul_left _ pbound
      _ = 2^prev*((C*s)*(1+40*d*X)*u) := by ring
      _ ≤ 2^prev*(m*2^u) := Nat.mul_le_mul_left _ core
      _ = m*(2^prev*2^u) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ stagger
  have scale : u*(a+1)≤D := by
    calc
      _ ≤ X*X := Nat.mul_le_mul ux ax
      _ = X^2 := by ring
      _ ≤ X^4 := Nat.pow_le_pow_right x1 (by decide)
      _ ≤ 1024*(C+1)^2*X^4 := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 2^u := big
      _ ≤ D := Nat.pow_le_pow_right (by decide) (by omega : u≤a-i)
  have hu : (3*m+u-1)/u*u ≤ 4*m := by
    have b := Nat.div_mul_le_self (3*m+u-1) u
    omega
  change u*(P+8*((3*m+u-1)/u)*D+8*m*(a+1))≤41*m*D
  calc
    _ = u*P+8*((3*m+u-1)/u*u)*D+8*m*(u*(a+1)) := by ring
    _ ≤ m*D+8*(4*m)*D+8*m*D := by gcongr
    _ = _ := by ring
