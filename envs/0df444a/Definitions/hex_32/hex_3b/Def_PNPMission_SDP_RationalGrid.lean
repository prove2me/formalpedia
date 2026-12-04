-- Prove2me | Definitions.hex_32.hex_3b.Def_PNPMission_SDP_RationalGrid
-- name    : PNPMission_SDP_RationalGrid
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:19:16.303419+00:00
-- url     : https://prove2.me/theorems/323b8d1b-92a4-50e8-9f4e-f0995e8f38c5
-- title:
--   SDP solver work: Rational Grid
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/RationalGrid.lean`).
--
--   Executable fixed-denominator rounding, including negative rationals.
--   The numerator/denominator and mission-encoding bounds are independent of
--   the input rational's representation size. This file is not a time bound.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/RationalGrid.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
Executable fixed-denominator rounding, including negative rationals.
The numerator/denominator and mission-encoding bounds are independent of
the input rational's representation size. This file is not a time bound.
-/
import Definitions.hex_3d.hex_9e.Def_PNPMission_SDP_SdpEncodingBounds
import Mathlib

namespace PNPMission.RationalGrid

def round (D : ℕ) (q : ℚ) : ℚ := mkRat (Int.floor (q*(D:ℚ))) D

def roundMatrix {n : ℕ} (D : ℕ) (G : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => round D (G i j)

theorem round_eq (D : ℕ) (q : ℚ) : round D q = (Int.floor (q*(D:ℚ)) : ℚ)/(D:ℚ) := by
  exact Rat.mkRat_eq_div _ _

theorem round_error (D : ℕ) (hD : 0<D) (q : ℚ) :
    0 ≤ q-round D q ∧ q-round D q < 1/(D:ℚ) := by
  have hp : (0:ℚ)<D := by exact_mod_cast hD
  have hl := Int.floor_le (q*(D:ℚ))
  have hh := Int.lt_floor_add_one (q*(D:ℚ))
  rw [round_eq]
  constructor
  · apply sub_nonneg.mpr
    exact (div_le_iff₀ hp).mpr hl
  · have he : q-(Int.floor (q*(D:ℚ)):ℚ)/(D:ℚ) =
        (q*(D:ℚ)-(Int.floor (q*(D:ℚ)):ℚ))/(D:ℚ) := by
      field_simp
    rw [he,div_lt_div_iff_of_pos_right hp]
    linarith

theorem round_abs_error (D : ℕ) (hD : 0<D) (q : ℚ) : |round D q-q| ≤ 1/(D:ℚ) := by
  obtain ⟨hl,hh⟩ := round_error D hD q
  rw [abs_sub_comm,abs_of_nonneg hl]
  exact hh.le

theorem roundMatrix_symmetric {n : ℕ} (D : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (hs : ∀ i j,G i j=G j i) : ∀ i j,roundMatrix D G i j=roundMatrix D G j i := by
  intro i j
  simp only [roundMatrix,hs i j]

theorem round_den_bound (D : ℕ) (hD : 0<D) (q : ℚ) : (round D q).den ≤ D := by
  unfold round
  rw [Rat.den_mkRat,if_neg (Nat.ne_of_gt hD)]
  exact Nat.div_le_self _ _

theorem round_num_le_floor (D : ℕ) (q : ℚ) :
    (round D q).num.natAbs ≤ (Int.floor (q*(D:ℚ))).natAbs := by
  unfold round
  rw [Rat.num_mkRat]
  split_ifs
  · simp
  · exact Int.natAbs_ediv_le_natAbs _ _

/-- The reduced rounded numerator is at most 2D+1 whenever |q|≤2. -/
theorem round_num_bound (D : ℕ) (_hD : 0<D) (q : ℚ) (hq : |q|≤2) :
    (round D q).num.natAbs ≤ 2*D+1 := by
  have hp : (0:ℚ)≤D := Nat.cast_nonneg _
  obtain ⟨hlo,hhi⟩ := abs_le.mp hq
  have hf := Int.floor_le (q*(D:ℚ))
  have hg := Int.lt_floor_add_one (q*(D:ℚ))
  have h1 := mul_le_mul_of_nonneg_right hlo hp
  have h2 := mul_le_mul_of_nonneg_right hhi hp
  have hab : |(Int.floor (q*(D:ℚ)) : ℚ)| ≤ ((2*D+1:ℕ):ℚ) := by
    rw [abs_le]
    push_cast
    constructor <;> linarith
  have hi : |Int.floor (q*(D:ℚ))| ≤ ((2*D+1:ℕ):ℤ) := by exact_mod_cast hab
  rw [← Int.natCast_natAbs] at hi
  have hz : (Int.floor (q*(D:ℚ))).natAbs ≤ 2*D+1 := by exact_mod_cast hi
  exact (round_num_le_floor D q).trans hz

/-- A constant-scale digit bound for the output grid used below. -/
theorem digits_grid_scale (a b : ℕ) (hb : b≤20000000*a+1) :
    (Nat.digits 2 b).length ≤ (Nat.digits 2 a).length+25 := by
  have hp : a<2^(Nat.digits 2 a).length :=
    (Nat.digits_length_le_iff (by norm_num : 1<2) a).mp le_rfl
  apply (Nat.digits_length_le_iff (by norm_num : 1<2) b).mpr
  rw [pow_add]
  norm_num
  have hpow : 0<2^(Nat.digits 2 a).length := pow_pos (by norm_num) _
  nlinarith

/-- Mission encoding length of one rounded entry on a linearly sized grid. -/
theorem round_bits (a D : ℕ) (hD : 0<D) (hDa : D≤9600000*a)
    (q : ℚ) (hq : |q|≤2) :
    (PNPMission.BHPZLink.ratBits (round D q)).length ≤ 4*(Nat.digits 2 a).length+103 := by
  have hn := round_num_bound D hD q hq
  have hd := round_den_bound D hD q
  have hn' : (round D q).num.natAbs ≤ 20000000*a+1 := by omega
  have hd' : (round D q).den ≤ 20000000*a+1 := by omega
  have bn := digits_grid_scale a _ hn'
  have bd := digits_grid_scale a _ hd'
  rw [PNPMission.BHPZLink.SdpRepair.ratBits_length]
  omega

end PNPMission.RationalGrid


