-- Prove2me | Definitions.hex_42.hex_6c.Def_EulerChunk3641_015eau
-- name    : EulerChunk3641_015eau
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:02:48.05068+00:00
-- url     : https://prove2.me/theorems/426ccafe-350b-5eca-969a-5ce4dc3ff1f6
-- title:
--   EulerChunk3641_015eau
-- statement:
--   EulerChunk3641_015eau is a chunk in the Euler development, the 015ea successor importing only the published Def_EulerChunk3641_015dbu module. It develops the spare factor estimates on the actual raw-field witnesses used by the packet recursion.

import Definitions.hex_45.hex_0a.Def_EulerChunk3641_015dbu
section EulerChunkUnit

/-! One spare factorial shift pays all finite grade sums without changing the external radius. -/

namespace EulerGevrey

theorem finite_cost_absorbed (C R : ℝ) (hC : 0 ≤ C) (hCR : C ≤ R)
    (m d n : ℕ) (hd : 0 < d) (hm : m ≤ d^2) :
    (C*(m : ℝ))*majorant R (d-1) n ≤ majorant R d n := by
  have hR : 0 ≤ R := hC.trans hCR
  have hdn : d^2 ≤ (n+d)^2 := Nat.pow_le_pow_left (by omega : d ≤ n+d) 2
  have hmn : (m : ℝ) ≤ ((n+d : ℕ) : ℝ)^2 := by exact_mod_cast hm.trans hdn
  have hcost : C*(m : ℝ) ≤ R*((n+d : ℕ) : ℝ)^2 :=
    (mul_le_mul_of_nonneg_left hmn hC).trans (mul_le_mul_of_nonneg_right hCR (sq_nonneg _))
  have h := mul_le_mul_of_nonneg_right hcost (majorant_nonneg R hR (d-1) n)
  have he := majorant_succ_identity R (d-1) n
  rw [show d-1+1=d by omega,show n+(d-1)+1=n+d by omega] at he
  exact h.trans_eq he.symm

end EulerGevrey

namespace EulerPacketCylinderField.Field

open Set Finset EulerGevrey EulerPacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)]

theorem wordBound_finset_absorb {ι : Type*} (s : Finset ι) (f : ι → VectorField)
    (G : ∀ i, Field P T (f i)) (q : ℕ) (R C : ℝ) (d : ℕ) (shift : ι → ℕ)
    (hR : 1 ≤ R) (hC : 0 ≤ C) (hCR : C ≤ R) (hd : 0 < d)
    (hcount : s.card ≤ d^2) (hshift : ∀ i ∈ s, shift i < d)
    (hG : ∀ i ∈ s, (G i).WordBound q R C (shift i)) :
    (Field.finsetSum s f G).WordBound q R 1 d := by
  have hs := wordBound_finsetSum s f G (fun _ => C)
    (fun i hi => (hG i hi).mono_shift hR hC (by have := hshift i hi; omega : shift i ≤ d-1))
  intro n
  have hn := hs n
  simp only [sum_const,nsmul_eq_mul] at hn
  rw [mul_comm (s.card : ℝ) C] at hn
  have hc := finite_cost_absorbed C R hC hCR s.card d n hd hcount
  simpa only [one_mul] using hn.trans hc

end EulerPacketCylinderField.Field

namespace EulerPacketShiftArithmetic

/-- Even a padded quadratic family of grade terms is paid by the source's spare shift. -/
theorem padded_grade_count (p : ℕ) (hp : 2 ≤ p) :
    100*(p+2)^2 ≤ (meanForceShift p)^2 ∧ 100*(p+2)^2 ≤ (highForceShift p)^2 := by
  obtain ⟨hm,hh⟩ := force_shift_dominates_grade p hp
  have hpoly : 100*(p+2)^2 ≤ (25*p)^2 := by nlinarith
  exact ⟨hpoly.trans (Nat.pow_le_pow_left hm 2),hpoly.trans (Nat.pow_le_pow_left hh 2)⟩

end EulerPacketShiftArithmetic
end EulerChunkUnit

section EulerChunkUnit

/-! Comparison of the actual time profiles and absorption of a finite family at a fixed radius. -/

noncomputable section

namespace EulerPacketCylinderField

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerPacketProfileRecursion EulerContinuousTimeWeight EulerGevrey
open scoped ContDiff

def profileRatio {K : Type*} [TopologicalSpace K]
    (g b : C(K,ℝ)) (hb : ∀ t, 0 < b t) : C(K,ℝ) :=
  ⟨fun t => g t/b t,g.continuous.div b.continuous (fun t => (hb t).ne')⟩

@[simp] theorem profileRatio_apply {K : Type*} [TopologicalSpace K]
    (g b : C(K,ℝ)) (hb : ∀ t, 0 < b t) (t : K) : profileRatio g b hb t = g t/b t := rfl

theorem profileRatio_abs_le {K : Type*} [TopologicalSpace K]
    (g b : C(K,ℝ)) (hg : ∀ t, 0 ≤ g t) (hb : ∀ t, 0 < b t)
    (C : ℝ) (hC : ∀ t, g t ≤ C*b t) (t : K) : |profileRatio g b hb t| ≤ C := by
  rw [profileRatio_apply,abs_of_nonneg (div_nonneg (hg t) (hb t).le)]
  exact (div_le_iff₀ (hb t)).mpr (hC t)

namespace Field

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} (G : Field P T raw)
  (hT : 0 ≤ T) (g b : C(Icc (0 : ℝ) T,ℝ))
  (hg : ∀ t, 0 < g t) (hb : ∀ t, 0 < b t)

theorem normalized_changeProfile_path : (G.normalized hT b hb).path =
    ((G.normalized hT g hg).weighted hT (profileRatio g b hb)).path := by
  apply path_eq_of_raw_eq
  intro t x θ
  change profileRatio g b hb (projIcc 0 T hT t) •
      ((g (projIcc 0 T hT t))⁻¹ • raw (t,(x,θ))) =
        (b (projIcc 0 T hT t))⁻¹ • raw (t,(x,θ))
  rw [projIcc_of_mem hT t.property]
  simp only [profileRatio_apply,smul_smul]
  congr 1
  field_simp [(hg t).ne',(hb t).ne']

variable {G g hg}

theorem WordBound.changeProfile {q d : ℕ} {R A : ℝ}
    (hG : (G.normalized hT g hg).WordBound q R A d)
    (C : ℝ) (hC : 0 ≤ C) (hgb : ∀ t, g t ≤ C*b t) :
    (G.normalized hT b hb).WordBound q R (C*A) d := by
  have hw := hG.weighted hT (profileRatio g b hb) C hC
    (profileRatio_abs_le g b (fun t => (hg t).le) hb C hgb)
  exact hw.of_path_eq _ (G.normalized_changeProfile_path hT g b hg hb)

theorem WordBound.enlargeProfile {q d : ℕ} {R A : ℝ}
    (hG : (G.normalized hT g hg).WordBound q R A d) (hgb : ∀ t, g t ≤ b t) :
    (G.normalized hT b hb).WordBound q R A d := by
  have hh := hG.changeProfile hT b hb 1 zero_le_one (by simpa only [one_mul] using hgb)
  simpa only [one_mul] using hh

theorem wordBound_normalized_finset_absorb {ι : Type*} (s : Finset ι)
    (f : ι → VectorField) (W : ∀ i, Field P T (f i))
    (q : ℕ) (R C : ℝ) (d : ℕ) (shift : ι → ℕ)
    (hR : 1 ≤ R) (hC : 0 ≤ C) (hCR : C ≤ R) (hd : 0 < d)
    (hcount : s.card ≤ d^2) (hshift : ∀ i ∈ s, shift i < d)
    (hW : ∀ i ∈ s, ((W i).normalized hT b hb).WordBound q R C (shift i)) :
    ((Field.finsetSum s f W).normalized hT b hb).WordBound q R 1 d := by
  have hh := wordBound_finset_absorb s _ (fun i => (W i).normalized hT b hb)
    q R C d shift hR hC hCR hd hcount hshift hW
  exact hh.of_path_eq _ (normalized_finsetSum_path hT b hb s f W)

end Field
end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual continuous time weights for the high and mean packet grades. -/

noncomputable section

namespace EulerPacketTimeProfile

open Set EulerPacketCylinderField

variable (K : Type*) [TopologicalSpace K]

structure Scales where
  growth : C(K,ℝ)
  growth_pos : ∀ t, 0 < growth t
  H0 : ℝ
  H0_one_le : 1 ≤ H0
  growth_le : ∀ t, growth t ≤ H0

namespace Scales

variable {K}

/-- Compactness supplies the single grade-independent upper scale. -/
def ofGrowth [CompactSpace K] (g : C(K,ℝ)) (hg : ∀ t, 0 < g t) : Scales K where
  growth := g
  growth_pos := hg
  H0 := max 1 ‖g‖
  H0_one_le := le_max_left _ _
  growth_le t := (le_trans (le_abs_self (g t))
    (by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm t)).trans (le_max_right _ _)

variable (S : Scales K)

def mean (p : ℕ) : C(K,ℝ) := ContinuousMap.const K (meanScale S.H0 p)
def high (p : ℕ) : C(K,ℝ) := S.growth*S.mean p

@[simp] theorem mean_apply (p : ℕ) (t : K) : S.mean p t = meanScale S.H0 p := rfl
@[simp] theorem high_apply (p : ℕ) (t : K) : S.high p t = highScale (S.growth t) S.H0 p := rfl

theorem H0_pos : 0 < S.H0 := zero_lt_one.trans_le S.H0_one_le
theorem mean_pos (p : ℕ) (t : K) : 0 < S.mean p t := meanScale_pos S.H0 S.H0_pos p
theorem high_pos (p : ℕ) (t : K) : 0 < S.high p t :=
  highScale_pos (S.growth t) S.H0 (S.growth_pos t) S.H0_pos p

theorem mean_mono {i j : ℕ} (hij : i ≤ j) (t : K) : S.mean i t ≤ S.mean j t :=
  meanScale_mono S.H0 S.H0_one_le hij

theorem high_mono {i j : ℕ} (hij : i ≤ j) (t : K) : S.high i t ≤ S.high j t :=
  highScale_mono (S.growth t) S.H0 (S.growth_pos t).le S.H0_one_le hij

@[simp] theorem high_one (t : K) : S.high 1 t = S.growth t := by
  simp only [high_apply,highScale,meanScale,show 2*1-2=0 by omega,pow_zero,mul_one]

theorem slow_mean_mean_bound (i j p : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) (t : K) :
    S.mean i t*S.mean j t ≤ S.mean p t := slow_mean_mean S.H0 S.H0_one_le i j p hi hj hp

theorem slow_high_high_mean_bound (i j p : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) (t : K) :
    S.high i t*S.high j t ≤ S.mean p t :=
  slow_high_high_mean (S.growth t) S.H0 (S.growth_pos t).le (S.growth_le t) S.H0_one_le i j p hi hj hp

theorem slow_high_high_high_bound (i j p : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) (t : K) :
    S.high i t*S.high j t ≤ S.high p t :=
  slow_high_high_high (S.growth t) S.H0 (S.growth_pos t).le (S.growth_le t) S.H0_one_le i j p hi hj hp

theorem slow_mean_high_mean_bound (i j p : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) (t : K) :
    S.mean i t*S.high j t ≤ S.mean p t :=
  slow_mean_high_mean (S.growth t) S.H0 (S.growth_pos t).le (S.growth_le t) S.H0_one_le i j p hi hj hp

theorem slow_mean_high_high_bound (i j p : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) (t : K) :
    S.mean i t*S.high j t ≤ S.high p t :=
  slow_mean_high_high (S.growth t) S.H0 (S.growth_pos t).le S.H0_one_le i j p hi hj hp

theorem fast_mean_high_bound (i j p : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p+1) (t : K) :
    S.mean i t*S.high j t = S.high p t :=
  fast_mean_high (S.growth t) S.H0 i j p hi hj hp

theorem fast_corrector_high_mean_bound (i j p : ℕ) (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hp : i+j=p+1) (t : K) : S.high (i-1) t*S.high j t ≤ S.mean p t :=
  fast_corrector_high_mean (S.growth t) S.H0 (S.growth_pos t).le (S.growth_le t)
    S.H0_one_le i j p hi hj hp

theorem fast_corrector_high_high_bound (i j p : ℕ) (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hp : i+j=p+1) (t : K) : S.high (i-1) t*S.high j t ≤ S.high p t :=
  fast_corrector_high_high (S.growth t) S.H0 (S.growth_pos t).le (S.growth_le t)
    S.H0_one_le i j p hi hj hp

theorem fast_corrector_corrector_mean_bound (i j p : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j)
    (hp : i+j=p+1) (t : K) : S.high (i-1) t*S.high (j-1) t ≤ S.mean p t :=
  fast_corrector_corrector_mean (S.growth t) S.H0 (S.growth_pos t).le (S.growth_le t)
    S.H0_one_le i j p hi hj hp

theorem fast_corrector_corrector_high_bound (i j p : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j)
    (hp : i+j=p+1) (t : K) : S.high (i-1) t*S.high (j-1) t ≤ S.high p t :=
  fast_corrector_corrector_high (S.growth t) S.H0 (S.growth_pos t).le (S.growth_le t)
    S.H0_one_le i j p hi hj hp

theorem previous_linear_mean_bound (p : ℕ) (hp : 2 ≤ p) (t : K) : S.high (p-1) t ≤ S.mean p t :=
  previous_linear_mean (S.growth t) S.H0 (S.growth_pos t).le (S.growth_le t) S.H0_one_le p hp

end Scales
end EulerPacketTimeProfile
end
end EulerChunkUnit

section EulerChunkUnit

/-! Uniform shifts and actual time profiles for the three known pieces of every grade. -/

noncomputable section

namespace EulerPacketCylinderField.KnownPiece

open EulerPacketTimeProfile EulerPacketShiftArithmetic

def shift (k : KnownPiece) (i : ℕ) : ℕ :=
  match k with
  | .high => highShift i
  | .mean => meanShift i
  | .corrector => highShift (i-1)

variable {K : Type*} [TopologicalSpace K]

def profile (k : KnownPiece) (S : Scales K) (i : ℕ) : C(K,ℝ) :=
  match k with
  | .high => S.high i
  | .mean => S.mean i
  | .corrector => S.high (i-1)

def envelope (k : KnownPiece) (S : Scales K) (i : ℕ) : C(K,ℝ) :=
  match k with
  | .high | .corrector => S.high i
  | .mean => S.mean i

theorem profile_pos (k : KnownPiece) (S : Scales K) (i : ℕ) (t : K) :
    0 < k.profile S i t := by
  cases k <;> first | exact S.high_pos _ _ | exact S.mean_pos _ _

theorem envelope_pos (k : KnownPiece) (S : Scales K) (i : ℕ) (t : K) :
    0 < k.envelope S i t := by
  cases k <;> first | exact S.high_pos _ _ | exact S.mean_pos _ _

theorem profile_le_envelope (k : KnownPiece) (S : Scales K) (i : ℕ) (t : K) :
    k.profile S i t ≤ k.envelope S i t := by
  cases k
  · exact le_rfl
  · exact le_rfl
  · exact S.high_mono (Nat.sub_le i 1) t

theorem profile_le_high (k : KnownPiece) (S : Scales K) (i : ℕ) (hk : k ≠ .mean) (t : K) :
    k.profile S i t ≤ S.high i t := by
  cases k
  · exact le_rfl
  · exact (hk rfl).elim
  · exact S.high_mono (Nat.sub_le i 1) t

theorem active_one_le (k : KnownPiece) (p i : ℕ) (hi : k.active p i) : 1 ≤ i := by
  cases k <;> simp only [active] at hi <;> omega

theorem shift_le_high (k : KnownPiece) (i : ℕ) : k.shift i ≤ highShift i := by
  cases k <;> dsimp only [shift,highShift,meanShift] <;> omega

theorem slow_shift_room (k l : KnownPiece) (i j p : ℕ)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i+j=p) :
    k.shift i+l.shift j+1 < meanForceShift p := by
  have hk := k.shift_le_high i
  have hl := l.shift_le_high j
  have hs := slow_high_high_room i j p hi hj hij
  omega

theorem slow_shift_room_high (k l : KnownPiece) (i j p : ℕ)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i+j=p) :
    k.shift i+l.shift j+1 < highForceShift p :=
  lt_of_lt_of_le (slow_shift_room k l i j p hi hj hij) (mean_force_le_high_force p)

theorem fast_mean_shift_room (l : KnownPiece) (i j p : ℕ)
    (hi : 2 ≤ i) (hj : 1 ≤ j) (hij : i+j=p+1) :
    KnownPiece.mean.shift i+l.shift j+1 < highForceShift p := by
  have hl := l.shift_le_high j
  have hs := fast_mean_high_room i j p hi hj hij
  change meanShift i+_+1 < _
  omega

theorem fast_corrector_shift_room (l : KnownPiece) (i j p : ℕ)
    (hi : 2 ≤ i) (hj : 1 ≤ j) (hij : i+j=p+1) :
    KnownPiece.corrector.shift i+l.shift j+1 < meanForceShift p := by
  have hl := l.shift_le_high j
  have hs := fast_corrector_high_room i j p hi hj hij
  change highShift (i-1)+_+1 < _
  omega

private theorem envelope_slow_mean (k l : KnownPiece) (S : Scales K) (i j p : ℕ)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i+j=p) (t : K) :
    k.envelope S i t*l.envelope S j t ≤ S.mean p t := by
  cases k <;> cases l <;> dsimp only [envelope]
  all_goals first
    | exact S.slow_high_high_mean_bound i j p hi hj hij t
    | exact S.slow_mean_high_mean_bound i j p hi hj hij t
    | exact S.slow_mean_mean_bound i j p hi hj hij t
    | simpa only [mul_comm] using S.slow_mean_high_mean_bound j i p hj hi (by omega) t

private theorem envelope_slow_high (k l : KnownPiece) (S : Scales K) (i j p : ℕ)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i+j=p)
    (hhigh : ¬ (k = .mean ∧ l = .mean)) (t : K) :
    k.envelope S i t*l.envelope S j t ≤ S.high p t := by
  cases k <;> cases l <;> dsimp only [envelope]
  all_goals first
    | exact S.slow_high_high_high_bound i j p hi hj hij t
    | exact S.slow_mean_high_high_bound i j p hi hj hij t
    | simpa only [mul_comm] using S.slow_mean_high_high_bound j i p hj hi (by omega) t
    | exact (hhigh ⟨rfl,rfl⟩).elim

theorem slow_profile_mean (k l : KnownPiece) (S : Scales K) (i j p : ℕ)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i+j=p) (t : K) :
    k.profile S i t*l.profile S j t ≤ S.mean p t :=
  (mul_le_mul (k.profile_le_envelope S i t) (l.profile_le_envelope S j t)
    (l.profile_pos S j t).le (k.envelope_pos S i t).le).trans
      (envelope_slow_mean k l S i j p hi hj hij t)

theorem slow_profile_high (k l : KnownPiece) (S : Scales K) (i j p : ℕ)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i+j=p)
    (hhigh : ¬ (k = .mean ∧ l = .mean)) (t : K) :
    k.profile S i t*l.profile S j t ≤ S.high p t :=
  (mul_le_mul (k.profile_le_envelope S i t) (l.profile_le_envelope S j t)
    (l.profile_pos S j t).le (k.envelope_pos S i t).le).trans
      (envelope_slow_high k l S i j p hi hj hij hhigh t)

theorem fast_mean_profile_high (l : KnownPiece) (S : Scales K) (i j p : ℕ)
    (hl : l ≠ .mean) (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i+j=p+1) (t : K) :
    KnownPiece.mean.profile S i t*l.profile S j t ≤ S.high p t :=
  (mul_le_mul_of_nonneg_left (l.profile_le_high S j hl t) (S.mean_pos i t).le).trans_eq
    (S.fast_mean_high_bound i j p hi hj hij t)

theorem fast_corrector_profile_mean (l : KnownPiece) (S : Scales K) (i j p : ℕ)
    (hl : l ≠ .mean) (hi : 2 ≤ i) (hj : 1 ≤ j) (hij : i+j=p+1) (t : K) :
    KnownPiece.corrector.profile S i t*l.profile S j t ≤ S.mean p t :=
  (mul_le_mul_of_nonneg_left (l.profile_le_high S j hl t) (S.high_pos (i-1) t).le).trans
    (S.fast_corrector_high_mean_bound i j p hi hj hij t)

theorem fast_corrector_profile_high (l : KnownPiece) (S : Scales K) (i j p : ℕ)
    (hl : l ≠ .mean) (hi : 2 ≤ i) (hj : 1 ≤ j) (hij : i+j=p+1) (t : K) :
    KnownPiece.corrector.profile S i t*l.profile S j t ≤ S.high p t :=
  (mul_le_mul_of_nonneg_left (l.profile_le_high S j hl t) (S.high_pos (i-1) t).le).trans
    (S.fast_corrector_high_high_bound i j p hi hj hij t)

end EulerPacketCylinderField.KnownPiece
end
end EulerChunkUnit

section EulerChunkUnit

/-! Bounds for literal high projection and for the zero fields in masked grade families. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set EulerSmoothLimit EulerLiftedGradientSpace EulerPacketProfileRecursion
  EulerCylinderAngleAverage

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField}

@[simp] theorem highPart_path (G : Field P T raw) :
    G.highPart.path = G.path-pathAverage P G.path := by
  change G.path + -(pathAverage P G.path) = G.path-pathAverage P G.path
  rw [sub_eq_add_neg]

theorem wordBound_of_zero (G : Field P T raw)
    (hz : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t,(x,θ)) = 0)
    (q : ℕ) (R : ℝ) (d : ℕ) : G.WordBound q R 0 d := by
  have hp : G.path = (Field.zero P T).path :=
    G.path_eq_of_raw_eq (Field.zero P T) (fun t x θ => (hz t x θ).symm)
  exact (wordBound_zero P T q R d).of_path_eq G hp

theorem wordBound_normalized_of_zero (G : Field P T raw)
    (hz : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t,(x,θ)) = 0)
    (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
    (q : ℕ) (R : ℝ) (d : ℕ) : (G.normalized hT g hg).WordBound q R 0 d := by
  apply wordBound_of_zero
  intro t x θ
  change (g (projIcc 0 T hT t))⁻¹ • raw (t,(x,θ)) = 0
  rw [hz t x θ,smul_zero]

variable {G : Field P T raw} {q d : ℕ} {R A : ℝ}

theorem WordBound.highPart (hG : G.WordBound q R A d) :
    G.highPart.WordBound q R (2*A) d := by
  have h := hG.sub hG.angleMean
  simpa only [Field.highPart,two_mul] using h

theorem WordBound.normalized_highPart (hT : 0 ≤ T)
    (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
    (hG : (G.normalized hT g hg).WordBound q R A d) :
    (G.highPart.normalized hT g hg).WordBound q R (2*A) d := by
  have h := hG.normalized_sub hT (hG.normalized_angleMean hT)
  simpa only [Field.highPart,two_mul] using h

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-! Quantitative bounds on the actual masked fields used in the known forcing. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
  EulerPacketTimeProfile EulerPacketShiftArithmetic

variable {P T : ℝ} [Fact (0 < P)] {p : ℕ} {a : ℕ → Profile}

structure PrefixBound (F : PrefixFields P T p a) (hT : 0 ≤ T)
    (S : Scales (Icc (0 : ℝ) T)) (R : ℝ) : Prop where
  high : ∀ i (hi : i < p), 1 ≤ i →
    ((F.high i hi).normalized hT (S.high i) (S.high_pos i)).WordBound 6 R 1 (highShift i)
  mean : ∀ i (hi : i < p), 2 ≤ i →
    ((F.mean i hi).normalized hT (S.mean i) (S.mean_pos i)).WordBound 6 R 1 (meanShift i)
  corrector : ∀ i (hi : i < p), 1 ≤ i →
    ((F.corrector i hi).normalized hT (S.high i) (S.high_pos i)).WordBound 6 R 1 (highShift i)

namespace PrefixBound

variable {F : PrefixFields P T p a} {hT : 0 ≤ T}
  {S : Scales (Icc (0 : ℝ) T)} {R : ℝ} (B : PrefixBound F hT S R)

include B

theorem piece (hR : 0 ≤ R) (k : KnownPiece) (i : ℕ) :
    ((F.piece k i).normalized hT (k.profile S i) (k.profile_pos S i)).WordBound 6 R 1 (k.shift i) := by
  by_cases hi : k.active p i
  · cases k with
    | high =>
      have hb := B.high i hi.2 hi.1
      apply hb.of_path_eq
      apply Field.path_eq_of_raw_eq
      intro t x θ
      change (S.high i (projIcc 0 T hT t))⁻¹ • (a i).high (t,(x,θ)) =
        (S.high i (projIcc 0 T hT t))⁻¹ • KnownPiece.high.raw p a i (t,(x,θ))
      simp only [KnownPiece.raw,hi,ite_true]
    | mean =>
      have hb := B.mean i hi.2 hi.1
      apply hb.of_path_eq
      apply Field.path_eq_of_raw_eq
      intro t x θ
      change (S.mean i (projIcc 0 T hT t))⁻¹ • (a i).mean (t,(x,θ)) =
        (S.mean i (projIcc 0 T hT t))⁻¹ • KnownPiece.mean.raw p a i (t,(x,θ))
      simp only [KnownPiece.raw,hi,ite_true]
    | corrector =>
      have hip : i-1 < p := by simp only [KnownPiece.active] at hi; omega
      have hi1 : 1 ≤ i-1 := by simp only [KnownPiece.active] at hi; omega
      have hb := B.corrector (i-1) hip hi1
      apply hb.of_path_eq
      apply Field.path_eq_of_raw_eq
      intro t x θ
      change (S.high (i-1) (projIcc 0 T hT t))⁻¹ • (a (i-1)).corrector (t,(x,θ)) =
        (S.high (i-1) (projIcc 0 T hT t))⁻¹ • KnownPiece.corrector.raw p a i (t,(x,θ))
      simp only [KnownPiece.raw,hi,ite_true]
  · have hz : ∀ (t : Icc (0 : ℝ) T) x θ, k.raw p a i (t,(x,θ)) = 0 := by
      intro t x θ
      simp only [KnownPiece.raw,hi,ite_false,Pi.zero_apply]
    exact (Field.wordBound_normalized_of_zero (F.piece k i) hz hT
      (k.profile S i) (k.profile_pos S i) 6 R (k.shift i)).mono_amplitude hR zero_le_one

theorem pieceJet (hR : 0 ≤ R) (O : Operators) (k : KnownPiece) (i : ℕ) :
    ((F.pieceJet O k i).field.normalized hT (k.profile S i) (k.profile_pos S i)).WordBound 6 R 1
      (k.shift i) := B.piece hR k i

end PrefixBound
end EulerPacketCylinderField
end
end EulerChunkUnit


