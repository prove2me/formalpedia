-- Prove2me | Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:20:03.972909+00:00
-- url     : https://prove2.me/theorems/32b871de-e9eb-4842-8f12-2d4739aac038
-- title:
--   Is Horizontal Twist
-- statement:
--   Definitions and structural lemmas for Is Horizontal Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsHorizontalTwist.lean

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Tw
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def Tb (ι : K → Type) : Option K → Type
  | none => Fin 2
  | some k => ι k
instance (o : Option K) : Fintype (Tb ι o) := by
  cases o <;> (unfold Tb; infer_instance)
def basePart₂ (u : (Σ o, Tb ι o) → ℂ) : (Σ k, ι k) → ℂ := fun q => u ⟨some q.1, q.2⟩
def oldIdx (p : Σ k, ι k) : Σ o, Tb ι o := ⟨some p.1, p.2⟩
def inc : MRing ι →+* MRing (Tb ι) :=
  (rename (oldIdx (ι := ι)) : MRing ι →ₐ[ℤ] MRing (Tb ι)).toRingHom
def xN : MRing (Tb ι) := X ⟨none, (0 : Fin 2)⟩
def yN : MRing (Tb ι) := X ⟨none, (1 : Fin 2)⟩
def quad (p : ℕ) : MRing (Tb ι) := xN ^ 2 + C (p : ℤ) * yN ^ 2
def twist (p : ℕ) (W : Ideal (MRing ι)) : Ideal (MRing (Tb ι)) :=
  W.map inc ⊔ Ideal.span {quad p}
def NoRoot (p : ℕ) (W : Ideal (MRing ι)) : Prop :=
  ∀ a b : MRing ι, a ^ 2 + C (p : ℤ) * b ^ 2 ∈ W → b ∈ W
def ret : MRing (Tb ι) →+* MRing ι :=
  (aeval (fun q : Σ o, Tb ι o => match q with
    | ⟨none, _⟩ => (0 : MRing ι)
    | ⟨some k, i⟩ => X ⟨k, i⟩) : MRing (Tb ι) →ₐ[ℤ] MRing ι).toRingHom
def glue (z : (Σ k, ι k) → ℂ) (v : Fin 2 → ℂ) : (Σ o, Tb ι o) → ℂ
  | ⟨none, j⟩ => v j
  | ⟨some k, i⟩ => z ⟨k, i⟩
def cRoot (p : ℕ) : ℂ := Complex.I * (Real.sqrt p : ℝ)
def vPlus (p : ℕ) : Fin 2 → ℂ := ![cRoot p, 1]
def vMinus (p : ℕ) : Fin 2 → ℂ := ![-cRoot p, 1]
def embL (v : Fin 2 → ℂ) :
    (((k : K) → ι k) → ℂ) →ₗ[ℂ] (((o : Option K) → Tb ι o) → ℂ) where
  toFun w := fun J => w (fun k => J (some k)) * v (J none)
  map_add' w w' := by funext J; exact add_mul _ _ _
  map_smul' c w := by funext J; exact mul_assoc _ _ _
def pj {e : ℕ} (v : Fin 2 → ℂ)
    (Ψ : (((o : Option K) → Tb ι o) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) :
    (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ) :=
  Ψ ∘ₗ embL v
def chi (p : ℕ) (u : (Σ o, Tb ι o) → ℂ) : ℝ :=
  1 / 2 + ((p : ℝ) + 1) / (2 * Real.sqrt p) *
    ((u ⟨none, (0 : Fin 2)⟩ * (starRingEnd ℂ) (u ⟨none, (1 : Fin 2)⟩)).im /
      (‖u ⟨none, (0 : Fin 2)⟩‖ ^ 2 + ‖u ⟨none, (1 : Fin 2)⟩‖ ^ 2))
theorem chi_smul (p : ℕ) (c : Option K → ℂ) (hc : c none ≠ 0) (u : (Σ o, Tb ι o) → ℂ) :
    chi p (fun q => c q.1 * u q) = chi p u := by
  have hn : (0 : ℝ) < ‖c none‖ ^ 2 := by positivity
  have hm : (c none * u ⟨none, (0 : Fin 2)⟩ * (starRingEnd ℂ) (c none * u ⟨none, (1 : Fin 2)⟩)).im =
      ‖c none‖ ^ 2 * (u ⟨none, (0 : Fin 2)⟩ * (starRingEnd ℂ) (u ⟨none, (1 : Fin 2)⟩)).im := by
    have : c none * u ⟨none, (0 : Fin 2)⟩ * (starRingEnd ℂ) (c none * u ⟨none, (1 : Fin 2)⟩) =
        ((‖c none‖ ^ 2 : ℝ) : ℂ) * (u ⟨none, (0 : Fin 2)⟩ * (starRingEnd ℂ) (u ⟨none, (1 : Fin 2)⟩)) := by
      rw [map_mul, Complex.ofReal_pow, ← Complex.mul_conj']
      ring
    rw [this, Complex.im_ofReal_mul]
  simp only [chi, norm_mul, mul_pow, hm, ← mul_add]
  rw [mul_div_mul_left _ _ hn.ne']
theorem oldPart_ne {u : (Σ o, Tb ι o) → ℂ} (hu : ∀ o, ∃ i, u ⟨o, i⟩ ≠ 0) (k : K) :
    ∃ i, basePart₂ u ⟨k, i⟩ ≠ 0 := hu (some k)
open Classical in

def twH (p : ℕ) (A : HermLine ι) (u : (Σ o, Tb ι o) → ℂ) : ℝ :=
  if ∀ o, ∃ i, u ⟨o, i⟩ ≠ 0 then
    Real.exp (chi p u * Real.log (A.h (basePart₂ u)) +
      (1 - chi p u) * Real.log (A.h fun q => starRingEnd ℂ (basePart₂ u q)))
  else 0
def conjLine (A : HermLine ι) : HermLine ι where
  a := A.a
  h z := A.h fun q => starRingEnd ℂ (z q)
  pos z hz := A.pos _ fun k => by
    obtain ⟨i, hi⟩ := hz k
    exact ⟨i, by simpa using hi⟩
  smul c z hc := by
    have h1 := A.smul (fun k => starRingEnd ℂ (c k)) (fun q => starRingEnd ℂ (z q))
      (fun k => by simpa using hc k)
    simp only [RCLike.norm_conj] at h1
    simpa only [map_mul] using h1
def invLine (A : HermLine ι) : HermLine ι where
  a := -A.a
  h z := (A.h z)⁻¹
  pos z hz := inv_pos.mpr (A.pos z hz)
  smul c z hc := by
    rw [A.smul c z hc, mul_inv, ← Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [zpow_neg]
def twDeg (a : K → ℤ) : Option K → ℤ
  | none => 0
  | some k => a k
theorem log_smul_old (A : HermLine ι) (c : K → ℂ) (hc : ∀ k, c k ≠ 0) {z : (Σ k, ι k) → ℂ}
    (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) :
    Real.log (A.h fun q => c q.1 * z q) = ∑ k, (A.a k : ℝ) * Real.log ‖c k‖ + Real.log (A.h z) := by
  rw [A.smul c z hc, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun k _ =>
    zpow_ne_zero _ (norm_ne_zero_iff.mpr (hc k))) (A.pos z hz).ne',
    Real.log_prod (fun k _ => zpow_ne_zero _ (norm_ne_zero_iff.mpr (hc k)))]
  simp only [Real.log_zpow]
def twLine (p : ℕ) (A : HermLine ι) : HermLine (Tb ι) where
  a := twDeg A.a
  h := twH p A
  pos z hz := by
    rw [twH, if_pos hz]; exact Real.exp_pos _
  smul c z hc := by
    classical
    have hsame : (∀ o, ∃ i, (fun q : Σ o, Tb ι o => c q.1 * z q) ⟨o, i⟩ ≠ 0) ↔
        ∀ o, ∃ i, z ⟨o, i⟩ ≠ 0 := by
      refine forall_congr' fun o => exists_congr fun i => ?_
      simp [hc o]
    by_cases hz : ∀ o, ∃ i, z ⟨o, i⟩ ≠ 0
    · rw [twH, twH, if_pos (hsame.mpr hz), if_pos hz, chi_smul p c (hc none)]
      have hz1 : ∀ k, ∃ i, basePart₂ z ⟨k, i⟩ ≠ 0 := oldPart_ne hz
      have hz2 : ∀ k, ∃ i, (fun q => starRingEnd ℂ (basePart₂ z q)) ⟨k, i⟩ ≠ 0 := fun k => by
        obtain ⟨i, hi⟩ := hz1 k
        exact ⟨i, by simpa using hi⟩
      have e1 : basePart₂ (fun q : Σ o, Tb ι o => c q.1 * z q) =
          fun q => (fun k => c (some k)) q.1 * basePart₂ z q := rfl
      have e2 : (fun q => starRingEnd ℂ (basePart₂ (fun q : Σ o, Tb ι o => c q.1 * z q) q)) =
          fun q => (fun k => starRingEnd ℂ (c (some k))) q.1 * starRingEnd ℂ (basePart₂ z q) := by
        funext q; simp [basePart₂]
      rw [e2, e1, log_smul_old A _ (fun k => hc (some k)) hz1,
        log_smul_old A (fun k => starRingEnd ℂ (c (some k))) (fun k => by simpa using hc (some k))
          (z := fun q => starRingEnd ℂ (basePart₂ z q)) hz2]
      have hprod : (∏ o, ‖c o‖ ^ twDeg A.a o) = Real.exp (∑ k, (A.a k : ℝ) * Real.log ‖c (some k)‖) := by
        rw [Fintype.prod_option, Real.exp_sum]
        simp only [twDeg, zpow_zero, one_mul]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [mul_comm, Real.exp_mul, Real.exp_log (norm_pos_iff.mpr (hc (some k))), Real.rpow_intCast]
      rw [hprod, ← Real.exp_add]
      congr 1
      simp only [RCLike.norm_conj]
      ring
    · rw [twH, twH, if_neg (fun h => hz (hsame.mp h)), if_neg hz, mul_zero]
end GlobalTheory.CompanionTheory.Ar.Tw


