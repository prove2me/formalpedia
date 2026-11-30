-- Prove2me | Definitions.hex_4f.hex_3c.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_N
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_N
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T08:45:14.110546+00:00
-- url     : https://prove2.me/theorems/4f3c390a-88fb-4569-bc3e-bd79d5ef31b5
-- title:
--   ENUM library N: copy phases and the output header
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source, on the logarithmic-cost RAM. Frame-copy phases and the values of the output header.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_df.hex_66.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_MA
set_option maxHeartbeats 1000000

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

section MAIN5
variable {K Wb : ℕ} {low : ℕ → ℤ}

theorem Sem_cpPh (S0 : List (ℕ × ℤ)) (L : List (ℕ × ℕ)) (SFr so DFr doff cnt V : ℕ) (σ : St)
    (hR : RegK σ) (h99 : σ 1 99 = 19) (hK : 20 < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hPFV : ∀ i, |σ 19 i| ≤ V) (hV0 : 20 ≤ V)
    (hS0 : ∀ p ∈ S0, p.1 < 98 ∧ p.1 ∉ [11, 12, 13, 44] ∧ |p.2| ≤ V)
    (hL : ∀ p ∈ L, p.1 < 98 ∧ p.1 ∉ [11, 12, 13, 44] ∧ p.2 ≤ V)
    (hnd : (S0.map Prod.fst ++ L.map Prod.fst).Nodup)
    (hregs : ∀ x : St, (∀ p ∈ S0, x 1 p.1 = p.2) → (∀ p ∈ L, x 1 p.1 = σ 19 p.2) →
      x 1 5 = 0 ∧ x 1 6 = cnt ∧ x 1 7 = SFr ∧ x 1 8 = so ∧ x 1 9 = DFr ∧ x 1 1 = doff)
    (hSK : SFr < K) (hS1 : SFr ≠ 1) (hD : 2 ≤ DFr) (hDK : DFr < K) (hSD : SFr ≠ DFr)
    (hD19 : DFr ≠ 19)
    (hval : ∀ i < cnt, |σ SFr (so + i)| ≤ V) (hV : so + doff + cnt + SFr + DFr + 2 ≤ V) :
    Sem K Wb low (phS S0 L [] cpS) σ (fun y => Keep σ y [DFr] [] ∧
      ∀ j, y DFr j = if doff ≤ j ∧ j < doff + cnt then σ SFr (so + (j - doff)) else σ DFr j)
      ((((S0.length + 2 * L.length : ℕ) : ℝ)) * U K Wb + ((cnt + 1) * (4 * U K Wb + 3 * U K Wb) +
        (2 * ([] : List (ℕ × ℕ)).length : ℝ) * U K Wb)) := by
  refine Sem.post_mono (Sem_phase S0 L [] cpS [DFr]
    (fun y => ∀ j, y DFr j = if doff ≤ j ∧ j < doff + cnt then σ SFr (so + (j - doff)) else σ DFr j)
    (fun _ => 0) V σ _ hR h99 hK hVW hPFV hV0 (by simpa using fun h => hD19 h.symm) hS0 hL hnd
    (fun y y' h hy j => by rw [h DFr j (by omega) hD19]; exact hy j) ?_ (by simp) (by simp))
    (fun y h => ⟨h.1, h.2.2⟩)
  intro x hS hLx g hf
  obtain ⟨x5, x6, x7, x8, x9, x1⟩ := hregs x hS hLx
  refine Sem.post_mono (Sem_cp SFr so DFr doff cnt V x hSK hS1 hD hDK hSD
    (fun i hi => by rw [hf SFr _ hS1]; exact hval i hi) hVW hV
    (by rw [g 11 (by simp), hR.1]) x5 x6 x7 x8 x9 x1) ?_
  rintro y ⟨yD, yf, yr⟩
  refine ⟨fun s hs => by simp at hs, fun t i ht h' => yf t i ht (by simpa using h'),
    fun r hr => yr r ?_, fun j => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega
  · rw [yD j, hf SFr _ hS1, hf DFr _ (by omega)]

def o16a : List Op := [.set 27 7, .add 26 20 27, .mul 28 24 20, .add 29 26 28, .mul 30 25 20,
  .add 31 28 30, .add 31 31 20, .set 32 6, .add 31 31 32, .add 33 20 13]

def L16a : List (ℕ × ℕ) := [(20, 5), (21, 10), (22, 7), (23, 12), (24, 118), (25, 138)]

def St16a : List (ℕ × ℕ) := [(22, 140), (23, 141), (24, 142), (25, 143), (31, 144), (20, 145),
  (21, 146), (26, 147), (28, 148), (29, 149), (30, 150), (33, 151)]

def P16a : Stm := phS [] L16a St16a (.ops o16a)

theorem Sem_P16a (n' w ℓ A B V : ℕ) (τ : ℤ) (σ : St) (hR : RegK σ) (h99 : σ 1 99 = 19)
    (h5 : σ 19 5 = n') (h10 : σ 19 10 = τ) (h7 : σ 19 7 = w) (h12 : σ 19 12 = ℓ)
    (h118 : σ 19 118 = A) (h138 : σ 19 138 = B)
    (hK : 20 < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : A * n' + B * n' + n' + w + ℓ + A + B + 200 ≤ V) (hτ : |τ| ≤ V)
    (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low P16a σ (fun y => Keep σ y [] (St16a.map Prod.snd) ∧
      y 19 140 = w ∧ y 19 141 = ℓ ∧ y 19 142 = A ∧ y 19 143 = B ∧
      y 19 144 = ((n' + 6 + (A + B) * n' : ℕ) : ℤ) ∧ y 19 145 = n' ∧ y 19 146 = τ ∧
      y 19 147 = ((n' + 7 : ℕ) : ℤ) ∧ y 19 148 = ((A * n' : ℕ) : ℤ) ∧
      y 19 149 = ((n' + 7 + A * n' : ℕ) : ℤ) ∧ y 19 150 = ((B * n' : ℕ) : ℤ) ∧
      y 19 151 = ((n' + 3 : ℕ) : ℤ))
      (((60 : ℕ) : ℝ) * U K Wb) := by
  have hU := U_nonneg (K := K) Wb
  set v : ℕ → ℤ := fun i => if i = 140 then (w : ℤ) else if i = 141 then (ℓ : ℤ) else
    if i = 142 then (A : ℤ) else if i = 143 then (B : ℤ) else
    if i = 144 then ((n' + 6 + (A + B) * n' : ℕ) : ℤ) else if i = 145 then (n' : ℤ) else
    if i = 146 then τ else if i = 147 then ((n' + 7 : ℕ) : ℤ) else
    if i = 148 then ((A * n' : ℕ) : ℤ) else if i = 149 then ((n' + 7 + A * n' : ℕ) : ℤ) else
    if i = 150 then ((B * n' : ℕ) : ℤ) else ((n' + 3 : ℕ) : ℤ) with hv
  have e1 : (n' + 6 + (A + B) * n') = A * n' + B * n' + n' + 6 := by ring
  refine Sem.mono _ _ _ _ _ _ (Sem_phase [] L16a St16a (.ops o16a) []
    (fun _ => True) v V σ (((10 : ℕ) : ℝ) * U K Wb) hR h99 hK hVW hPFV (by omega) (by simp)
    (by simp)
    (by intro p hp; simp only [L16a, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by simp, by omega⟩)
    (by decide) (fun _ _ _ _ => trivial) ?_
    (by intro s hs; simp only [St16a, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          refine ⟨by norm_num, by omega, ?_⟩ <;> simp only [hv] <;> norm_num <;>
          first | exact hτ | omega | (rw [abs_of_nonneg (by positivity)]; norm_cast; first | omega | (rw [e1]; omega)) | (norm_cast; first | omega | (rw [e1]; omega)))
    (by decide)) ?_ ?_
  · intro x hS hL g hf
    have xl : ∀ p ∈ L16a, x 1 p.1 = σ 19 p.2 := hL
    have x20 : x 1 20 = n' := by rw [xl (20, 5) (by simp [L16a]), h5]
    have x21 : x 1 21 = τ := by rw [xl (21, 10) (by simp [L16a]), h10]
    have x22 : x 1 22 = w := by rw [xl (22, 7) (by simp [L16a]), h7]
    have x23 : x 1 23 = ℓ := by rw [xl (23, 12) (by simp [L16a]), h12]
    have x24 : x 1 24 = A := by rw [xl (24, 118) (by simp [L16a]), h118]
    have x25 : x 1 25 = B := by rw [xl (25, 138) (by simp [L16a]), h138]
    have x13 : x 1 13 = 3 := by rw [g 13 (by simp), hR.2.2.1]
    refine Sem_opsI _ _ _ _ (by simp [o16a, Op.regs]) ?_ ⟨?_, ?_, ?_, trivial⟩ (by norm_num [o16a])
    · simp only [o16a, okOps, Op.ok, Op.sem, vupd_apply, Nat.reduceEqDiff, ↓reduceIte, true_and,
        and_true, false_and, and_false, x20, x21, x22, x23, x24, x25, x13]
      repeat' (first | apply And.intro | exact trivial)
      all_goals apply wlV hVW
      all_goals first
        | (rw [abs_of_nonneg (by positivity)]; norm_cast; omega)
        | (norm_num; omega)
        | (rw [abs_le]; constructor <;> omega)
    · intro s hs; simp only [St16a, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [hv, o16a, runOps, Op.sem, vupd_apply, Nat.reduceEqDiff, ↓reduceIte, true_and,
          and_true, false_and, and_false, x20, x21, x22, x23, x24, x25, x13] <;> push_cast <;> ring
    · intro t' i ht _; simp [o16a, runOps, Op.sem, vupd_apply, ht]
    · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [o16a, runOps, Op.sem, vupd_apply]
  · intro y h
    have q := h.2.1
    simp only [St16a, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true, hv] at q
    norm_num at q
    exact ⟨h.1, q⟩
  · rw [show L16a.length = 6 from rfl, show St16a.length = 12 from rfl]; norm_num; linarith

end MAIN5

end VM
end SubsetSumPartialMatch.SubsetSum


