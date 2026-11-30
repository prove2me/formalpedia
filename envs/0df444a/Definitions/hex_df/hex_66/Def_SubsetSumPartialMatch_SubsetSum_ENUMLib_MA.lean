-- Prove2me | Definitions.hex_df.hex_66.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_MA
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_MA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T08:15:09.264719+00:00
-- url     : https://prove2.me/theorems/df6632a7-0ac7-45fd-8688-7a27afa21af6
-- title:
--   ENUM library MA: parameter phases, part 1
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source, on the logarithmic-cost RAM. A generic rule for a phase that loads its parameters, runs a loop and stores its results; the phases computing the exponents of the half lists, the powers $2^m$, $3^m$, binomial coefficients, the table of base-3 codes with at most $w$ nonzero digits, the caps and the parameter blocks of the two sides.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_07.hex_3a.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_L
set_option maxHeartbeats 1000000

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

def phS (S0 : List (ℕ × ℤ)) (L St : List (ℕ × ℕ)) (body : Stm) : Stm :=
  .seq (.ops (setOps S0 ++ ldOps L)) (.seq body (.ops (stOps St)))

section MAIN4
variable {K Wb : ℕ} {low : ℕ → ℤ}

theorem Sem_phase (S0 : List (ℕ × ℤ)) (L Sl : List (ℕ × ℕ)) (body : Stm) (fr : List ℕ)
    (X : St → Prop) (v : ℕ → ℤ) (V : ℕ) (σ : St) (cb : ℝ)
    (hR : RegK σ) (h99 : σ 1 99 = 19) (hK : 20 < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hPFV : ∀ i, |σ 19 i| ≤ V) (hV0 : 20 ≤ V) (h19 : 19 ∉ fr)
    (hS0 : ∀ p ∈ S0, p.1 < 98 ∧ p.1 ∉ [11, 12, 13, 44] ∧ |p.2| ≤ V)
    (hL : ∀ p ∈ L, p.1 < 98 ∧ p.1 ∉ [11, 12, 13, 44] ∧ p.2 ≤ V)
    (hnd : (S0.map Prod.fst ++ L.map Prod.fst).Nodup)
    (hX : ∀ y y', (∀ t i, t ≠ 1 → t ≠ 19 → y' t i = y t i) → X y → X y')
    (hbody : ∀ x, (∀ p ∈ S0, x 1 p.1 = p.2) → (∀ p ∈ L, x 1 p.1 = σ 19 p.2) →
      (∀ r ∈ [11, 12, 13, 44, 99], x 1 r = σ 1 r) → (∀ t i, t ≠ 1 → x t i = σ t i) →
      Sem K Wb low body x (fun y => (∀ s ∈ Sl, y 1 s.1 = v s.2) ∧
        (∀ t i, t ≠ 1 → t ∉ fr → y t i = x t i) ∧ (∀ r ∈ [11, 12, 13, 44, 99], y 1 r = x 1 r) ∧
        X y) cb)
    (hSt : ∀ s ∈ Sl, s.1 < 98 ∧ s.2 ≤ V ∧ |v s.2| ≤ V) (hStnd : (Sl.map Prod.snd).Nodup) :
    Sem K Wb low (phS S0 L Sl body) σ (fun y => Keep σ y fr (Sl.map Prod.snd) ∧
      (∀ s ∈ Sl, y 19 s.2 = v s.2) ∧ X y)
      ((((S0.length + 2 * L.length : ℕ) : ℝ)) * U K Wb + (cb + (2 * Sl.length : ℝ) * U K Wb)) := by
  obtain ⟨r11, r12, r13, r44⟩ := hR
  have hr' : ∀ r ∈ [11, 12, 13, 44, 99], r ∉ S0.map Prod.fst ∧ r ∉ L.map Prod.fst := by
    intro r hr; constructor
    · intro h; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h; have := hS0 p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr this; omega
    · intro h; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h; have := hL p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr this; omega
  refine Sem.seq' (Sem_slK 19 V S0 L σ _ (by norm_num) (by omega) hVW (by omega) h99
    (fun p hp => (hS0 p hp).1) (fun p hp => (hL p hp).1) hnd (fun p hp => (hS0 p hp).2.2)
    (fun p hp => ⟨(hL p hp).2.2, hPFV _⟩) le_rfl) ?_
  rintro x ⟨hS, hLx, hr, hf⟩
  have g : ∀ r ∈ [11, 12, 13, 44, 99], x 1 r = σ 1 r := fun r hr0 =>
    hr r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr0; omega)
      (hr' r hr0).1 (hr' r hr0).2
  refine Sem.seq' (hbody x hS hLx g hf) ?_
  rintro x2 ⟨hv, hf2, hg2, hX2⟩
  refine Sem_st 19 V Sl x2 _ _ (by norm_num) (by omega) hVW (by omega)
    (by rw [hg2 99 (by simp), g 99 (by simp), h99] <;> norm_num) (fun s hs => (hSt s hs).1) hStnd
    (fun s hs => ⟨(hSt s hs).2.1, by rw [hv s hs]; exact (hSt s hs).2.2⟩) le_rfl ?_
  intro y s1 s2 s3 s4
  have gy : ∀ r ∈ [11, 12, 13, 44, 99], y 1 r = σ 1 r := fun r hr0 => by
    rw [s4 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr0; omega), hg2 r hr0,
      g r hr0]
  refine ⟨⟨⟨by rw [gy 11 (by simp), r11], by rw [gy 12 (by simp), r12], by rw [gy 13 (by simp), r13],
    by rw [gy 44 (by simp), r44]⟩, by rw [gy 99 (by simp), h99],
    fun i hi => by rw [s2 i hi, hf2 19 i (by omega) h19, hf 19 i (by omega)],
    fun t i h1 h2 h3 => by rw [s3 t i h1 h2, hf2 t i h1 h3, hf t i h1]⟩,
    fun s hs => by rw [s1 s hs, hv s hs], hX x2 y (fun t i h1 h2 => s3 t i h1 h2) hX2⟩

theorem Sem_opsI (os : List Op) (σ : St) (R : St → Prop) (c : ℝ) (hreg : ∀ o ∈ os, o.regs)
    (hok : okOps K Wb low os σ) (hR : R (runOps low os σ)) (hc : (os.length : ℝ) * U K Wb ≤ c) :
    Sem K Wb low (.ops os) σ R c := ⟨hreg, hok, hR, hc⟩

def pw2Ph (src dst : ℕ) : Stm := phS [(5, 0), (3, 1)] [(6, src)] [(3, dst)] pw2S
def pw3Ph (src dst : ℕ) : Stm := phS [(5, 0), (3, 1)] [(6, src)] [(3, dst)] pw3S
def binPh (msrc src dst : ℕ) : Stm := phS [(5, 0), (3, 1)] [(6, src), (2, msrc)] [(3, dst)] binS

theorem Sem_pw2Ph (src dst e V : ℕ) (σ : St) (hR : RegK σ) (h99 : σ 1 99 = 19)
    (hsrc : σ 19 src = e) (hK : 20 < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : 2 ^ (e + 1) + e + src + dst + 40 ≤ V) (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low (pw2Ph src dst) σ (fun y => Keep σ y [] [dst] ∧ y 19 dst = ((2 ^ e : ℕ) : ℤ))
      (((4 * e + 12 : ℕ) : ℝ) * U K Wb) := by
  have hU := U_nonneg (K := K) Wb
  have h2e : 2 ^ e ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine Sem.mono _ _ _ _ _ _ (Sem_phase [(5, 0), (3, 1)] [(6, src)] [(3, dst)] pw2S []
    (fun _ => True) (fun _ => ((2 ^ e : ℕ) : ℤ)) V σ ((e + 1) * (1 * U K Wb + 3 * U K Wb)) hR h99 hK hVW hPFV (by omega) (by simp)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp <;> omega)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp; exact ⟨by omega, by simp, by omega⟩)
    (by simp) (fun _ _ _ _ => trivial) ?_
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs
        refine ⟨by norm_num, by omega, ?_⟩
        rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; exact_mod_cast (by omega : 2 ^ e ≤ V))
    (by simp)) (fun y h => ⟨h.1, h.2.1 (3, dst) (by simp)⟩) ?_
  · intro x hS hL g hf
    refine Sem.post_mono (Sem_pw2 e V x hVW (by omega) (by rw [g 11 (by simp), hR.1])
      (by rw [g 12 (by simp), hR.2.1]) (hS (5, 0) (by simp)) (by rw [hL (6, src) (by simp), hsrc])
      (hS (3, 1) (by simp))) ?_
    rintro y ⟨y3, yf, yr⟩
    refine ⟨fun s hs => ?_, fun t i ht _ => yf t i ht, fun r hr => yr r ?_, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs; exact y3
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega
  · norm_num; nlinarith

def o10 : List Op := [.add 5 2 3, .div 6 5 12, .sub 7 5 6, .sub 8 4 5, .div 8 8 12, .add 8 5 8,
  .sub 9 8 5, .sub 16 4 8]

def P10S : Stm :=
  phS [] [(2, 18), (3, 12), (4, 5)] [(5, 61), (6, 62), (7, 63), (8, 64), (9, 65), (16, 66)] (.ops o10)

theorem Sem_P10 (m3 ℓ n' V : ℕ) (σ : St) (hR : RegK σ) (h99 : σ 1 99 = 19)
    (h18 : σ 19 18 = m3) (h12 : σ 19 12 = ℓ) (h5 : σ 19 5 = n') (hml : m3 + ℓ ≤ n')
    (hK : 20 < K) (hVW : wordLen (V : ℤ) ≤ Wb) (hV : n' + 100 ≤ V) (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low P10S σ (fun y => Keep σ y [] [61, 62, 63, 64, 65, 66] ∧
      y 19 61 = ((m3 + ℓ : ℕ) : ℤ) ∧ y 19 62 = (((m3 + ℓ) / 2 : ℕ) : ℤ) ∧
      y 19 63 = ((m3 + ℓ - (m3 + ℓ) / 2 : ℕ) : ℤ) ∧
      y 19 64 = ((m3 + ℓ + (n' - (m3 + ℓ)) / 2 : ℕ) : ℤ) ∧
      y 19 65 = (((n' - (m3 + ℓ)) / 2 : ℕ) : ℤ) ∧
      y 19 66 = ((n' - (m3 + ℓ + (n' - (m3 + ℓ)) / 2) : ℕ) : ℤ))
      (((26 : ℕ) : ℝ) * U K Wb) := by
  have hU := U_nonneg (K := K) Wb
  set v : ℕ → ℤ := fun i => if i = 61 then ((m3 + ℓ : ℕ) : ℤ) else if i = 62 then
    (((m3 + ℓ) / 2 : ℕ) : ℤ) else if i = 63 then ((m3 + ℓ - (m3 + ℓ) / 2 : ℕ) : ℤ) else
    if i = 64 then ((m3 + ℓ + (n' - (m3 + ℓ)) / 2 : ℕ) : ℤ) else
    if i = 65 then (((n' - (m3 + ℓ)) / 2 : ℕ) : ℤ) else
    ((n' - (m3 + ℓ + (n' - (m3 + ℓ)) / 2) : ℕ) : ℤ) with hv
  refine Sem.mono _ _ _ _ _ _ (Sem_phase [] [(2, 18), (3, 12), (4, 5)]
    [(5, 61), (6, 62), (7, 63), (8, 64), (9, 65), (16, 66)] (.ops o10) []
    (fun _ => True) v V σ (((8 : ℕ) : ℝ) * U K Wb) hR h99 hK hVW hPFV (by omega) (by simp) (by simp)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> exact ⟨by omega, by simp, by omega⟩)
    (by decide) (fun _ _ _ _ => trivial) ?_
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, by omega, ?_⟩ <;>
          simp only [hv] <;> norm_num <;> first | omega | (rw [abs_le]; constructor <;> omega))
    (by decide)) (fun y h => ⟨h.1, h.2.1 (5, 61) (by simp), h.2.1 (6, 62) (by simp),
      h.2.1 (7, 63) (by simp), h.2.1 (8, 64) (by simp), h.2.1 (9, 65) (by simp),
      h.2.1 (16, 66) (by simp)⟩) ?_
  · intro x hS hL g hf
    have x2 : x 1 2 = m3 := by rw [hL (2, 18) (by simp), h18]
    have x3 : x 1 3 = ℓ := by rw [hL (3, 12) (by simp), h12]
    have x4 : x 1 4 = n' := by rw [hL (4, 5) (by simp), h5]
    have x12 : x 1 12 = 2 := by rw [g 12 (by simp), hR.2.1]
    refine Sem_opsI _ _ _ _ (by simp [o10, Op.regs]) ?_ ⟨?_, ?_, ?_, trivial⟩ (by norm_num [o10])
    · simp only [o10, okOps, Op.ok, Op.sem, vupd_apply, Nat.reduceEqDiff, ↓reduceIte, true_and,
        and_true, false_and, and_false, x2, x3, x4, x12]
      repeat' (first | apply And.intro | exact trivial)
      all_goals apply wlV hVW
      all_goals (rw [abs_le]; constructor <;> omega)
    · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hv, o10, runOps, Op.sem, vupd_apply, x2, x3, x4, x12] <;> omega
    · intro t i ht _; simp [o10, runOps, Op.sem, vupd_apply, ht]
    · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [o10, runOps, Op.sem, vupd_apply]
  · norm_num <;> linarith

theorem Sem_pw3Ph (src dst e V : ℕ) (σ : St) (hR : RegK σ) (h99 : σ 1 99 = 19)
    (hsrc : σ 19 src = e) (hK : 20 < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : 3 ^ (e + 1) + e + src + dst + 40 ≤ V) (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low (pw3Ph src dst) σ (fun y => Keep σ y [] [dst] ∧ y 19 dst = ((3 ^ e : ℕ) : ℤ))
      (((4 * e + 12 : ℕ) : ℝ) * U K Wb) := by
  have hU := U_nonneg (K := K) Wb
  have h2e : 3 ^ e ≤ 3 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine Sem.mono _ _ _ _ _ _ (Sem_phase [(5, 0), (3, 1)] [(6, src)] [(3, dst)] pw3S []
    (fun _ => True) (fun _ => ((3 ^ e : ℕ) : ℤ)) V σ ((e + 1) * (1 * U K Wb + 3 * U K Wb)) hR h99
    hK hVW hPFV (by omega) (by simp)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp <;> omega)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp; exact ⟨by omega, by simp, by omega⟩)
    (by simp) (fun _ _ _ _ => trivial) ?_
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs
        refine ⟨by norm_num, by omega, ?_⟩
        rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; exact_mod_cast (by omega : 3 ^ e ≤ V))
    (by simp)) (fun y h => ⟨h.1, h.2.1 (3, dst) (by simp)⟩) ?_
  · intro x hS hL g hf
    refine Sem.post_mono (Sem_pw3 e V x hVW (by omega) (by rw [g 11 (by simp), hR.1])
      (by rw [g 13 (by simp), hR.2.2.1]) (hS (5, 0) (by simp)) (by rw [hL (6, src) (by simp), hsrc])
      (hS (3, 1) (by simp))) ?_
    rintro y ⟨y3, yf, yr⟩
    refine ⟨fun s hs => ?_, fun t i ht _ => yf t i ht, fun r hr => yr r ?_, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs; exact y3
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega
  · norm_num; nlinarith

theorem Sem_binPh (msrc src dst m e V : ℕ) (σ : St) (hR : RegK σ) (h99 : σ 1 99 = 19)
    (hmsrc : σ 19 msrc = m) (hsrc : σ 19 src = e) (hK : 20 < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : 2 ^ m * (m + 1) + m + e + msrc + src + dst + 40 ≤ V) (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low (binPh msrc src dst) σ (fun y => Keep σ y [] [dst] ∧
      y 19 dst = ((m.choose e : ℕ) : ℤ)) (((7 * e + 20 : ℕ) : ℝ) * U K Wb) := by
  have hU := U_nonneg (K := K) Wb
  have hc : m.choose e ≤ 2 ^ m := Nat.choose_le_two_pow m e
  have h2m : 2 ^ m ≤ 2 ^ m * (m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  refine Sem.mono _ _ _ _ _ _ (Sem_phase [(5, 0), (3, 1)] [(6, src), (2, msrc)] [(3, dst)] binS []
    (fun _ => True) (fun _ => ((m.choose e : ℕ) : ℤ)) V σ ((e + 1) * (4 * U K Wb + 3 * U K Wb))
    hR h99 hK hVW hPFV (by omega) (by simp)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp <;> omega)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> exact ⟨by omega, by simp, by omega⟩)
    (by simp) (fun _ _ _ _ => trivial) ?_
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs
        refine ⟨by norm_num, by omega, ?_⟩
        rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; exact_mod_cast (by omega : m.choose e ≤ V))
    (by simp)) (fun y h => ⟨h.1, h.2.1 (3, dst) (by simp)⟩) ?_
  · intro x hS hL g hf
    refine Sem.post_mono (Sem_bin m e V x hVW (by omega) (by rw [g 11 (by simp), hR.1])
      (hS (5, 0) (by simp)) (by rw [hL (6, src) (by simp), hsrc])
      (hS (3, 1) (by simp)) (by rw [hL (2, msrc) (by simp), hmsrc])) ?_
    rintro y ⟨y3, yf, yr⟩
    refine ⟨fun s hs => ?_, fun t i ht _ => yf t i ht, fun r hr => yr r ?_, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs; exact y3
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega
  · norm_num; nlinarith

end MAIN4
end VM
end SubsetSumPartialMatch.SubsetSum


