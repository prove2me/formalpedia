-- Prove2me | Definitions.hex_07.hex_3a.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_L
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_L
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:50:42.44005+00:00
-- url     : https://prove2.me/theorems/073ab922-1a78-4f29-b5f0-7ed652cfe032
-- title:
--   ENUM library L: padding, $D$, $E_n$, $N_{\rm sum}$, the modulus $p$ and the window $q$
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source, on the logarithmic-cost RAM. Phases 2 to 9: the instance is padded, $D=\sum_j|z_j|$, the bound $E_n$, the number $N_{\rm sum}$ of distinct prefix subset sums, the modulus $p$, the window $q=p/2^{\lfloor\log_2 N_{\rm sum}\rfloor}$ and $P=p/q$ are computed, and the black-box split program is called on $(n',w)$.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_de.hex_36.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_EF
import Definitions.hex_56.hex_2b.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_I
import Definitions.hex_cc.hex_97.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_K
set_option maxHeartbeats 1000000

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

def P2S : Stm := .seq (.ops (setOps [(5, 0), (7, 2), (8, 3), (9, 3), (1, 0)] ++ ldOps [(6, 6)])) cpS

def P3S : Stm := .seq (.ops (setOps [(5, 0), (7, 2), (8, 3), (3, 0)] ++ ldOps [(6, 6)]))
  (.seq absS (.ops (stOps [(3, 13)])))

def P4S : Stm := .seq (.ops (setOps [(5, 0), (7, 2), (8, 2), (3, 0)] ++ ldOps [(6, 40)]))
  (.seq absS (.ops (stOps [(3, 14)])))

def P5S : Stm := .seq (.ops (setOps [(5, 0), (3, 1)] ++ ldOps [(6, 18)]))
  (.seq pw2S (.ops (stOps [(3, 19)])))

def P6S : Stm := .seq (.ops (setOps [(67, 6), (76, 3), (85, 0), (86, 4), (80, 0)] ++
  ldOps [(83, 13), (87, 18), (81, 19)])) (.seq nsS (.ops (stOps [(85, 11)])))

def P7S : Stm := .seq (.ops (setOps [(3, 1)] ++ ldOps [(2, 11), (4, 14)]))
  (.seq (.ops [.add 4 4 11, .mul 2 2 4, .mul 2 2 12, .add 4 2 44])
    (.seq dblS (.ops (stOps [(3, 0)]))))

def o8 : List Op := [.div 3 3 12, .div 5 4 3, .div 6 4 5, .mul 7 6 12, .sub 7 7 11, .div 8 11 6,
  .sub 8 11 8]

def P8S : Stm := .seq (.ops (setOps [(3, 1)] ++ ldOps [(2, 11), (4, 11)]))
  (.seq dblS (.seq (.ops (ldOps [(4, 0)])) (.seq (.ops o8)
    (.ops (stOps [(3, 60), (5, 1), (6, 2), (7, 3), (8, 4)])))))

section MAIN2
variable {K Wb : ℕ} {low : ℕ → ℤ}

def SLpost (PF : ℕ) (σ : St) (S : List (ℕ × ℤ)) (l : List (ℕ × ℕ)) (y : St) : Prop :=
  (∀ p ∈ S, y 1 p.1 = p.2) ∧ (∀ p ∈ l, y 1 p.1 = σ PF p.2) ∧
    (∀ r, r ≠ 98 → r ∉ S.map Prod.fst → r ∉ l.map Prod.fst → y 1 r = σ 1 r) ∧
    (∀ t i, t ≠ 1 → y t i = σ t i)

theorem Sem_slK (PF V : ℕ) (S : List (ℕ × ℤ)) (l : List (ℕ × ℕ)) (σ : St) (c : ℝ)
    (hPF : PF ≠ 1) (hPFK : PF < K) (hVW : wordLen (V : ℤ) ≤ Wb) (hPV : PF ≤ V)
    (h99 : σ 1 99 = PF) (hS : ∀ p ∈ S, p.1 < 98) (hr : ∀ p ∈ l, p.1 < 98)
    (hnd : (S.map Prod.fst ++ l.map Prod.fst).Nodup)
    (hSb : ∀ p ∈ S, |p.2| ≤ V)
    (hb : ∀ p ∈ l, p.2 ≤ V ∧ |σ PF p.2| ≤ V) (hc : ((S.length + 2 * l.length : ℕ) : ℝ) * U K Wb ≤ c) :
    Sem K Wb low (.ops (setOps S ++ ldOps l)) σ (SLpost PF σ S l) c :=
  Sem_sl PF V S l σ _ c hPF hPFK hVW hPV h99 hS hr hnd hSb hb hc (fun _ a b c d => ⟨a, b, c, d⟩)

def Keep (σ y : St) (fr : List ℕ) (idx : List ℕ) : Prop :=
  RegK y ∧ y 1 99 = 19 ∧ (∀ i, i ∉ idx → y 19 i = σ 19 i) ∧
    (∀ t i, t ≠ 1 → t ≠ 19 → t ∉ fr → y t i = σ t i)

theorem Sem_P2 (n V : ℕ) (σ : St) (hR : RegK σ) (h99 : σ 1 99 = 19) (h6 : σ 19 6 = n)
    (hK : 20 < K) (hVW : wordLen (V : ℤ) ≤ Wb) (hV : n + 40 ≤ V) (hPFV : ∀ i, |σ 19 i| ≤ V)
    (hval : ∀ i < n, |σ 2 (3 + i)| ≤ V) :
    Sem K Wb low P2S σ (fun y => Keep σ y [3] [] ∧
      ∀ j, y 3 j = if j < n then σ 2 (3 + j) else σ 3 j)
      ((((5 + 2 * 1 : ℕ) : ℝ)) * U K Wb + (n + 1) * (4 * U K Wb + 3 * U K Wb)) := by
  unfold P2S
  obtain ⟨r11, r12, r13, r44⟩ := hR
  refine Sem.seq' (Sem_slK 19 V [(5, 0), (7, 2), (8, 3), (9, 3), (1, 0)] [(6, 6)] σ _ (by norm_num) (by omega) hVW (by omega) h99 (by simp)
    (by simp) (by decide) (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true]; norm_num; omega)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; exact ⟨by omega, hPFV _⟩)
    (by norm_num)) ?_
  rintro x ⟨hS, hL, hr, hf⟩
  have g : ∀ r, r ∈ [11, 12, 13, 44, 99] → x 1 r = σ 1 r := fun r hr' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    apply hr r (by omega) <;> simp <;> omega
  refine Sem.post_mono (Sem_cp 2 3 3 0 n V x (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun i hi => by rw [hf 2 _ (by omega)]; exact hval i hi) hVW (by omega)
    (by rw [g 11 (by simp), r11]) (hS (5, 0) (by simp)) (by rw [hL (6, 6) (by simp), h6])
    (hS (7, 2) (by simp)) (hS (8, 3) (by simp)) (hS (9, 3) (by simp)) (hS (1, 0) (by simp))) ?_
  rintro y ⟨y1, y2, y3⟩
  have gy : ∀ r, r ∈ [11, 12, 13, 44, 99] → y 1 r = σ 1 r := fun r hr' => by
    rw [y3 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega), g r hr']
  refine ⟨⟨⟨by rw [gy 11 (by simp), r11], by rw [gy 12 (by simp), r12], by rw [gy 13 (by simp), r13],
    by rw [gy 44 (by simp), r44]⟩, by rw [gy 99 (by simp), h99],
    fun i _ => by rw [y2 19 i (by omega) (by omega), hf 19 i (by omega)],
    fun t i h1 h2 h3 => by rw [y2 t i h1 (by simpa using h3), hf t i h1]⟩, fun j => ?_⟩
  rw [y1 j, hf 3 j (by omega)]
  by_cases hj : j < n
  · rw [if_pos ⟨by omega, by omega⟩, if_pos hj, hf 2 _ (by omega)]; congr 1
  · rw [if_neg (by omega), if_neg hj]

theorem Sem_abs_phase (S8 cnt V ci co : ℕ) (σ : St) (hR : RegK σ) (h99 : σ 1 99 = 19)
    (hci : σ 19 ci = cnt) (hco : co ≠ ci) (hci' : ci < 98) (hco' : co < 98)
    (hK : 20 < K) (hVW : wordLen (V : ℤ) ≤ Wb) (hV : S8 + cnt + ci + co + 40 ≤ V)
    (hPFV : ∀ i, |σ 19 i| ≤ V)
    (hval : ∀ i < cnt, |σ 2 (S8 + i)| ≤ V)
    (hsum : ∑ i ∈ Finset.range cnt, |σ 2 (S8 + i)| ≤ V) :
    Sem K Wb low (.seq (.ops (setOps [(5, 0), (7, 2), (8, (S8 : ℤ)), (3, 0)] ++ ldOps [(6, ci)]))
      (.seq absS (.ops (stOps [(3, co)])))) σ (fun y => Keep σ y [] [co] ∧
      y 19 co = ∑ i ∈ Finset.range cnt, |σ 2 (S8 + i)|)
      ((((4 + 2 * 1 : ℕ) : ℝ)) * U K Wb + ((cnt + 1) * ((2 * U K Wb + (1 * U K Wb + U K Wb)) +
        3 * U K Wb) + (((2 * 1 : ℕ) : ℝ)) * U K Wb)) := by
  obtain ⟨r11, r12, r13, r44⟩ := hR
  refine Sem.seq' (Sem_slK 19 V [(5, 0), (7, 2), (8, (S8 : ℤ)), (3, 0)] [(6, ci)] σ _ (by norm_num) (by omega) hVW (by omega) h99 (by simp)
    (by simp <;> omega) (by simp <;> omega)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true]; norm_num; omega)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; exact ⟨by omega, hPFV _⟩)
    (by norm_num)) ?_
  rintro x ⟨hS, hL, hr, hf⟩
  have g : ∀ r, r ∈ [11, 12, 13, 44, 99] → x 1 r = σ 1 r := fun r hr' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    apply hr r (by omega) <;> simp <;> omega
  have hx2 : ∀ i, x 2 i = σ 2 i := fun i => hf 2 i (by omega)
  refine Sem.seq' (Sem_abs 2 S8 cnt V 0 x (by omega) (by omega)
    (fun i hi => by rw [hx2]; exact hval i hi) (by simp only [hx2, abs_zero, zero_add]; exact hsum)
    hVW (by omega) (by rw [g 11 (by simp), r11]) (hS (5, 0) (by simp))
    (by rw [hL (6, ci) (by simp), hci]) (hS (7, 2) (by simp)) (hS (8, S8) (by simp))
    (hS (3, 0) (by simp))) ?_
  rintro x2 ⟨y3, yf, yr⟩
  have g2 : ∀ r, r ∈ [11, 12, 13, 44, 99] → x2 1 r = σ 1 r := fun r hr' => by
    rw [yr r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega), g r hr']
  have hsv : 0 ≤ ∑ i ∈ Finset.range cnt, |σ 2 (S8 + i)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine Sem_st 19 V [(3, co)] x2 _ _ (by norm_num) (by omega) hVW (by omega)
    (by rw [g2 99 (by simp), h99] <;> norm_num) (by simp) (by simp)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        refine ⟨by omega, ?_⟩
        rw [y3]; simp only [hx2, zero_add]; rw [abs_of_nonneg hsv]; exact hsum) (by norm_num) ?_
  intro y s1 s2 s3 s4
  refine ⟨⟨⟨by rw [s4 11 (by omega), g2 11 (by simp), r11], by rw [s4 12 (by omega), g2 12 (by simp), r12],
    by rw [s4 13 (by omega), g2 13 (by simp), r13], by rw [s4 44 (by omega), g2 44 (by simp), r44]⟩,
    by rw [s4 99 (by omega), g2 99 (by simp), h99],
    fun i hi => by rw [s2 i (by simpa using hi), yf 19 i (by omega), hf 19 i (by omega)],
    fun t i h1 h2 _ => by rw [s3 t i h1 h2, yf t i h1, hf t i h1]⟩, ?_⟩
  rw [s1 (3, co) (by simp), y3]; simp only [hx2, zero_add]

theorem Sem_P5 (m3 V : ℕ) (σ : St) (hR : RegK σ) (h99 : σ 1 99 = 19) (h18 : σ 19 18 = m3)
    (hK : 20 < K) (hVW : wordLen (V : ℤ) ≤ Wb) (hV : 2 ^ (m3 + 1) + m3 + 40 ≤ V)
    (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low P5S σ (fun y => Keep σ y [] [19] ∧ y 19 19 = ((2 ^ m3 : ℕ) : ℤ))
      ((((2 + 2 * 1 : ℕ) : ℝ)) * U K Wb + ((m3 + 1) * (1 * U K Wb + 3 * U K Wb) +
        (((2 * 1 : ℕ) : ℝ)) * U K Wb)) := by
  unfold P5S
  obtain ⟨r11, r12, r13, r44⟩ := hR
  have hm : m3 + 40 ≤ V := by have := Nat.zero_le (2 ^ (m3 + 1)); omega
  refine Sem.seq' (Sem_slK 19 V [(5, 0), (3, 1)] [(6, 18)] σ _ (by norm_num) (by omega) hVW (by omega) h99 (by simp)
    (by simp) (by decide) (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true]; norm_num; omega)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; exact ⟨by omega, hPFV _⟩)
    (by norm_num)) ?_
  rintro x ⟨hS, hL, hr, hf⟩
  have g : ∀ r, r ∈ [11, 12, 13, 44, 99] → x 1 r = σ 1 r := fun r hr' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    apply hr r (by omega) <;> simp <;> omega
  refine Sem.seq' (Sem_pw2 m3 V x hVW (by omega) (by rw [g 11 (by simp), r11]) (by rw [g 12 (by simp), r12])
    (hS (5, 0) (by simp)) (by rw [hL (6, 18) (by simp), h18]) (hS (3, 1) (by simp))) ?_
  rintro x2 ⟨y3, yf, yr⟩
  have g2 : ∀ r, r ∈ [11, 12, 13, 44, 99] → x2 1 r = σ 1 r := fun r hr' => by
    rw [yr r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega), g r hr']
  have h2V : 2 ^ m3 ≤ V := by
    have : 2 ^ m3 ≤ 2 ^ (m3 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine Sem_st 19 V [(3, 19)] x2 _ _ (by norm_num) (by omega) hVW (by omega)
    (by rw [g2 99 (by simp), h99] <;> norm_num) (by simp) (by simp)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        refine ⟨by omega, ?_⟩
        rw [y3, abs_of_nonneg (by positivity)]; exact_mod_cast h2V) (by norm_num) ?_
  intro y s1 s2 s3 s4
  refine ⟨⟨⟨by rw [s4 11 (by omega), g2 11 (by simp), r11], by rw [s4 12 (by omega), g2 12 (by simp), r12],
    by rw [s4 13 (by omega), g2 13 (by simp), r13], by rw [s4 44 (by omega), g2 44 (by simp), r44]⟩,
    by rw [s4 99 (by omega), g2 99 (by simp), h99],
    fun i hi => by rw [s2 i (by simpa using hi), yf 19 i (by omega), hf 19 i (by omega)],
    fun t i h1 h2 _ => by rw [s3 t i h1 h2, yf t i h1, hf t i h1]⟩, ?_⟩
  rw [s1 (3, 19) (by simp), y3]

theorem Sem_P6 (m3 D V Zmax : ℕ) (σ : St) (hR : RegK σ) (h99 : σ 1 99 = 19)
    (h13 : σ 19 13 = D) (h18 : σ 19 18 = m3) (h19 : σ 19 19 = ((2 ^ m3 : ℕ) : ℤ))
    (hK : 20 < K) (hVW : wordLen (V : ℤ) ≤ Wb) (hZ : ∀ i, |σ 3 i| ≤ Zmax)
    (hkey : ∀ c, |keyOf (σ 3) m3 c| ≤ D) (hT0 : ∀ i, σ 4 i = 0)
    (hV : 2 ^ m3 + m3 + 6 + 3 + 4 + Zmax + 4 + m3 * Zmax + m3 + 2 * D + 2 + 40 ≤ V)
    (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low P6S σ (fun y => Keep σ y [4, 6] [11] ∧
      y 19 11 = ((Finset.range (2 ^ m3)).image (keyOf (σ 3) m3)).card)
      ((((5 + 2 * 3 : ℕ) : ℝ)) * U K Wb + ((2 ^ m3 + 1) * ((14 + 18 * (m3 + 1)) * U K Wb +
        3 * U K Wb) + (((2 * 1 : ℕ) : ℝ)) * U K Wb)) := by
  unfold P6S
  obtain ⟨r11, r12, r13, r44⟩ := hR
  have hm : m3 + 40 ≤ V := by have := Nat.zero_le (2 ^ m3); omega
  refine Sem.seq' (Sem_slK 19 V [(67, 6), (76, 3), (85, 0), (86, 4), (80, 0)] [(83, 13), (87, 18), (81, 19)] σ _ (by norm_num) (by omega) hVW (by omega) h99 (by simp)
    (by simp) (by decide) (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true]; norm_num; omega)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨⟨by omega, hPFV _⟩, ⟨by omega, hPFV _⟩, ⟨by omega, hPFV _⟩⟩)
    (by norm_num)) ?_
  rintro x ⟨hS, hL, hr, hf⟩
  have g : ∀ r, r ∈ [11, 12, 13, 44, 99] → x 1 r = σ 1 r := fun r hr' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    apply hr r (by omega) <;> simp <;> omega
  have hx3 : ∀ i, x 3 i = σ 3 i := fun i => hf 3 i (by omega)
  have hx3' : x 3 = σ 3 := funext hx3
  refine Sem.seq' (Sem_ns m3 D 6 3 4 V Zmax x (by norm_num) (by omega) (by omega) (by norm_num)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i => by rw [hx3]; exact hZ i) (fun c => by rw [hx3']; exact hkey c)
    (fun i => by rw [hf 4 i (by omega)]; exact hT0 i) hVW (by omega)
    (by rw [g 11 (by simp), r11]) (by rw [g 12 (by simp), r12]) (by rw [g 13 (by simp), r13])
    (by rw [g 44 (by simp), r44]) (hS (67, 6) (by simp)) (hS (76, 3) (by simp))
    (by rw [hL (83, 13) (by simp), h13]) (hS (85, 0) (by simp)) (hS (86, 4) (by simp))
    (by rw [hL (87, 18) (by simp), h18]) (hS (80, 0) (by simp)) (by rw [hL (81, 19) (by simp), h19]))
    ?_
  rintro x2 ⟨y85, yT, yf, yr⟩
  have g2 : ∀ r, r ∈ [11, 12, 13, 44, 99] → x2 1 r = σ 1 r := fun r hr' => by
    rw [yr r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; simp [nsScr]; omega),
      g r hr']
  have hcard : ((Finset.range (2 ^ m3)).image (keyOf (σ 3) m3)).card ≤ 2 ^ m3 :=
    Finset.card_image_le.trans (by simp)
  refine Sem_st 19 V [(85, 11)] x2 _ _ (by norm_num) (by omega) hVW (by omega)
    (by rw [g2 99 (by simp), h99] <;> norm_num) (by simp) (by simp)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        refine ⟨by omega, ?_⟩
        rw [y85, hx3', abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : _ ≤ V)) (by norm_num) ?_
  intro y s1 s2 s3 s4
  refine ⟨⟨⟨by rw [s4 11 (by omega), g2 11 (by simp), r11], by rw [s4 12 (by omega), g2 12 (by simp), r12],
    by rw [s4 13 (by omega), g2 13 (by simp), r13], by rw [s4 44 (by omega), g2 44 (by simp), r44]⟩,
    by rw [s4 99 (by omega), g2 99 (by simp), h99],
    fun i hi => by rw [s2 i (by simpa using hi), yf 19 i (by omega) (by omega) (by omega),
      hf 19 i (by omega)],
    fun t i h1 h2 h3 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h3
      rw [s3 t i h1 h2, yf t i h1 h3.1 h3.2, hf t i h1]⟩, ?_⟩
  rw [s1 (85, 11) (by simp), y85, hx3']

theorem Sem_P7 (N E V : ℕ) (σ : St) (hR : RegK σ) (h99 : σ 1 99 = 19)
    (h11 : σ 19 11 = N) (h14 : σ 19 14 = E) (hN : 1 ≤ N)
    (hK : 20 < K) (hVW : wordLen (V : ℤ) ≤ Wb) (hV : 4 * (N * (E + 1)) + E + 40 ≤ V)
    (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low P7S σ (fun y => Keep σ y [] [0] ∧
      y 19 0 = ((2 ^ (Nat.log 2 (N * (E + 1) * 2) + 1) : ℕ) : ℤ))
      ((((1 + 2 * 2 : ℕ) : ℝ)) * U K Wb + (((4 : ℕ) : ℝ) * U K Wb +
        ((((Nat.log 2 (N * (E + 1) * 2) + 1 : ℕ) : ℝ) + 1) * (3 * U K Wb + U K Wb) +
        (((2 * 1 : ℕ) : ℝ)) * U K Wb))) := by
  unfold P7S
  obtain ⟨r11, r12, r13, r44⟩ := hR
  have hNE : N ≤ N * (E + 1) := Nat.le_mul_of_pos_right _ (by omega)
  refine Sem.seq' (Sem_slK 19 V [(3, 1)] [(2, 11), (4, 14)] σ _ (by norm_num) (by omega) hVW (by omega) h99 (by simp)
    (by simp) (by decide) (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true]; norm_num; omega)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨⟨by omega, hPFV _⟩, ⟨by omega, hPFV _⟩⟩)
    (by norm_num)) ?_
  rintro x ⟨hS, hL, hr, hf⟩
  have g : ∀ r, r ∈ [11, 12, 13, 44, 99] → x 1 r = σ 1 r := fun r hr' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    apply hr r (by omega) <;> simp <;> omega
  have x2 : x 1 2 = N := by rw [hL (2, 11) (by simp), h11]
  have x4 : x 1 4 = E := by rw [hL (4, 14) (by simp), h14]
  have x3 : x 1 3 = 1 := hS (3, 1) (by simp)
  have x11 : x 1 11 = 1 := by rw [g 11 (by simp), r11]
  have x12 : x 1 12 = 2 := by rw [g 12 (by simp), r12]
  have x44 : x 1 44 = 0 := by rw [g 44 (by simp), r44]
  set M := N * (E + 1) * 2 with hM
  have hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb := fun v hv => wlV hVW hv
  refine Sem.seq' (R₁ := fun y => y = runOps low [.add 4 4 11, .mul 2 2 4, .mul 2 2 12, .add 4 2 44] x)
    ⟨by simp [Op.regs], ?_, rfl, by norm_num⟩ ?_
  · simp only [okOps, Op.ok, Op.sem, vupd_apply, x2, x4, x11, x12, x44]
    simp only [Nat.reduceEqDiff, ↓reduceIte, true_and, and_true, false_and, and_false]
    have e1 : ((N : ℤ) * (E + 1)) = ((N * (E + 1) : ℕ) : ℤ) := by push_cast; ring
    refine ⟨⟨hb _ (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : E ≤ V)),
      hb _ (by norm_num; omega)⟩, ⟨hb _ (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : N ≤ V)),
      hb _ (by rw [abs_of_nonneg (by positivity)]; push_cast; omega)⟩,
      ⟨hb _ (by rw [e1, abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : N * (E + 1) ≤ V)),
      hb _ (by norm_num; omega)⟩, ⟨?_, hb _ (by norm_num)⟩⟩
    have e2 : ((N : ℤ) * (E + 1) * 2) = ((M : ℕ) : ℤ) := by rw [hM]; push_cast; ring
    exact hb _ (by rw [e2, abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : M ≤ V))
  rintro x' rfl
  have e2 : ((N : ℤ) * (E + 1) * 2) = ((M : ℕ) : ℤ) := by rw [hM]; push_cast; ring
  have y2 : runOps low [.add 4 4 11, .mul 2 2 4, .mul 2 2 12, .add 4 2 44] x 1 2 = M := by
    simp [runOps, Op.sem, vupd_apply, x2, x4, x11, x12, x44, e2]
  have y4 : runOps low [.add 4 4 11, .mul 2 2 4, .mul 2 2 12, .add 4 2 44] x 1 4 = M := by
    simp [runOps, Op.sem, vupd_apply, x2, x4, x11, x12, x44, e2]
  have yr : ∀ r, r ≠ 2 → r ≠ 4 →
      runOps low [.add 4 4 11, .mul 2 2 4, .mul 2 2 12, .add 4 2 44] x 1 r = x 1 r := fun r a b => by
    simp [runOps, Op.sem, vupd_apply, a, b]
  have yf' : ∀ t i, t ≠ 1 → runOps low [.add 4 4 11, .mul 2 2 4, .mul 2 2 12, .add 4 2 44] x t i =
      x t i := fun t i ht => by simp [runOps, Op.sem, vupd_apply, ht]
  set x5 := runOps low [.add 4 4 11, .mul 2 2 4, .mul 2 2 12, .add 4 2 44] x
  have hM1 : 1 ≤ M := by rw [hM]; have := Nat.mul_le_mul hNE (le_refl 2); omega
  refine Sem.seq' (Sem_dbl M V x5 hM1 hVW (by omega) (by rw [yr 11 (by omega) (by omega), x11])
    (by rw [yr 12 (by omega) (by omega), x12]) y2 (by rw [yr 3 (by omega) (by omega), x3]) y4) ?_
  rintro x6 ⟨y3, yf, yr6⟩
  have g6 : ∀ r, r ∈ [11, 12, 13, 44, 99] → x6 1 r = σ 1 r := fun r hr' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rw [yr6 r (by simp <;> omega), yr r (by omega) (by omega), g r (by simp <;> omega)]
  have hpV : 2 ^ (Nat.log 2 M + 1) ≤ V := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) M
    have h2 : 2 ^ (Nat.log 2 M + 1) ≤ 2 * M := by
      rw [pow_succ]; have := Nat.pow_log_le_self 2 (by omega : M ≠ 0); omega
    omega
  refine Sem_st 19 V [(3, 0)] x6 _ _ (by norm_num) (by omega) hVW (by omega)
    (by rw [g6 99 (by simp), h99] <;> norm_num) (by simp) (by simp)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        refine ⟨by omega, ?_⟩
        rw [y3, abs_of_nonneg (by positivity)]; exact_mod_cast hpV) (by norm_num) ?_
  intro y s1 s2 s3 s4
  refine ⟨⟨⟨by rw [s4 11 (by omega), g6 11 (by simp), r11], by rw [s4 12 (by omega), g6 12 (by simp), r12],
    by rw [s4 13 (by omega), g6 13 (by simp), r13], by rw [s4 44 (by omega), g6 44 (by simp), r44]⟩,
    by rw [s4 99 (by omega), g6 99 (by simp), h99],
    fun i hi => by rw [s2 i (by simpa using hi), yf 19 i (by omega), yf' 19 i (by omega), hf 19 i (by omega)],
    fun t i h1 h2 _ => by rw [s3 t i h1 h2, yf t i h1, yf' t i h1, hf t i h1]⟩, ?_⟩
  rw [s1 (3, 0) (by simp), y3]

theorem Sem_P8 (N p V : ℕ) (σ : St) (hR : RegK σ) (h99 : σ 1 99 = 19)
    (h11 : σ 19 11 = N) (h0 : σ 19 0 = p) (hN : 1 ≤ N)
    (hK : 20 < K) (hVW : wordLen (V : ℤ) ≤ Wb) (hV : 4 * N + 4 * p + 80 ≤ V)
    (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low P8S σ (fun y => Keep σ y [] [60, 1, 2, 3, 4] ∧
      y 19 60 = ((2 ^ Nat.log 2 N : ℕ) : ℤ) ∧ y 19 1 = ((p / 2 ^ Nat.log 2 N : ℕ) : ℤ) ∧
      y 19 2 = ((p / (p / 2 ^ Nat.log 2 N) : ℕ) : ℤ) ∧
      y 19 3 = ((p / (p / 2 ^ Nat.log 2 N) : ℕ) : ℤ) * 2 - 1 ∧
      y 19 4 = 1 - 1 / ((p / (p / 2 ^ Nat.log 2 N) : ℕ) : ℤ))
      ((((1 + 2 * 2 : ℕ) : ℝ)) * U K Wb + (((((Nat.log 2 N + 1 : ℕ) : ℝ) + 1) * (3 * U K Wb + U K Wb)) +
        ((((2 * 1 : ℕ) : ℝ)) * U K Wb + (((7 : ℕ) : ℝ) * U K Wb + (((2 * 5 : ℕ) : ℝ)) * U K Wb)))) := by
  unfold P8S
  obtain ⟨r11, r12, r13, r44⟩ := hR
  have hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb := fun v hv => wlV hVW hv
  refine Sem.seq' (Sem_slK 19 V [(3, 1)] [(2, 11), (4, 11)] σ _ (by norm_num) (by omega) hVW (by omega) h99 (by simp)
    (by simp) (by decide) (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true]; norm_num; omega)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨⟨by omega, hPFV _⟩, ⟨by omega, hPFV _⟩⟩)
    (by norm_num)) ?_
  rintro x ⟨hS, hL, hr, hf⟩
  have g : ∀ r, r ∈ [11, 12, 13, 44, 99] → x 1 r = σ 1 r := fun r hr' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    apply hr r (by omega) <;> simp <;> omega
  refine Sem.seq' (Sem_dbl N V x hN hVW (by omega) (by rw [g 11 (by simp), r11])
    (by rw [g 12 (by simp), r12]) (by rw [hL (2, 11) (by simp), h11]) (hS (3, 1) (by simp))
    (by rw [hL (4, 11) (by simp), h11])) ?_
  rintro x2 ⟨y3, yf, yr⟩
  have g2 : ∀ r, r ∈ [11, 12, 13, 44, 99] → x2 1 r = σ 1 r := fun r hr' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rw [yr r (by simp <;> omega), g r (by simp <;> omega)]
  have hf2 : ∀ t i, t ≠ 1 → x2 t i = σ t i := fun t i ht => by rw [yf t i ht, hf t i ht]
  refine Sem.seq' (Sem_ld 19 V [(4, 0)] x2 _ (by norm_num) (by omega) hVW (by omega)
    (by rw [g2 99 (by simp), h99] <;> norm_num) (by simp) (by simp)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨by omega, by rw [hf2 19 0 (by omega)]; exact hPFV _⟩) (by norm_num)
    (R := fun y => (∀ p ∈ [(4, 0)], y 1 p.1 = x2 19 p.2) ∧
      (∀ r, r ≠ 98 → r ∉ [(4, 0)].map Prod.fst → y 1 r = x2 1 r) ∧ (∀ t i, t ≠ 1 → y t i = x2 t i))
    (fun y a b c => ⟨a, b, c⟩)) ?_
  rintro x3 ⟨l3, r3, f3⟩
  have x3_4 : x3 1 4 = p := by rw [l3 (4, 0) (by simp), hf2 19 0 (by omega), h0]
  have x3_3 : x3 1 3 = ((2 ^ (Nat.log 2 N + 1) : ℕ) : ℤ) := by rw [r3 3 (by omega) (by simp), y3]
  have g3 : ∀ r, r ∈ [11, 12, 13, 44, 99] → x3 1 r = σ 1 r := fun r hr' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rw [r3 r (by omega) (by simp <;> omega), g2 r (by simp <;> omega)]
  have x3_11 : x3 1 11 = 1 := by rw [g3 11 (by simp), r11]
  have x3_12 : x3 1 12 = 2 := by rw [g3 12 (by simp), r12]
  have htN : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have ht1 : 1 ≤ 2 ^ Nat.log 2 N := Nat.one_le_two_pow
  have c1 : (2 : ℤ) ^ (Nat.log 2 N + 1) / 2 = ((2 ^ Nat.log 2 N : ℕ) : ℤ) := by
    push_cast; rw [pow_succ]; exact Int.mul_ediv_cancel _ two_ne_zero
  have hpow : ((2 ^ (Nat.log 2 N + 1) : ℕ) : ℤ) = 2 * ((2 ^ Nat.log 2 N : ℕ) : ℤ) := by
    push_cast; ring
  rw [hpow] at x3_3
  generalize 2 ^ Nat.log 2 N = t at *
  have hqp : p / t ≤ p := Nat.div_le_self _ _
  have c2 : (p : ℤ) / (t : ℤ) = ((p / t : ℕ) : ℤ) := (Int.natCast_div _ _).symm
  generalize p / t = q at *
  have hPp : p / q ≤ p := Nat.div_le_self _ _
  have c3 : (p : ℤ) / (q : ℤ) = ((p / q : ℕ) : ℤ) := (Int.natCast_div _ _).symm
  generalize p / q = P at *
  have c1' : 2 * (t : ℤ) / 2 = (t : ℤ) := by omega
  have h1P : 0 ≤ (1 : ℤ) / P ∧ (1 : ℤ) / P ≤ 1 := by
    rcases Nat.eq_zero_or_pos P with h0' | hpos
    · rw [h0']; simp
    · exact ⟨Int.ediv_nonneg (by norm_num) (by omega), Int.ediv_le_self _ (by norm_num)⟩
  refine Sem.seq' (R₁ := fun y => y = runOps low o8 x3) ⟨by simp [Op.regs, o8], ?_, rfl, by norm_num [o8]⟩ ?_
  · have hP1 : |1 - 1 / (P : ℤ)| ≤ 1 := by
      rcases Nat.eq_zero_or_pos P with h0' | hpos
      · rw [h0']; simp
      · have h1 : 0 ≤ (1 : ℤ) / P := Int.ediv_nonneg (by norm_num) (by omega)
        have h2 : (1 : ℤ) / P ≤ 1 := Int.ediv_le_self _ (by norm_num)
        rw [abs_le]; constructor <;> omega
    simp only [o8, okOps, Op.ok, Op.sem, vupd_apply, x3_3, x3_4, x3_11, x3_12]
    simp only [Nat.reduceEqDiff, ↓reduceIte, true_and, and_true, false_and, and_false, c1, c1', c2, c3,
      x3_3, x3_4, x3_11, x3_12]
    repeat' (first | apply And.intro | exact trivial)
    all_goals apply hb
    all_goals first
      | (rw [abs_of_nonneg (by positivity)]; push_cast; omega)
      | (rw [abs_le]; constructor <;> omega)
      | (norm_num; omega)
      | exact le_trans hP1 (by norm_num; omega)
  rintro x4 rfl
  have v : ∀ r, r ∈ [3, 5, 6, 7, 8] → |runOps low o8 x3 1 r| ≤ V ∧
      runOps low o8 x3 1 r = (if r = 3 then (t : ℤ) else if r = 5 then (q : ℤ) else if r = 6 then (P : ℤ)
        else if r = 7 then (P : ℤ) * 2 - 1 else 1 - 1 / (P : ℤ)) := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have e : runOps low o8 x3 1 r = (if r = 3 then (t : ℤ) else if r = 5 then (q : ℤ) else
        if r = 6 then (P : ℤ) else if r = 7 then (P : ℤ) * 2 - 1 else 1 - 1 / (P : ℤ)) := by
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        simp [o8, runOps, Op.sem, vupd_apply, x3_3, x3_4, x3_11, x3_12, c1, c1', c2, c3]
    refine ⟨?_, e⟩
    rw [e]
    have hP1 : |1 - 1 / (P : ℤ)| ≤ 1 := by
      rcases Nat.eq_zero_or_pos P with h0' | hpos
      · rw [h0']; simp
      · have h1 : 0 ≤ (1 : ℤ) / P := Int.ediv_nonneg (by norm_num) (by omega)
        have h2 : (1 : ℤ) / P ≤ 1 := Int.ediv_le_self _ (by norm_num)
        rw [abs_le]; constructor <;> omega
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only [if_true, if_false,
      show (5 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 5 by decide,
      show (7 : ℕ) ≠ 3 by decide, show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 6 by decide,
      show (8 : ℕ) ≠ 3 by decide, show (8 : ℕ) ≠ 5 by decide, show (8 : ℕ) ≠ 6 by decide,
      show (8 : ℕ) ≠ 7 by decide, ↓reduceIte]
    · rw [abs_of_nonneg (by positivity)]; push_cast; omega
    · rw [abs_of_nonneg (by positivity)]; push_cast; omega
    · rw [abs_of_nonneg (by positivity)]; push_cast; omega
    · rw [abs_le]; constructor <;> push_cast <;> omega
    · omega
  have of : ∀ t' i, t' ≠ 1 → runOps low o8 x3 t' i = x3 t' i := fun t' i ht' => by
    simp [o8, runOps, Op.sem, vupd_apply, ht']
  have orr : ∀ r, r ∉ [3, 5, 6, 7, 8] → runOps low o8 x3 1 r = x3 1 r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [o8, runOps, Op.sem, vupd_apply, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2]
  refine Sem_st 19 V [(3, 60), (5, 1), (6, 2), (7, 3), (8, 4)] _ _ _ (by norm_num) (by omega) hVW
    (by omega) (by rw [orr 99 (by simp), g3 99 (by simp), h99] <;> norm_num) (by simp) (by decide)
    (by
      intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, (v _ (by simp)).1⟩)
    (by norm_num) ?_
  intro y s1 s2 s3 s4
  have gy : ∀ r, r ∈ [11, 12, 13, 44, 99] → y 1 r = σ 1 r := fun r hr' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rw [s4 r (by omega), orr r (by simp <;> omega), g3 r (by simp <;> omega)]
  refine ⟨⟨⟨by rw [gy 11 (by simp), r11], by rw [gy 12 (by simp), r12],
    by rw [gy 13 (by simp), r13], by rw [gy 44 (by simp), r44]⟩, by rw [gy 99 (by simp), h99],
    fun i hi => by rw [s2 i (by simpa using hi), of 19 i (by omega), f3 19 i (by omega), hf2 19 i (by omega)],
    fun t' i h1 h2 _ => by rw [s3 t' i h1 h2, of t' i h1, f3 t' i h1, hf2 t' i h1]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s1 (3, 60) (by simp), (v 3 (by simp)).2]; simp
  · rw [s1 (5, 1) (by simp), (v 5 (by simp)).2]; simp
  · rw [s1 (6, 2) (by simp), (v 6 (by simp)).2]; simp
  · rw [s1 (7, 3) (by simp), (v 7 (by simp)).2]; simp
  · rw [s1 (8, 4) (by simp), (v 8 (by simp)).2]; simp

end MAIN2

end VM
end SubsetSumPartialMatch.SubsetSum

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

def P9S (Q : Program) : Stm :=
  .seq (.ops (setOps [(7, 18), (8, 0), (9, 2), (22, 1), (23, 2)] ++ ldOps [(20, 5), (21, 7)]))
    (.seq (.ops [.wr 7 8 9, .wr 7 22 20, .wr 7 23 21])
      (.seq (.call Q 7) (.seq (.ops [.rd 9 7 22]) (.ops (stOps [(9, 12)])))))

section MAIN3
variable {K Wb : ℕ} {low : ℕ → ℤ}

theorem Sem_P9 (Q : Program) (n' w ℓ V : ℕ) (T : ℝ) (σ : St) (hR : RegK σ) (h99 : σ 1 99 = 19)
    (h5 : σ 19 5 = n') (h7 : σ 19 7 = w) (h18 : ∀ i, σ 18 i = 0) (hQ : Deterministic Q)
    (hOut : Outputs Q blankTape [(n' : ℤ), (w : ℤ)] [(ℓ : ℤ)])
    (hCost : CostWithin Q blankTape [(n' : ℤ), (w : ℤ)] T)
    (hK : 20 < K) (hVW : wordLen (V : ℤ) ≤ Wb) (hV : n' + w + ℓ + 40 ≤ V)
    (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low (P9S Q) σ (fun y => Keep σ y [18] [12] ∧ y 19 12 = ℓ)
      ((((5 + 2 * 2 : ℕ) : ℝ)) * U K Wb + (((3 : ℕ) : ℝ) * U K Wb +
        ((U K Wb + 200 * (2 * wordLen (K : ℤ) + 20) * T) +
        (((1 : ℕ) : ℝ) * U K Wb + (((2 * 1 : ℕ) : ℝ)) * U K Wb)))) := by
  obtain ⟨r11, r12, r13, r44⟩ := hR
  have hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb := fun v hv => wlV hVW hv
  refine Sem.seq' (Sem_slK 19 V [(7, 18), (8, 0), (9, 2), (22, 1), (23, 2)] [(20, 5), (21, 7)] σ _ (by norm_num) (by omega) hVW (by omega) h99 (by simp)
    (by simp) (by decide) (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true]; norm_num; omega)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨⟨by omega, hPFV _⟩, ⟨by omega, hPFV _⟩⟩)
    (by norm_num)) ?_
  rintro x ⟨hS, hL, hr, hf⟩
  have g : ∀ r, r ∈ [11, 12, 13, 44, 99] → x 1 r = σ 1 r := fun r hr' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    apply hr r (by omega) <;> simp <;> omega
  have x7 : x 1 7 = 18 := hS (7, 18) (by simp)
  have x8 : x 1 8 = 0 := hS (8, 0) (by simp)
  have x9 : x 1 9 = 2 := hS (9, 2) (by simp)
  have x22 : x 1 22 = 1 := hS (22, 1) (by simp)
  have x23 : x 1 23 = 2 := hS (23, 2) (by simp)
  have x20 : x 1 20 = n' := by rw [hL (20, 5) (by simp), h5]
  have x21 : x 1 21 = w := by rw [hL (21, 7) (by simp), h7]
  set x2 := runOps low [.wr 7 8 9, .wr 7 22 20, .wr 7 23 21] x with hx2
  have e18 : ∀ i, x2 18 i = initMem [(n' : ℤ), (w : ℤ)] i := by
    intro i
    simp only [hx2, runOps, Op.sem, vupd_apply, x7, x8, x9, x22, x23, x20, x21]
    rcases i with _ | _ | _ | i
    · simp [initMem]
    · simp [initMem]
    · simp [initMem]
    · simp only [show ((18 : ℤ)).toNat = 18 by rfl, show ((1 : ℤ)).toNat = 1 by rfl,
        show ((2 : ℤ)).toNat = 2 by rfl, show ((0 : ℤ)).toNat = 0 by rfl]
      simp only [true_and, show i + 1 + 1 + 1 ≠ 2 by omega, show i + 1 + 1 + 1 ≠ 1 by omega,
        show i + 1 + 1 + 1 ≠ 0 by omega, if_false]
      rw [hf 18 _ (by omega), h18]; simp [initMem]
  have r2 : ∀ r, x2 1 r = x 1 r := fun r => by
    simp [hx2, runOps, Op.sem, vupd_apply, x7]
  have f2 : ∀ t i, t ≠ 18 → x2 t i = x t i := fun t i ht => by
    simp [hx2, runOps, Op.sem, vupd_apply, x7, ht]
  refine Sem.seq' (R₁ := fun y => y = x2) ⟨by simp [Op.regs], ?_, rfl, by norm_num⟩ ?_
  · simp only [okOps, Op.ok, Op.sem, vupd_apply, x7, x8, x9, x22, x23, x20, x21]
    simp only [show ((18 : ℤ)).toNat = 18 by rfl, Nat.reduceEqDiff, false_and, if_false]
    refine ⟨⟨by norm_num, by omega, by norm_num, hb _ (by norm_num <;> omega), hb _ (by norm_num <;> omega),
      hb _ (by norm_num <;> omega)⟩, ⟨by norm_num, by omega, by norm_num, hb _ (by norm_num <;> omega),
      hb _ (by norm_num <;> omega), hb _ (by simp <;> omega)⟩, ⟨by norm_num, by omega, by norm_num,
      hb _ (by norm_num <;> omega), hb _ (by norm_num <;> omega), hb _ (by simp <;> omega)⟩, trivial⟩
  rintro x' rfl
  refine Sem.seq' (R₁ := fun y => y 18 1 = ℓ ∧ (∀ r, y 1 r = x 1 r) ∧ (∀ t i, t ≠ 18 → y t i = x t i))
    ⟨[(n' : ℤ), (w : ℤ)], [(ℓ : ℤ)], T, hQ, hOut, hCost, by norm_num, by rw [r2, x7]; norm_num,
      by rw [r2, x7]; omega, hb _ (by rw [r2, x7]; norm_num; omega), fun i => by rw [r2, x7]; exact e18 i,
      fun qm hqm => ?_, le_rfl⟩ ?_
  · rw [r2, x7]
    refine ⟨by simp [outputOf_single qm ℓ hqm], fun r => by simp [r2], fun t i ht => ?_⟩
    simp only [show ((18 : ℤ)).toNat = 18 by rfl, Function.update_of_ne ht]; exact f2 t i ht
  rintro x3 ⟨y18, yr, yf⟩
  refine Sem.seq' (R₁ := fun y => y = runOps low [.rd 9 7 22] x3) ⟨by simp [Op.regs], ⟨?_, trivial⟩, rfl,
    by norm_num⟩ ?_
  · simp only [Op.ok, yr, x7, x22, show ((18 : ℤ)).toNat = 18 by rfl, show ((1 : ℤ)).toNat = 1 by rfl, y18]
    refine ⟨by norm_num, by omega, by norm_num, hb _ (by norm_num <;> omega), hb _ (by norm_num <;> omega),
      hb _ (by simp <;> omega)⟩
  rintro x4 rfl
  have x49 : runOps low [.rd 9 7 22] x3 1 9 = ℓ := by
    simp [runOps, Op.sem, vupd_apply, yr, x7, x22, y18]
  have x4r : ∀ r, r ≠ 9 → runOps low [.rd 9 7 22] x3 1 r = x 1 r := fun r hr => by
    simp [runOps, Op.sem, vupd_apply, hr, yr]
  have x4f : ∀ t i, t ≠ 1 → runOps low [.rd 9 7 22] x3 t i = x3 t i := fun t i ht => by
    simp [runOps, Op.sem, vupd_apply, ht]
  refine Sem_st 19 V [(9, 12)] _ _ _ (by norm_num) (by omega) hVW (by omega)
    (by rw [x4r 99 (by omega), g 99 (by simp), h99] <;> norm_num) (by simp) (by simp)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨by omega, by rw [x49]; simp; omega⟩) (by norm_num) ?_
  intro y s1 s2 s3 s4
  have gy : ∀ r, r ∈ [11, 12, 13, 44, 99] → y 1 r = σ 1 r := fun r hr' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rw [s4 r (by omega), x4r r (by omega), g r (by simp <;> omega)]
  refine ⟨⟨⟨by rw [gy 11 (by simp), r11], by rw [gy 12 (by simp), r12],
    by rw [gy 13 (by simp), r13], by rw [gy 44 (by simp), r44]⟩, by rw [gy 99 (by simp), h99],
    fun i hi => by rw [s2 i (by simpa using hi), x4f 19 i (by omega), yf 19 i (by omega),
      hf 19 i (by omega)],
    fun t i h1 h2 h3 => by
      have h3' : t ≠ 18 := by simpa using h3
      rw [s3 t i h1 h2, x4f t i h1, yf t i h3', hf t i h1]⟩, ?_⟩
  rw [s1 (9, 12) (by simp), x49]

end MAIN3

end VM
end SubsetSumPartialMatch.SubsetSum


