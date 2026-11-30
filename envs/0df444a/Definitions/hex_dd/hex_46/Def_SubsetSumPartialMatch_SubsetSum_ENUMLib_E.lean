-- Prove2me | Definitions.hex_dd.hex_46.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_E
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_E
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T05:09:55.295184+00:00
-- url     : https://prove2.me/theorems/dd468364-5ec5-442c-bc52-5caf03bdc56f
-- title:
--   ENUM library E: counting the distinct prefix subset sums with a marking table
-- statement:
--   Supporting library for the computation of $N_{\rm sum}$ in Lemma 2.7 (p. 13): a RAM loop over the $2^{m}$ binary codes of the prefix $[0,m)$, $m=n/3$, that decodes each code, computes its key $\sum_{j<m} c_j z_j$, and marks the key in a direct-address table offset by $D\ge\sum_{j<m}|z_j|$, counting the cells newly marked. At the end the count equals the number of distinct keys.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_84.hex_f3.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_D2
import Definitions.hex_7a.hex_a5.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_C

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

def nsSet : List Op := [.set 60 2, .add 61 87 44, .set 62 0, .set 63 0, .add 64 80 44,
  .set 65 0, .set 66 0, .set 68 0, .set 69 0]

def nsLook : List Op := [.add 82 68 83, .rd 84 86 82]

def nsMark : List Op := [.add 85 85 11, .wr 86 82 11]

def nsBody : Stm :=
  .seq (.ops nsSet) (.seq dlS (.seq (.ops nsLook) (.ite 84 (.ops []) (.ops nsMark))))

def nsS : Stm := Stm.forS 80 81 11 nsBody

def nsScr : List ℕ := [60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 84, 85]

def nsMarked (f : ℕ → ℤ) (m3 D k : ℕ) : Finset ℕ :=
  ((Finset.range k).image (keyOf f m3)).image fun s : ℤ => (s + (D : ℤ)).toNat

theorem nsMarked_succ (f : ℕ → ℤ) (m3 D k : ℕ) :
    nsMarked f m3 D (k + 1) = insert (keyOf f m3 k + D).toNat (nsMarked f m3 D k) := by
  unfold nsMarked
  rw [Finset.range_add_one, Finset.image_insert, Finset.image_insert]

theorem nsMarked_card (f : ℕ → ℤ) (m3 D k : ℕ) (hkey : ∀ c, |keyOf f m3 c| ≤ D) :
    (nsMarked f m3 D k).card = ((Finset.range k).image (keyOf f m3)).card := by
  unfold nsMarked
  refine Finset.card_image_of_injOn fun s hs s' hs' h => ?_
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hs hs'
  obtain ⟨c, -, rfl⟩ := hs
  obtain ⟨c', -, rfl⟩ := hs'
  have a1 := (abs_le.mp (hkey c)).1
  have a2 := (abs_le.mp (hkey c')).1
  try simp only at h
  omega

theorem nsMarked_card_le (f : ℕ → ℤ) (m3 D k : ℕ) : (nsMarked f m3 D k).card ≤ k := by
  unfold nsMarked
  exact (Finset.card_image_le).trans (Finset.card_image_le.trans (by simp))

section NS
variable {K Wb : ℕ} {low : ℕ → ℤ}

theorem nsSet_run (x : St) (h44 : x 1 44 = 0) :
    (runOps low nsSet x) 1 60 = 2 ∧ (runOps low nsSet x) 1 61 = x 1 87 ∧
    (runOps low nsSet x) 1 62 = 0 ∧ (runOps low nsSet x) 1 63 = 0 ∧
    (runOps low nsSet x) 1 64 = x 1 80 ∧ (runOps low nsSet x) 1 65 = 0 ∧
    (runOps low nsSet x) 1 66 = 0 ∧ (runOps low nsSet x) 1 68 = 0 ∧
    (runOps low nsSet x) 1 69 = 0 ∧
    (∀ r, r ∉ [60, 61, 62, 63, 64, 65, 66, 68, 69] → (runOps low nsSet x) 1 r = x 1 r) ∧
    (∀ t i, t ≠ 1 → (runOps low nsSet x) t i = x t i) := by
  simp only [nsSet, runOps, Op.sem]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, fun t i ht => ?_⟩
  all_goals try (simp [vupd_apply, h44]; done)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [vupd_apply, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2]
  · simp [vupd_apply, ht]

theorem nsLook_run (x : St) (hT : (x 1 86).toNat ≠ 1) :
    (runOps low nsLook x) 1 82 = x 1 68 + x 1 83 ∧
    (runOps low nsLook x) 1 84 = x (x 1 86).toNat (x 1 68 + x 1 83).toNat ∧
    (∀ r, r ≠ 82 → r ≠ 84 → (runOps low nsLook x) 1 r = x 1 r) ∧
    (∀ t i, t ≠ 1 → (runOps low nsLook x) t i = x t i) := by
  simp only [nsLook, runOps, Op.sem]
  refine ⟨by simp [vupd_apply], ?_, fun r h1 h2 => by simp [vupd_apply, h1, h2],
    fun t i ht => by simp [vupd_apply, ht]⟩
  simp only [vupd_apply]
  simp [hT]

theorem nsMark_run (x : St) (hT : (x 1 86).toNat ≠ 1) :
    (runOps low nsMark x) 1 85 = x 1 85 + x 1 11 ∧
    (∀ r, r ≠ 85 → (runOps low nsMark x) 1 r = x 1 r) ∧
    (∀ t i, t ≠ 1 → (runOps low nsMark x) t i =
      if t = (x 1 86).toNat ∧ i = (x 1 82).toNat then x 1 11 else x t i) := by
  have hT' : (1 : ℕ) ≠ (x 1 86).toNat := Ne.symm hT
  simp only [nsMark, runOps, Op.sem]
  refine ⟨by simp [vupd_apply, hT'], fun r hr => by simp [vupd_apply, hr, hT'],
    fun t i ht => by simp [vupd_apply, ht]⟩

set_option maxHeartbeats 4000000 in
theorem Sem_ns (m3 D SF ZT TF V Zmax : ℕ) (σ : St)
    (hSF : 2 ≤ SF) (hSFK : SF < K) (hZTK : ZT < K) (hTF : 2 ≤ TF) (hTFK : TF < K) (hZT2 : 2 ≤ ZT)
    (hSZ : SF ≠ ZT) (hST : SF ≠ TF) (hTZ : TF ≠ ZT)
    (hZ : ∀ i, |σ ZT i| ≤ Zmax) (hkey : ∀ c, |keyOf (σ ZT) m3 c| ≤ D) (hT0 : ∀ i, σ TF i = 0)
    (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : 2 ^ m3 + m3 + SF + ZT + TF + Zmax + 4 + m3 * Zmax + m3 + 2 * D + 2 ≤ V)
    (h11 : σ 1 11 = 1) (h12 : σ 1 12 = 2) (h13 : σ 1 13 = 3) (h44 : σ 1 44 = 0)
    (h67 : σ 1 67 = SF) (h76 : σ 1 76 = ZT) (h83 : σ 1 83 = D) (h85 : σ 1 85 = 0)
    (h86 : σ 1 86 = TF) (h87 : σ 1 87 = m3) (h80 : σ 1 80 = 0)
    (h81 : σ 1 81 = ((2 ^ m3 : ℕ) : ℤ)) :
    Sem K Wb low nsS σ (fun y =>
      y 1 85 = ((Finset.range (2 ^ m3)).image (keyOf (σ ZT) m3)).card ∧
      (∀ i, y TF i = if i ∈ nsMarked (σ ZT) m3 D (2 ^ m3) then 1 else 0) ∧
      (∀ t i, t ≠ 1 → t ≠ TF → t ≠ SF → y t i = σ t i) ∧
      (∀ r, r ∉ nsScr → y 1 r = σ 1 r))
      ((2 ^ m3 + 1) * ((14 + 18 * (m3 + 1)) * U K Wb + 3 * U K Wb)) := by
  have hU := U_nonneg (K := K) Wb
  have hpow : 1 ≤ 2 ^ m3 := Nat.one_le_two_pow
  have hW2 : 2 ≤ Wb := two_le_Wb hVW (by omega)
  let J : ℕ → St → Prop := fun k x =>
    x 1 85 = (nsMarked (σ ZT) m3 D k).card ∧
    (∀ i, x TF i = if i ∈ nsMarked (σ ZT) m3 D k then 1 else 0) ∧
    (∀ t i, t ≠ 1 → t ≠ TF → t ≠ SF → x t i = σ t i) ∧
    (∀ r, r ∉ nsScr → x 1 r = σ 1 r)
  have hm : (((2 ^ m3 : ℕ) : ℤ) + 1) * ((14 + 18 * (m3 + 1)) * U K Wb + 3 * U K Wb) =
      ((2 ^ m3 : ℕ) + 1 : ℝ) * ((14 + 18 * (m3 + 1)) * U K Wb + 3 * U K Wb) := by push_cast; ring
  have hV' : ((2 ^ m3 : ℕ) : ℤ) ≤ V := by exact_mod_cast (show 2 ^ m3 ≤ V by omega)
  refine Sem.cost_mono (Sem_for (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    nsBody (2 ^ m3) 0 le_rfl J ((14 + 18 * (m3 + 1)) * U K Wb) (by positivity) σ _ ?hJ ?h0 h81 h80
    h11 (wlV hVW (by rw [zero_add, abs_of_nonneg (by positivity)]; exact hV'))
    (wlV hVW (by rw [abs_of_nonneg (by positivity)]; exact hV')) (wlV hVW (by norm_num; omega))
    ?hbody ?hexit) (le_of_eq (by push_cast; ring))
  case hJ =>
    rintro k x v w ⟨j1, j2, j3, j4⟩
    refine ⟨by rw [vupd_reg_ne _ _ _ _ (by decide), vupd_reg_ne _ _ _ _ (by decide)]; exact j1,
      fun i => by rw [vupd_ne_t _ _ _ _ _ _ (by omega), vupd_ne_t _ _ _ _ _ _ (by omega)]; exact j2 i,
      fun t i ht h2 h3 => by rw [vupd_ne_t _ _ _ _ _ _ ht, vupd_ne_t _ _ _ _ _ _ ht]; exact j3 t i ht h2 h3,
      fun r hr => ?_⟩
    have a1 : r ≠ 81 := fun h => hr (by subst h; decide)
    have a2 : r ≠ 80 := fun h => hr (by subst h; decide)
    rw [vupd_reg_ne _ _ _ _ a1, vupd_reg_ne _ _ _ _ a2]; exact j4 r hr
  case h0 =>
    refine ⟨by rw [h85]; simp [nsMarked], fun i => by rw [hT0]; simp [nsMarked], fun _ _ _ _ _ => rfl,
      fun _ _ => rfl⟩
  case hexit =>
    rintro x ⟨j1, j2, j3, j4⟩ _ _ _
    exact ⟨by rw [j1, nsMarked_card _ _ _ _ hkey], j2, j3, j4⟩
  case hbody =>
    rintro k x hk ⟨j1, j2, j3, j4⟩ hri hrc hone
    have rr : ∀ r, r ∉ nsScr → x 1 r = σ 1 r := j4
    have r11 : x 1 11 = 1 := by rw [rr 11 (by decide), h11]
    have r12 : x 1 12 = 2 := by rw [rr 12 (by decide), h12]
    have r13 : x 1 13 = 3 := by rw [rr 13 (by decide), h13]
    have r44 : x 1 44 = 0 := by rw [rr 44 (by decide), h44]
    have r67 : x 1 67 = SF := by rw [rr 67 (by decide), h67]
    have r76 : x 1 76 = ZT := by rw [rr 76 (by decide), h76]
    have r83 : x 1 83 = D := by rw [rr 83 (by decide), h83]
    have r86 : x 1 86 = TF := by rw [rr 86 (by decide), h86]
    have r87 : x 1 87 = m3 := by rw [rr 87 (by decide), h87]
    have r80 : x 1 80 = k := by rw [hri]; simp
    have hZx : ∀ i, x ZT i = σ ZT i := fun i => j3 ZT i (by omega) (Ne.symm hTZ) (Ne.symm hSZ)
    have hcard := nsMarked_card_le (σ ZT) m3 D k

    obtain ⟨s60, s61, s62, s63, s64, s65, s66, s68, s69, sreg, sfr⟩ := nsSet_run (low := low) x r44
    generalize hx1 : runOps low nsSet x = x1 at s60 s61 s62 s63 s64 s65 s66 s68 s69 sreg sfr
    have hc1 : ((14 + 18 * (m3 + 1)) * U K Wb : ℝ) =
        9 * U K Wb + (((m3 : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb) + 5 * U K Wb) := by
      push_cast; ring
    rw [hc1]
    refine Sem.seq' (R₁ := fun y => y = x1) ⟨by simp [Op.regs, nsSet], ?_, hx1, by norm_num [nsSet]⟩
      fun σ₁ hσ₁ => ?_
    · simp only [nsSet, okOps, Op.ok, Op.sem, vupd_apply]
      norm_num [r87, r80, r44]
      repeat' apply And.intro
      all_goals first
        | trivial
        | omega
        | (apply wlV hVW; rw [abs_le]; constructor <;> push_cast <;> omega)
    rw [hσ₁]

    have x1_11 : x1 1 11 = 1 := by rw [sreg 11 (by decide), r11]
    have x1_12 : x1 1 12 = 2 := by rw [sreg 12 (by decide), r12]
    have x1_13 : x1 1 13 = 3 := by rw [sreg 13 (by decide), r13]
    have x1_67 : x1 1 67 = SF := by rw [sreg 67 (by decide), r67]
    have x1_76 : x1 1 76 = ZT := by rw [sreg 76 (by decide), r76]
    have hZ1 : ∀ i, |x1 ZT i| ≤ Zmax := fun i => by rw [sfr ZT i (by omega), hZx]; exact hZ i
    have hdl := Sem_dl (K := K) (Wb := Wb) (low := low) 2 k m3 0 0 0 SF ZT V Zmax 0 0 x1
      (Or.inl rfl) (by norm_num) hSF hSFK hZTK hSZ (by omega) hZ1 hVW
      (by simp; push_cast; have h1 : (k : ℤ) ≤ ((2 ^ m3 : ℕ) : ℤ) := (by exact_mod_cast hk.le); have h2 : ((2 ^ m3 + m3 + SF + ZT + TF + Zmax + 4 + m3 * Zmax + m3 + 2 * D + 2 : ℕ) : ℤ) ≤ V := (by exact_mod_cast hV); push_cast at h1 h2; linarith) s60 (by rw [s61, r87]) s62 x1_11 x1_12 x1_13
      (by rw [s63]; simp) (by rw [s64, r80]) (by rw [s65]; simp) (by rw [s66]; simp) x1_67 x1_76
      s68 s69
    refine Sem.seq' hdl fun σ₂ hσ₂ => ?_
    obtain ⟨d68, d69, d64, dfr, dreg⟩ := hσ₂
    have hkey2 : σ₂ 1 68 = keyOf (σ ZT) m3 k := by
      rw [d68, keyOf]; simp only [zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sfr ZT j (by omega), hZx]
    have y83 : σ₂ 1 83 = D := by rw [dreg 83 (by decide), sreg 83 (by decide), r83]
    have y86 : σ₂ 1 86 = TF := by rw [dreg 86 (by decide), sreg 86 (by decide), r86]
    have y11 : σ₂ 1 11 = 1 := by rw [dreg 11 (by decide), x1_11]
    have y80 : σ₂ 1 80 = x 1 80 := by rw [dreg 80 (by decide), sreg 80 (by decide)]
    have y81 : σ₂ 1 81 = x 1 81 := by rw [dreg 81 (by decide), sreg 81 (by decide)]
    have yTF : ∀ i, σ₂ TF i = x TF i := fun i => by
      rw [dfr TF i (by omega), if_neg (fun h => hST h.1.symm), sfr TF i (by omega)]
    have kb := abs_le.mp (hkey k)
    set key := keyOf (σ ZT) m3 k with hkdef
    have hi0 : ((key + D).toNat : ℤ) = key + D := Int.toNat_of_nonneg (by omega)

    obtain ⟨l82, l84, lreg, lfr⟩ := nsLook_run (low := low) σ₂ (by rw [y86]; simp; omega)
    generalize hx3 : runOps low nsLook σ₂ = x3 at l82 l84 lreg lfr
    rw [show (5 * U K Wb : ℝ) = 2 * U K Wb + 3 * U K Wb by ring]
    refine Sem.seq' (R₁ := fun y => y = x3) ⟨by simp [Op.regs, nsLook], ?_, hx3, by norm_num [nsLook]⟩
      fun σ₃ hσ₃ => ?_
    · simp only [nsLook, okOps, Op.ok, Op.sem, vupd_apply]
      have hTF1 : TF ≠ 1 := by omega
      simp only [hkey2, y83, y86, Int.toNat_natCast, hTF1, false_and, if_false, true_and,
        Nat.reduceEqDiff, ↓reduceIte, yTF, j2]
      repeat' apply And.intro
      all_goals first
        | trivial
        | omega
        | (apply wlV hVW; rw [abs_le]; constructor <;> omega)
        | (apply wlV hVW; rw [abs_le]; constructor <;> push_cast <;> linarith)
        | (apply wlV hVW; split_ifs <;> norm_num <;> omega)
    rw [hσ₃]
    have v84 : x3 1 84 = if (key + D).toNat ∈ nsMarked (σ ZT) m3 D k then 1 else 0 := by
      rw [l84, y86, hkey2, y83, Int.toNat_natCast, yTF, j2]
    have x3_82 : x3 1 82 = key + D := by rw [l82, hkey2, y83]
    have x3reg : ∀ r, r ≠ 82 → r ≠ 84 → x3 1 r = σ₂ 1 r := lreg
    have x3TF : ∀ i, x3 TF i = x TF i := fun i => by rw [lfr TF i (by omega), yTF]

    have regs3 : ∀ r, r ∉ nsScr → x3 1 r = σ 1 r := fun r hr => by
      have h1 : r ∉ dlScr := fun h => hr (by
        clear * - h; revert h; simp only [dlScr, nsScr, List.mem_cons, List.not_mem_nil, or_false]; omega)
      have h2 : r ∉ [60, 61, 62, 63, 64, 65, 66, 68, 69] := fun h => hr (by
        clear * - h; revert h; simp only [nsScr, List.mem_cons, List.not_mem_nil, or_false]; omega)
      rw [x3reg r (fun h => hr (by subst h; decide)) (fun h => hr (by subst h; decide)), dreg r h1,
        sreg r h2, j4 r hr]
    have fr3 : ∀ t i, t ≠ 1 → t ≠ TF → t ≠ SF → x3 t i = σ t i := fun t i ht h2 h3 => by
      rw [lfr t i ht, dfr t i ht, if_neg (fun h => h3 h.1), sfr t i ht, j3 t i ht h2 h3]

    have x3_85 : x3 1 85 = x 1 85 := by
      rw [x3reg 85 (by decide) (by decide), dreg 85 (by decide), sreg 85 (by decide)]
    have x3_80 : x3 1 80 = x 1 80 := by rw [x3reg 80 (by decide) (by decide), y80]
    have x3_81 : x3 1 81 = x 1 81 := by rw [x3reg 81 (by decide) (by decide), y81]
    have x3_11 : x3 1 11 = 1 := by rw [x3reg 11 (by decide) (by decide), y11]
    have x3_86 : x3 1 86 = TF := by rw [x3reg 86 (by decide) (by decide), y86]
    have hkU : (3 * U K Wb : ℝ) - U K Wb = 2 * U K Wb := by ring
    refine ⟨by norm_num, wlV hVW (by rw [v84]; split_ifs <;> simp <;> omega), fun hpos => ?_,
      fun hneg => ?_⟩
    · have hin : (key + D).toNat ∈ nsMarked (σ ZT) m3 D k := by
        by_contra h; rw [v84, if_neg h] at hpos; exact lt_irrefl _ hpos
      refine ⟨by simp, trivial, ⟨⟨?_, fun i => ?_, fr3, regs3⟩, ?_, ?_, ?_⟩, by simp; linarith⟩
      · simp only [runOps]; rw [nsMarked_succ, Finset.insert_eq_of_mem hin, x3_85, j1]
      · simp only [runOps]; rw [nsMarked_succ, Finset.insert_eq_of_mem hin, x3TF, j2]
      · simp only [runOps]; exact x3_80
      · simp only [runOps]; exact x3_81
      · simp only [runOps]; exact x3_11
    · have hnin : (key + D).toNat ∉ nsMarked (σ ZT) m3 D k := by
        intro h; rw [v84, if_pos h] at hneg; norm_num at hneg
      have hT1 : (x3 1 86).toNat ≠ 1 := by rw [x3_86]; simp; omega
      obtain ⟨m85, mreg, mfr⟩ := nsMark_run (low := low) x3 hT1
      rw [hkU]
      refine ⟨by simp [Op.regs, nsMark], ?_, ⟨⟨?_, fun i => ?_, fun t i ht h2 h3 => ?_,
        fun r hr => ?_⟩, ?_, ?_, ?_⟩, by norm_num [nsMark]⟩
      · simp only [nsMark, okOps, Op.ok, Op.sem]
        rw [vupd_reg_ne _ _ _ _ (by decide), vupd_reg_ne _ _ _ _ (by decide),
          vupd_reg_ne _ _ _ _ (by decide), x3_85, j1, x3_11, x3_86, x3_82]
        have hc2 : (nsMarked (σ ZT) m3 D k).card ≤ 2 ^ m3 := hcard.trans hk.le
        repeat' apply And.intro
        all_goals first
          | trivial
          | omega
          | (apply wlV hVW; rw [abs_le]; constructor <;> push_cast <;> omega)
          | (apply wlV hVW; rw [abs_le]; constructor <;> push_cast <;> linarith)
      · rw [m85, x3_85, j1, x3_11, nsMarked_succ, Finset.card_insert_of_notMem hnin]; push_cast; ring
      · rw [mfr TF i (by omega), x3_86, x3_82, nsMarked_succ, ← hkdef, x3TF, j2]
        by_cases h : i = (key + D).toNat
        · simp [h, x3_11, Finset.mem_insert, Int.toNat_natCast]
        · simp [h, x3_11, Finset.mem_insert, Int.toNat_natCast]
      · rw [mfr t i ht, x3_86, if_neg (fun h => h2 (by rw [h.1]; simp)), fr3 t i ht h2 h3]
      · rw [mreg r (fun h => hr (by subst h; decide)), regs3 r hr]
      · rw [mreg 80 (by decide), x3_80]
      · rw [mreg 81 (by decide), x3_81]
      · rw [mreg 11 (by decide), x3_11]

end NS

end VM
end SubsetSumPartialMatch.SubsetSum


