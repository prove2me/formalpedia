-- Prove2me | solution 1 for OptORAM.optorama_step_reb
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-12T18:31:43.943987+00:00
-- url     : https://prove2.me/submissions/51328608-7ad5-4728-bd10-6f617e8a16fe

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_fb.hex_11.Def_OblivHT2
import Definitions.hex_fb.hex_27.Def_OblivCircuit
import Definitions.hex_50.hex_15.Def_OptCompact
import Definitions.hex_23.hex_dd.Def_GirvingAKS_Seiferas
import Definitions.hex_42.hex_01.Def_OptShuffle
import Definitions.hex_6e.hex_7f.Def_OblivHT
import Definitions.hex_e5.hex_1f.Def_OptORAMMachine
import Definitions.hex_da.hex_49.Def_OptORAMWorld
import Definitions.hex_50.hex_85.Def_OptORAMBridge
import Definitions.hex_7c.hex_f2.Def_OptORAMReb
import Theorems.hex_84.hex_4d.Thm_OptORAM_optorama_reb_generic
import Theorems.hex_de.hex_84.Thm_OptORAM_optorama_reb_merge
set_option autoImplicit false
set_option autoImplicit false
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ}
variable {σ : Type}
theorem cnt_append (p q : List (LIns σ w)) : cnt (p ++ q) = cnt p + cnt q := by
  induction p with
  | nil => simp [cnt]
  | cons i p ih => cases i <;> simp only [List.cons_append, cnt, ih] <;> omega
theorem arr_length (m : Mem w) (base len : ℕ) : (arr m base len).length = len := by
  simp [arr]
theorem arr_getElem (m : Mem w) (base len j : ℕ) (hj : j < (arr m base len).length) :
    (arr m base len)[j] = entAt m base j := by
  simp [arr]
theorem cnt_probes (base len b : ℕ) : cnt (probes (w := w) base len b) = b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [probes, probe, cnt, ih]
theorem cnt_srch (base len nb : ℕ) : cnt (srch (w := w) base len nb) = nb + 3 := by
  simp [srch, cnt, cnt_append, cnt_probes, fetch]
end Headline.Dict
end
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ}
theorem cnt_mSteps (a la b lb d t : ℕ) : cnt (mSteps (w := w) a la b lb d t) = 6 * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [mSteps, cnt_append, ih]
    simp [mStep, emitW, rdH, cnt]; ring
theorem cnt_mergeP (a la b lb d : ℕ) :
    cnt (mergeP (w := w) a la b lb d) = 6 + 6 * (la + lb) := by
  simp only [mergeP, cnt_append, cnt_mSteps]
  simp [mInit, rdX, rdY, cnt]
end Headline.Dict
end
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ}
theorem sA_eq (i : ℕ) : sA i = lA i + 3 * 2 ^ i := rfl
theorem lA_succ (i : ℕ) : lA (i + 1) = sA i + 3 * 2 ^ i := by
  have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  simp only [lA, sA, pow_succ]; omega
theorem lA_mono {i j : ℕ} (h : i ≤ j) : lA i ≤ lA j := by
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
  simp only [lA]; omega
theorem sA_lt_lA_succ (i : ℕ) : sA i < lA (i + 1) := by
  have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  rw [lA_succ]; omega
theorem sA_le_lA {i j : ℕ} (h : i < j) : sA i ≤ lA j :=
  le_trans (le_of_lt (sA_lt_lA_succ i)) (lA_mono h)
def AgreeL (m m' : Mem w) (n i : ℕ) : Prop :=
  ∀ j, i ≤ j → j < i + n → ∀ x, lA j ≤ x → x < sA j → m x = m' x
theorem arr_congr {m m' : Mem w} {base len : ℕ}
    (h : ∀ x, base ≤ x → x < base + 3 * len → m x = m' x) : arr m base len = arr m' base len := by
  simp only [arr]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  funext c
  simp only [entAt]
  apply h <;> have := c.isLt <;> omega
theorem AgreeL.tail {m m' : Mem w} {n i : ℕ} (h : AgreeL m m' (n + 1) i) : AgreeL m m' n (i + 1) :=
  fun j h1 h2 => h j (by omega) (by omega)
theorem AgreeL.level {m m' : Mem w} {n i : ℕ} (h : AgreeL m m' (n + 1) i) :
    arr m (lA i) (2 ^ i) = arr m' (lA i) (2 ^ i) :=
  arr_congr fun x h1 h2 => h i le_rfl (by omega) x h1 (by rw [sA_eq]; exact h2)
theorem viewL_congr {m m' : Mem w} : ∀ (n i c : ℕ), AgreeL m m' n i → viewL m n i c = viewL m' n i c
  | 0, _, _, _ => rfl
  | n + 1, i, c, h => by
    simp only [viewL, h.level, viewL_congr n (i + 1) (c / 2) h.tail]
theorem cnt_lookL : ∀ (n i c : ℕ), cnt (lookL (w := w) n i c) = lkc n i
  | 0, _, _ => rfl
  | n + 1, i, c => by
    simp only [lookL, cnt_append, cnt_srch, cnt_lookL n (i + 1) (c / 2), lkc]; try omega
theorem cnt_lookupP (lv c bB nB nbB : ℕ) :
    cnt (lookupP (w := w) lv c bB nB nbB) = lkc lv 0 + (nbB + 3) := by
  simp only [lookupP, cnt, cnt_append, cnt_lookL, cnt_srch]
theorem cnt_insP : ∀ (n i c : ℕ), cnt (insP (w := w) n i c) = icnt n i c
  | 0, _, _ => rfl
  | n + 1, i, c => by
    simp only [insP, icnt]
    split_ifs
    · rw [cnt_append, cnt_mergeP, cnt_insP n (i + 1) (c / 2)]
    · rw [copyP, cnt_mergeP]; ring
theorem cnt_insertP (lv c : ℕ) : cnt (insertP (w := w) lv c) = 3 + icnt lv 0 c := by
  simp only [insertP, cnt_append, cnt_insP]
  simp [insW, cnt]
theorem lkc_le : ∀ (n i : ℕ), lkc n i ≤ n * (i + n + 4)
  | 0, _ => by simp [lkc]
  | n + 1, i => by
    have := lkc_le n (i + 1)
    simp only [lkc]
    nlinarith
end Headline.Dict
end
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ} {σ : Type}
theorem two_pow_succ' (i : ℕ) : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ]; omega
theorem arr_succ (m : Mem w) (b n : ℕ) : arr m b (n + 1) = entAt m b 0 :: arr m (b + 3) n := by
  simp only [arr, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  funext c
  simp only [Function.comp_apply, entAt]
  congr 1; simp only [Nat.succ_eq_add_one]; ring
theorem icnt_succ_le : ∀ (n i c : ℕ), icnt n (i + 1) c ≤ 2 * icnt n i c
  | 0, _, _ => by simp [icnt]
  | n + 1, i, c => by
    have ih := icnt_succ_le n (i + 1) (c / 2)
    have e := two_pow_succ' i
    simp only [icnt]
    split_ifs <;> omega
theorem icnt_even (n d : ℕ) : icnt (n + 1) 0 (2 * d) = 12 := by
  simp [icnt]
theorem icnt_odd (n d : ℕ) : icnt (n + 1) 0 (2 * d + 1) = 18 + icnt n 1 d := by
  simp only [icnt]
  rw [if_pos (by omega), show (2 * d + 1) / 2 = d by omega]
  simp
theorem sum_icnt_pairs (n : ℕ) : ∀ D : ℕ,
    ∑ c ∈ Finset.range (2 * D), icnt (n + 1) 0 c = 30 * D + ∑ d ∈ Finset.range D, icnt n 1 d := by
  intro D
  induction D with
  | zero => simp
  | succ D ih =>
    rw [show 2 * (D + 1) = 2 * D + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, icnt_even, icnt_odd]
    ring
theorem sum_icnt_le : ∀ (n C : ℕ), ∑ c ∈ Finset.range C, icnt n 0 c ≤ 30 * n * C
  | 0, C => by simp [icnt]
  | n + 1, C => by
    have hsh : ∀ D, ∑ d ∈ Finset.range D, icnt n 1 d ≤ 2 * (30 * n * D) := by
      intro D
      calc ∑ d ∈ Finset.range D, icnt n 1 d ≤ ∑ d ∈ Finset.range D, 2 * icnt n 0 d :=
            Finset.sum_le_sum fun d _ => icnt_succ_le n 0 d
        _ = 2 * ∑ d ∈ Finset.range D, icnt n 0 d := by rw [Finset.mul_sum]
        _ ≤ 2 * (30 * n * D) := by have := sum_icnt_le n D; omega
    obtain ⟨D, rfl | rfl⟩ := Nat.even_or_odd' C
    · rw [sum_icnt_pairs]
      have := hsh D
      nlinarith
    · rw [Finset.sum_range_succ, sum_icnt_pairs, icnt_even]
      have := hsh D
      nlinarith
end Headline.Dict
end
section
namespace OblivRAMLib
open OblivRAM
variable {w K N : ℕ}
theorem close_zero_eq {α : Type*} {p q : PMF α} (h : Close p q 0) : p = q := by
  ext x
  have hx := h {x}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hx
  have : (p x).toReal = (q x).toReal := by
    have := abs_nonpos_iff.mp hx; linarith
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top p x) (PMF.apply_ne_top q x)).mp this
theorem realRun_succ (M : Machine w K) (fuel : ℕ) (O : Oracle w) (A : Adversary w N) (T : ℕ)
    (r : Regs w K) (m : Mem w) (h : Hist w) :
    realRun M fuel O A (T + 1) r m h =
      (M.run O fuel (setIn r (A h).encode) m).bind fun
        | none => PMF.pure none
        | some (r', mem', tr) => realRun M fuel O A T r' mem' (h ++ [(r' 0, tr)]) := rfl
theorem mem_support_realRun_succ (M : Machine w K) (fuel : ℕ) (O : Oracle w) (A : Adversary w N)
    (T : ℕ) (r : Regs w K) (m : Mem w) (h h' : Hist w) :
    some h' ∈ (realRun M fuel O A (T + 1) r m h).support ↔
      ∃ r' m' tr, some (r', m', tr) ∈ (M.run O fuel (setIn r (A h).encode) m).support ∧
        some h' ∈ (realRun M fuel O A T r' m' (h ++ [(r' 0, tr)])).support := by
  rw [realRun_succ, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨x, hx, hx'⟩
    rcases x with _ | ⟨r', m', tr⟩
    · simp at hx'
    · exact ⟨r', m', tr, hx, hx'⟩
  · rintro ⟨r', m', tr, hx, hx'⟩
    exact ⟨_, hx, hx'⟩
theorem mem_support_realRun_zero (M : Machine w K) (fuel : ℕ) (O : Oracle w) (A : Adversary w N)
    (r : Regs w K) (m : Mem w) (h : Hist w) (x : Option (Hist w)) :
    x ∈ (realRun M fuel O A 0 r m h).support ↔ x = some h := by
  simp [realRun]
theorem prefix_of_mem_support_realRun (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (A : Adversary w N) : ∀ (T : ℕ) (r : Regs w K) (m : Mem w) (h h' : Hist w),
      some h' ∈ (realRun M fuel O A T r m h).support → h <+: h' ∧ h'.length = h.length + T := by
  intro T
  induction T with
  | zero => intro r m h h' hh; rw [mem_support_realRun_zero] at hh; cases hh; simp
  | succ T ih =>
    intro r m h h' hh
    obtain ⟨r', m', tr, -, hh⟩ := (mem_support_realRun_succ _ _ _ _ _ _ _ _ _).mp hh
    obtain ⟨h1, h2⟩ := ih _ _ _ _ hh
    refine ⟨(List.prefix_append _ _).trans h1, ?_⟩
    simp at h2; omega
theorem mem_support_realExp (M : Machine w K) (fuel : ℕ) (A : Adversary w N) (T : ℕ)
    (x : Option (Hist w)) :
    x ∈ (realExp M fuel A T).support ↔
      ∃ O, x ∈ (realRun M fuel O A T (fun _ => Word.zero w) (fun _ => Word.zero w) []).support := by
  simp [realExp]
end OblivRAMLib
end
section
set_option autoImplicit false
namespace Headline.PExec
open OblivRAM Headline.Dict
variable {w : ℕ} {σ : Type}
theorem allSt_append {P Q R : σ → Prop} : ∀ (p q : List (LIns σ w)) (s : σ),
    AllSt P R p s → (∀ t, R t → AllSt P Q q t) → AllSt P Q (p ++ q) s := by
  intro p
  induction p with
  | nil => intro q s h hq; exact hq s h
  | cons i p ih =>
    intro q s h hq
    cases i with
    | rd a u => exact ⟨h.1, fun v => ih q _ (h.2 v) hq⟩
    | wr a v u => exact ⟨h.1, ih q _ h.2 hq⟩
    | up u => exact ⟨h.1, ih q _ h.2 hq⟩
theorem allSt_of_pres {I : σ → Prop} : ∀ (p : List (LIns σ w)), (∀ i ∈ p, IPres I i) →
    ∀ s, I s → AllSt I I p s := by
  intro p
  induction p with
  | nil => intro _ s hs; exact hs
  | cons i p ih =>
    intro hp s hs
    have hi := hp i (by simp)
    have hp' : ∀ j ∈ p, IPres I j := fun j hj => hp j (by simp [hj])
    cases i with
    | rd a u => exact ⟨hs, fun v => ih hp' _ (hi s v hs)⟩
    | wr a v u => exact ⟨hs, ih hp' _ (hi s hs)⟩
    | up u => exact ⟨hs, ih hp' _ (hi s hs)⟩
theorem pres_probe {B base len b : ℕ} (hl : len ≤ B) : IPres (Bd B) (probe (w := w) base len b) := by
  intro s v h
  dsimp only
  split_ifs with hc
  · exact ⟨h.1, by simp only; have := Nat.one_le_two_pow (n := b); omega, h.2.2⟩
  · exact h
theorem pres_probes {B base len : ℕ} (hl : len ≤ B) :
    ∀ (b : ℕ), ∀ i ∈ probes (w := w) base len b, IPres (Bd B) i := by
  intro b
  induction b with
  | zero => intro i hi; simp [probes] at hi
  | succ b ih =>
    intro i hi
    simp only [probes, List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact pres_probe hl
    · exact ih i hi
theorem bd_accum {B len : ℕ} (s : DS w) (h : Bd B s) : Bd B (accum len s) := by
  unfold accum; split_ifs
  · exact h
  · exact h
theorem pres_fetch {B base len : ℕ} : ∀ i ∈ fetch (w := w) base len, IPres (Bd B) i := by
  intro i hi
  simp only [fetch, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · intro s v h; exact h
  · intro s v h; exact h
  · intro s v h; exact bd_accum _ h
theorem pres_srch {B base len nb : ℕ} (hl : len ≤ B) :
    ∀ i ∈ srch (w := w) base len nb, IPres (Bd B) i := by
  intro i hi
  simp only [srch, List.mem_cons, List.mem_append] at hi
  rcases hi with rfl | hi | hi
  · intro s h; exact ⟨h.1, Nat.zero_le _, h.2.2⟩
  · exact pres_probes hl nb i hi
  · exact pres_fetch i hi
theorem pres_lookL {B : ℕ} : ∀ (n i c : ℕ), 2 ^ (i + n) ≤ B →
    ∀ x ∈ lookL (w := w) n i c, IPres (Bd B) x := by
  intro n
  induction n with
  | zero => intro i c _ x hx; simp [lookL] at hx
  | succ n ih =>
    intro i c hB x hx
    simp only [lookL, List.mem_append] at hx
    rcases hx with hx | hx
    · refine pres_srch ?_ x hx
      have : 2 ^ i ≤ 2 ^ (i + (n + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      split_ifs <;> omega
    · exact ih (i + 1) (c / 2) (by rw [show i + 1 + n = i + (n + 1) by omega]; exact hB) x hx
theorem allSt_lookupP {B lv c bB nB nbB : ℕ} (hlv : 2 ^ lv ≤ B) (hnB : nB ≤ B) (s : DS w)
    (h : Bd B s) : AllSt (Bd B) (Bd B) (lookupP lv c bB nB nbB) s := by
  refine allSt_of_pres _ (fun x hx => ?_) s h
  simp only [lookupP, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hx | hx
  · intro t ht; exact ht
  · exact pres_lookL lv 0 c (by simpa using hlv) x hx
  · exact pres_srch hnB x hx
theorem advS_kpj (la lb : ℕ) (s : DS w) :
    (advS la lb s).key = s.key ∧ (advS la lb s).pos + (advS la lb s).j = s.pos + s.j + 1 := by
  unfold advS; split_ifs <;> simp <;> omega
theorem rdH_kpj (c : Fin 3) (s : DS w) (v : Word w) :
    (if s.fl then { s with hx := Function.update s.hx c v }
      else { s with hy := Function.update s.hy c v }).key = s.key ∧
    (if s.fl then { s with hx := Function.update s.hx c v }
      else { s with hy := Function.update s.hy c v }).pos = s.pos ∧
    (if s.fl then { s with hx := Function.update s.hx c v }
      else { s with hy := Function.update s.hy c v }).j = s.j := by
  split_ifs <;> simp
theorem allSt_mStep {B a la b lb d : ℕ} (t : DS w) (hk : t.key < 2 ^ w)
    (hpj : t.pos + t.j + 1 ≤ B) :
    AllSt (Bd B) (fun t' => t'.key = t.key ∧ t'.pos + t'.j = t.pos + t.j + 1)
      (mStep a la b lb d) t := by
  have h0 : Bd B t := ⟨hk, by omega, by omega⟩
  obtain ⟨e1, e2⟩ := advS_kpj la lb t
  have h1 : Bd B (advS la lb t) := ⟨by rw [e1]; exact hk, by omega, by omega⟩
  simp only [mStep, emitW, rdH, AllSt, id]
  refine ⟨h0, h0, h0, h0, h1, fun v1 => ?_⟩
  obtain ⟨k1, p1, j1⟩ := rdH_kpj 0 (advS la lb t) v1
  refine ⟨⟨by rw [k1, e1]; exact hk, by rw [p1]; exact h1.2.1, by rw [j1]; exact h1.2.2⟩,
    fun v2 => ?_⟩
  obtain ⟨k2, p2, j2⟩ := rdH_kpj 1 _ v2
  refine ⟨⟨by rw [k2, k1, e1]; exact hk, by rw [p2, p1]; exact h1.2.1,
    by rw [j2, j1]; exact h1.2.2⟩, fun v3 => ?_⟩
  obtain ⟨k3, p3, j3⟩ := rdH_kpj 2 _ v3
  exact ⟨by rw [k3, k2, k1, e1], by rw [p3, j3, p2, j2, p1, j1, e2]⟩
theorem allSt_mSteps {B a la b lb d : ℕ} (hL : la + lb ≤ B) : ∀ (T : ℕ) (t : DS w),
    t.key < 2 ^ w → t.pos + t.j + T ≤ la + lb → AllSt (Bd B) (Bd B) (mSteps a la b lb d T) t := by
  intro T
  induction T with
  | zero =>
    intro t hk hpj
    exact ⟨hk, by omega, by omega⟩
  | succ T ih =>
    intro t hk hpj
    simp only [mSteps]
    refine allSt_append _ _ t (allSt_mStep t hk (by omega)) fun t' ht' => ih t' ?_ ?_
    · rw [ht'.1]; exact hk
    · omega
theorem allSt_mergeP {B a la b lb d : ℕ} (hL : la + lb ≤ B) (s : DS w) (h : Bd B s) :
    AllSt (Bd B) (Bd B) (mergeP a la b lb d) s := by
  simp only [mergeP]
  refine allSt_append (R := fun t : DS w => t.key = s.key ∧ t.pos = 0 ∧ t.j = 0) _ _ s ?_
    fun t ht => allSt_mSteps hL (la + lb) t (by rw [ht.1]; exact h.1)
      (by rw [ht.2.1, ht.2.2]; omega)
  have b0 : ∀ t : DS w, t.key = s.key → Bd B { t with pos := 0, j := 0 } :=
    fun t ht => ⟨by simp only; rw [ht]; exact h.1, Nat.zero_le _, Nat.zero_le _⟩
  simp only [mInit, rdX, rdY, AllSt]
  exact ⟨h, b0 s rfl, fun _ => ⟨b0 s rfl, fun _ => ⟨b0 s rfl, fun _ => ⟨b0 s rfl,
    fun _ => ⟨b0 s rfl, fun _ => ⟨b0 s rfl, fun _ => by simp⟩⟩⟩⟩⟩⟩
theorem allSt_insP {B : ℕ} : ∀ (n i c : ℕ), 2 ^ (i + n) ≤ B → ∀ s : DS w, Bd B s →
    AllSt (Bd B) (Bd B) (insP n i c) s := by
  intro n
  induction n with
  | zero => intro i c _ s h; exact h
  | succ n ih =>
    intro i c hB s h
    have h2 : 2 ^ i + 2 ^ i ≤ B := by
      have : 2 ^ (i + 1) ≤ 2 ^ (i + (n + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at this; omega
    simp only [insP]
    split_ifs
    · exact allSt_append _ _ s (allSt_mergeP h2 s h) fun t ht =>
        ih (i + 1) (c / 2) (by rw [show i + 1 + n = i + (n + 1) by omega]; exact hB) t ht
    · exact allSt_mergeP (by omega) s h
theorem allSt_insertP {B lv c : ℕ} (hlv : 2 ^ lv ≤ B) (s : DS w) (h : Bd B s) :
    AllSt (Bd B) (Bd B) (insertP lv c) s := by
  simp only [insertP, insW]
  refine allSt_append _ _ s ?_ fun t ht => allSt_insP lv 0 c (by simpa using hlv) t ht
  exact ⟨h, h, h, h⟩
end Headline.PExec
end
section
namespace PerfORAM.Circ
open OblivCircuit
variable {W : Type}
theorem renC_sample {c : Circuit W} {M : ℕ} (h : c.MaxSample M) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).MaxSample M := by
  intro g hg; simp only [renC, List.mem_map] at hg; obtain ⟨g', hg', rfl⟩ := hg; exact h g' hg'
end PerfORAM.Circ
end
section
set_option autoImplicit false
namespace Headline.Frame
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop Headline.Flat Headline.Seg Headline.Access
variable {w : ℕ}
section lev
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w)
def OutC (x : ℕ) : Prop :=
  ∀ j < a.L, (x < a.cbase j ∨ a.cbase j + a.cSp j ≤ x) ∧ (x < a.csb j ∨ a.csb j + 990 ≤ x)
end lev
end Headline.Frame
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall
section circ
open PerfORAM.EmbedR
theorem apply_frame {W : Type} (g : OblivCircuit.Gate W) (S : ℕ → Prop) (hS : ∀ i, ¬ S (g.addr i))
    (ρ : Fin g.m) (m m' : ℕ → W) (h : ∀ a, ¬ S a → m a = m' a) :
    (∀ a, ¬ S a → g.apply m ρ a = g.apply m' ρ a) ∧ ∀ a, S a → g.apply m ρ a = m a := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · unfold OblivCircuit.Gate.apply
    by_cases hex : ∃ i, g.addr i = a
    · simp only [dif_pos hex]
      have e : (fun i => m (g.addr i)) = fun i => m' (g.addr i) := funext fun i => h _ (hS i)
      rw [e]
    · simp only [dif_neg hex]; exact h a ha
  · unfold OblivCircuit.Gate.apply
    have hex : ¬ ∃ i, g.addr i = a := fun ⟨i, hi⟩ => hS i (hi ▸ ha)
    simp only [dif_neg hex]
theorem run_frame {W : Type} (S : ℕ → Prop) : ∀ (c : OblivCircuit.Circuit W), (∀ g ∈ c, ∀ i, ¬ S (g.addr i)) →
    ∀ (t : OblivCircuit.Circuit.Tape c) (m m' : ℕ → W), (∀ a, ¬ S a → m a = m' a) →
      (∀ a, ¬ S a → OblivCircuit.Circuit.run c t m a = OblivCircuit.Circuit.run c t m' a) ∧
        ∀ a, S a → OblivCircuit.Circuit.run c t m a = m a
  | [], _, _, _, _, h => ⟨h, fun _ _ => rfl⟩
  | g :: c, hc, t, m, m', h => by
    have hg := apply_frame g S (hc g (by simp)) t.1 m m' h
    have ih := run_frame S c (fun g' hg' => hc g' (List.mem_cons_of_mem _ hg')) t.2 _ _ hg.1
    refine ⟨ih.1, fun a ha => ?_⟩
    show OblivCircuit.Circuit.run c t.2 (g.apply m t.1) a = m a
    rw [ih.2 a ha, hg.2 a ha]
end circ
end Headline.PRun
end
section
set_option autoImplicit false
namespace Headline.DView
open OblivRAM OblivRAMLib OblivRAMLib.Machine OblivHT OblivHT2 CombX.Wrap CombX.CallGe Headline.Regmap Headline.GCall Headline.Dict Headline.CCall Headline.Seg Headline.Access Headline.Frame Headline.DOp Headline.DOpP
variable {w : ℕ}
theorem val_ofNat {t : ℕ} (h : t < 2 ^ w) : (Word.ofNat w t).val = t := by
  simp only [Word.ofNat]; exact Nat.mod_eq_of_lt h
theorem stampE_0 (e : Ent w) : stampE e 0 = e 0 := by unfold stampE; split_ifs <;> rfl
theorem key_stampE (e : Ent w) : key (stampE e) = key e := by unfold key; rw [stampE_0]
theorem key_of_find {l : List (Ent w)} {k : ℕ} {e : Ent w} (h : l.find? (fk k) = some e) :
    key e = k := by
  have := List.find?_some h
  simpa [fk] using this
theorem find_isSome_of_mem {l : List (Ent w)} {k : ℕ} {e : Ent w} (he : e ∈ l) (hk : key e = k) :
    ∃ e', l.find? (fk k) = some e' := by
  cases h : l.find? (fk k) with
  | some e' => exact ⟨e', rfl⟩
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd (by simp [fk, hk]) (h e he)
end Headline.DView
end
section
set_option autoImplicit false
namespace Headline.Contr
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.Access Headline.Rebuild Headline.DView
variable {w : ℕ}
theorem mem_filter_real {e : Ent w} {B : List (Ent w)} (he : key e < 2 ^ w - 1) :
    e ∈ B.filter realE ↔ e ∈ B := by
  simp [List.mem_filter, realE, he]
end Headline.Contr
end
section
namespace OptCompactLib
open OblivCircuit
section Basic
variable {W : Type}
noncomputable def runD : Circuit W → (ℕ → W) → (ℕ → W)
  | [], mem => mem
  | g :: c, mem => runD c (g.apply mem ⟨0, g.m_pos⟩)
theorem run_eq_runD : ∀ (c : Circuit W), c.Deterministic → ∀ t mem,
    c.run t mem = runD c mem
  | [], _, _, _ => rfl
  | g :: c, h, t, mem => by
    have hg : g.m = 1 := h g (by simp)
    have ht : t.1 = ⟨0, g.m_pos⟩ := Fin.ext (by have := t.1.2; omega)
    show Circuit.run c t.2 (g.apply mem t.1) = runD c (g.apply mem ⟨0, g.m_pos⟩)
    rw [ht]
    exact run_eq_runD c (fun g' hg' => h g' (by simp [hg'])) t.2 _
theorem runD_append : ∀ (c₁ c₂ : Circuit W) mem, runD (c₁ ++ c₂) mem = runD c₂ (runD c₁ mem)
  | [], _, _ => rfl
  | g :: c, c₂, mem => runD_append c c₂ _
theorem cost_append (c₁ c₂ : Circuit W) :
    Circuit.cost (c₁ ++ c₂) = Circuit.cost c₁ + Circuit.cost c₂ := by
  simp [Circuit.cost]
theorem cost_nil : Circuit.cost ([] : Circuit W) = 0 := rfl
theorem det_append {c₁ c₂ : Circuit W} (h₁ : Circuit.Deterministic c₁)
    (h₂ : Circuit.Deterministic c₂) : Circuit.Deterministic (c₁ ++ c₂) := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h
theorem arity_append {c₁ c₂ : Circuit W} {K : ℕ} (h₁ : Circuit.MaxArity c₁ K)
    (h₂ : Circuit.MaxArity c₂ K) : Circuit.MaxArity (c₁ ++ c₂) K := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h
theorem det_nil : Circuit.Deterministic ([] : Circuit W) := fun _ h => by simp at h
theorem arity_nil (K : ℕ) : Circuit.MaxArity ([] : Circuit W) K := fun _ h => by simp at h
theorem cost_seqC : ∀ (cs : List (Circuit W)),
    Circuit.cost (seqC cs) = (cs.map Circuit.cost).sum
  | [] => rfl
  | c :: cs => by
    simp only [seqC, List.flatten_cons, List.map_cons, List.sum_cons]
    rw [cost_append]; rw [← cost_seqC cs]; rfl
theorem det_seqC (cs : List (Circuit W)) (h : ∀ c ∈ cs, Circuit.Deterministic c) :
    Circuit.Deterministic (seqC cs) := by
  intro g hg
  obtain ⟨c, hc, hgc⟩ := List.mem_flatten.1 hg
  exact h c hc g hgc
theorem arity_seqC (cs : List (Circuit W)) {K : ℕ} (h : ∀ c ∈ cs, Circuit.MaxArity c K) :
    Circuit.MaxArity (seqC cs) K := by
  intro g hg
  obtain ⟨c, hc, hgc⟩ := List.mem_flatten.1 hg
  exact h c hc g hgc
theorem cost_seqC_le (cs : List (Circuit W)) (B : ℕ) (h : ∀ c ∈ cs, Circuit.cost c ≤ B) :
    Circuit.cost (seqC cs) ≤ cs.length * B := by
  rw [cost_seqC]
  have := List.sum_le_card_nsmul (cs.map Circuit.cost) B (by simpa using h)
  simpa using this
end Basic
section GateOf
variable {W : Type} [Inhabited W]
def restrictL (L : List ℕ) (mem : ℕ → W) : ℕ → W := fun a => if a ∈ L then mem a else default
theorem apply_gateOf (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) (mem : ℕ → W) ρ :
    (gateOf L hL G).apply mem ρ = fun x => if x ∈ L then G (restrictL L mem) x else mem x := by
  funext x
  unfold Gate.apply
  have hext : (fun a => if h : a ∈ L then (fun i => mem (L.get i))
      ⟨L.idxOf a, List.idxOf_lt_length_iff.2 h⟩ else default) = restrictL L mem := by
    funext a; unfold restrictL
    by_cases h : a ∈ L
    · simp only [h, dite_true, if_true, List.get_eq_getElem]
      rw [List.getElem_idxOf]
    · simp [h]
  by_cases hx : ∃ i, (gateOf L hL G).addr i = x
  · rw [dif_pos hx]
    have hspec := Classical.choose_spec hx
    have hxL : x ∈ L := by
      obtain ⟨i, hi⟩ := hx; rw [← hi]; exact List.get_mem L i
    rw [if_pos hxL]
    refine Eq.trans (congrArg (G _) hspec) ?_
    exact congrArg (fun F => G F x) hext
  · rw [dif_neg hx]
    have hxL : x ∉ L := by
      intro hxL; apply hx
      obtain ⟨i, hi⟩ := List.get_of_mem hxL
      exact ⟨i, hi⟩
    rw [if_neg hxL]
theorem runD_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) (mem : ℕ → W) :
    runD (opC L hL G) mem = fun x => if x ∈ L then G (restrictL L mem) x else mem x := by
  simp only [opC, runD]; rw [apply_gateOf]
theorem cost_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) :
    Circuit.cost (opC L hL G) = L.length := by simp [opC, Circuit.cost, gateOf]
theorem det_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) :
    Circuit.Deterministic (opC L hL G) := by
  intro g hg; simp [opC] at hg; subst hg; rfl
theorem arity_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) {K : ℕ}
    (hK : L.length ≤ K) : Circuit.MaxArity (opC L hL G) K := by
  intro g hg; simp [opC] at hg; subst hg; exact hK
theorem runD_opC_of_reads (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W))
    (hG : ∀ mem x, x ∈ L → G (restrictL L mem) x = G mem x) (mem : ℕ → W) :
    runD (opC L hL G) mem = fun x => if x ∈ L then G mem x else mem x := by
  rw [runD_opC]; funext x; split_ifs with h
  · exact hG mem x h
  · rfl
theorem cswapG_reads (L ctrl : List ℕ) (P : List W → Bool) (a b : ℕ)
    (hc : ∀ c ∈ ctrl, c ∈ L) (ha : a ∈ L) (hb : b ∈ L) (mem : ℕ → W) (x : ℕ) (hx : x ∈ L) :
    cswapG ctrl P a b (restrictL L mem) x = cswapG ctrl P a b mem x := by
  have hmap : ctrl.map (restrictL L mem) = ctrl.map mem := by
    apply List.map_congr_left; intro c hcm; simp [restrictL, hc c hcm]
  unfold cswapG; rw [hmap]
  simp only [restrictL, ha, hb, hx, if_true]
theorem runD_cswapC (L : List ℕ) (hL : L.Nodup) (ctrl : List ℕ) (P : List W → Bool) (a b : ℕ)
    (hc : ∀ c ∈ ctrl, c ∈ L) (ha : a ∈ L) (hb : b ∈ L) (mem : ℕ → W) :
    runD (cswapC L hL ctrl P a b) mem = cswapG ctrl P a b mem := by
  unfold cswapC
  rw [runD_opC_of_reads L hL _ (fun m x hx => cswapG_reads L ctrl P a b hc ha hb m x hx)]
  funext x; split_ifs with hx
  · rfl
  · unfold cswapG
    have h1 : x ≠ a := fun h => hx (h ▸ ha)
    have h2 : x ≠ b := fun h => hx (h ▸ hb)
    simp [h1, h2]
end GateOf
end OptCompactLib
end
section
namespace OptCompactLib
open OblivCircuit
section Layout
variable {W : Type}
def lay {s : ℕ} (hs : 0 < s) (M : ℕ → Fin s → W) : ℕ → W := fun a => M (a / s) ⟨a % s, Nat.mod_lt _ hs⟩
def unlay (s : ℕ) (mem : ℕ → W) : ℕ → Fin s → W := fun r j => mem (s * r + j)
theorem lay_apply {s : ℕ} (hs : 0 < s) (M : ℕ → Fin s → W) (r : ℕ) (j : Fin s) :
    lay hs M (s * r + j) = M r j := by
  unfold lay
  have h1 : (s * r + j) / s = r := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt j.2]; simp
  have h2 : (s * r + j) % s = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
  congr 1
  · exact Fin.ext h2
theorem lay_unlay {s : ℕ} (hs : 0 < s) (mem : ℕ → W) : lay hs (unlay s mem) = mem := by
  funext a; unfold lay unlay; simp only; rw [Nat.div_add_mod]
end Layout
section Swap
variable {W : Type}
theorem divmod_rec {s : ℕ} (hs : 0 < s) (r : ℕ) (j : Fin s) :
    (s * r + j) / s = r ∧ (s * r + j) % s = j := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt j.2]; simp
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
def swapCells (a b : ℕ) (mem : ℕ → W) : ℕ → W := fun x =>
  if x = a then mem b else if x = b then mem a else mem x
def swapWord {s : ℕ} (i k : ℕ) (j : Fin s) (M : ℕ → Fin s → W) : ℕ → Fin s → W := fun r j' =>
  if j' = j ∧ r = i then M k j else if j' = j ∧ r = k then M i j else M r j'
theorem swapCells_lay {s : ℕ} (hs : 0 < s) (M : ℕ → Fin s → W) (i k : ℕ) (hik : i ≠ k)
    (j : Fin s) : swapCells (s * i + j) (s * k + j) (lay hs M) = lay hs (swapWord i k j M) := by
  rw [← lay_unlay hs (swapCells (s * i + j) (s * k + j) (lay hs M))]
  congr 1
  funext r j'
  unfold unlay swapCells swapWord
  have key : ∀ r' (j'' : Fin s), s * r + j' = s * r' + j'' ↔ r = r' ∧ j' = j'' := by
    intro r' j''
    constructor
    · intro h
      have h1 : (s * r + j') / s = (s * r' + j'') / s := by rw [h]
      have h2 : (s * r + j') % s = (s * r' + j'') % s := by rw [h]
      rw [(divmod_rec hs r j').1, (divmod_rec hs r' j'').1] at h1
      rw [(divmod_rec hs r j').2, (divmod_rec hs r' j'').2] at h2
      exact ⟨by omega, Fin.ext h2⟩
    · rintro ⟨rfl, rfl⟩; rfl
  by_cases h1 : r = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp only [lay_apply, if_true, and_self]
  · by_cases h2 : r = k ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := h2
      have : ¬ (s * r + j' = s * i + j') := fun h => hik ((key i j').1 h).1.symm
      simp only [this, if_false, lay_apply, if_true, and_self]
      simp [hik.symm]
    · have e1 : ¬ (s * r + j' = s * i + j) := fun h => h1 ((key i j).1 h)
      have e2 : ¬ (s * r + j' = s * k + j) := fun h => h2 ((key k j).1 h)
      rw [if_neg e1, if_neg e2, lay_apply]
      rw [if_neg (fun h => h1 ⟨h.2, h.1⟩), if_neg (fun h => h2 ⟨h.2, h.1⟩)]
def swapWords {s : ℕ} (i k : ℕ) (js : List (Fin s)) (M : ℕ → Fin s → W) : ℕ → Fin s → W :=
  js.foldl (fun M j => swapWord i k j M) M
theorem swapWords_apply {s : ℕ} (i k : ℕ) (hik : i ≠ k) :
    ∀ (js : List (Fin s)), js.Nodup → ∀ (M : ℕ → Fin s → W) r j',
    swapWords i k js M r j' =
      if j' ∈ js ∧ r = i then M k j' else if j' ∈ js ∧ r = k then M i j' else M r j'
  | [], _, M, r, j' => by simp [swapWords]
  | j :: js, hnd, M, r, j' => by
    have hj : j ∉ js := (List.nodup_cons.1 hnd).1
    have ih := swapWords_apply i k hik js (List.nodup_cons.1 hnd).2
    show swapWords i k js (swapWord i k j M) r j' = _
    rw [ih]
    unfold swapWord
    by_cases hj' : j' = j
    · subst hj'; simp [hj]
    · by_cases hm : j' ∈ js <;> by_cases hr : r = i <;> by_cases hr2 : r = k <;>
        simp_all [Ne.symm hik]
theorem swapWords_all {s : ℕ} (i k : ℕ) (hik : i ≠ k) (js : List (Fin s)) (hnd : js.Nodup)
    (hall : ∀ j, j ∈ js) (M : ℕ → Fin s → W) :
    swapWords i k js M = M ∘ Equiv.swap i k := by
  funext r j'
  rw [swapWords_apply i k hik js hnd]
  simp only [hall, true_and, Function.comp]
  by_cases hr : r = i
  · subst hr; simp
  · by_cases hr2 : r = k
    · subst hr2; simp [hr]
    · rw [Equiv.swap_apply_of_ne_of_ne hr hr2]; simp [hr, hr2]
end Swap
section RecSwap
variable {w : ℕ}
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_wordSwapC_le (s i k : ℕ) (P : Word w → Word w → Bool) (j : ℕ) :
    Circuit.cost (wordSwapC (w := w) s i k P j) ≤ 4 := by
  unfold wordSwapC; split_ifs
  · unfold cswapC; rw [cost_opC]; unfold cellsJ; split_ifs <;> simp
  · simp [cost_nil]
theorem cost_recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) :
    Circuit.cost (recSwapC (w := w) s i k P) ≤ 4 * s := by
  unfold recSwapC
  have := cost_seqC_le ((List.finRange s).reverse.map (fun j : Fin s => wordSwapC (w := w) s i k P j.val)) 4 (by
    intro c hc; simp only [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc
    exact cost_wordSwapC_le s i k P j)
  rw [List.length_map, List.length_reverse, List.length_finRange] at this; linarith
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) :
    Circuit.Deterministic (recSwapC (w := w) s i k P) := by
  unfold recSwapC; apply det_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc
  unfold wordSwapC; split_ifs
  · exact det_opC _ _ _
  · exact det_nil
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) :
    Circuit.MaxArity (recSwapC (w := w) s i k P) 4 := by
  unfold recSwapC; apply arity_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc
  unfold wordSwapC; split_ifs
  · apply arity_opC; unfold cellsJ; split_ifs <;> simp
  · exact arity_nil _
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem runD_wordSwapC {s : ℕ} (hs : 0 < s) (i k : ℕ) (hik : i ≠ k) (P : Word w → Word w → Bool)
    (j : Fin s) (M : ℕ → Rec w s) :
    runD (wordSwapC s i k P j) (lay hs M) =
      lay hs (if P (M i ⟨0, hs⟩) (M k ⟨0, hs⟩) then swapWord i k j M else M) := by
  unfold wordSwapC
  rw [dif_pos ⟨hik, j.2⟩]
  rw [runD_cswapC]
  · unfold cswapG
    have hc : ([s * i, s * k].map (lay hs M)) = [M i ⟨0, hs⟩, M k ⟨0, hs⟩] := by
      simp only [List.map_cons, List.map_nil]
      have e1 := lay_apply hs M i ⟨0, hs⟩; have e2 := lay_apply hs M k ⟨0, hs⟩
      simp only [Nat.add_zero] at e1 e2; rw [e1, e2]
    rw [hc]
    simp only [pred2, List.getD_cons_zero, List.getD_cons_succ]
    split_ifs with hP
    · rw [← swapCells_lay hs M i k hik j]; rfl
    · rfl
  · intro c hc; unfold cellsJ; split_ifs <;> simp at hc ⊢ <;> omega
  · unfold cellsJ; split_ifs with h0 <;> simp [h0]
  · unfold cellsJ; split_ifs with h0 <;> simp [h0]
theorem runD_recSwapC {s : ℕ} (hs : 0 < s) (i k : ℕ) (hik : i ≠ k) (P : Word w → Word w → Bool)
    (M : ℕ → Rec w s) :
    runD (recSwapC s i k P) (lay hs M) =
      lay hs (if P (M i ⟨0, hs⟩) (M k ⟨0, hs⟩) then M ∘ Equiv.swap i k else M) := by
  have gen : ∀ (js : List (Fin s)), js.Nodup → (∀ j ∈ js.dropLast, j.val ≠ 0) →
      ∀ M : ℕ → Rec w s,
      runD (seqC (js.map (fun j : Fin s => wordSwapC s i k P j.val))) (lay hs M) =
        lay hs (if P (M i ⟨0, hs⟩) (M k ⟨0, hs⟩) then swapWords i k js M else M) := by
    intro js
    induction js with
    | nil => intro _ _ M; split_ifs <;> rfl
    | cons j js ih =>
      intro hnd hnz M
      simp only [List.map_cons, seqC, List.flatten_cons]
      rw [runD_append]
      rw [runD_wordSwapC hs i k hik P j M]
      have ih' := ih (List.nodup_cons.1 hnd).2
      by_cases hP : P (M i ⟨0, hs⟩) (M k ⟨0, hs⟩)
      · rw [if_pos hP]
        cases js with
        | nil =>
          simp only [List.map_nil]
          show lay hs (swapWord i k j M) = _
          rw [if_pos hP]; rfl
        | cons j2 js2 =>
          have hj0 : j.val ≠ 0 := hnz j (by simp)
          have hnz' : ∀ j' ∈ (j2 :: js2).dropLast, j'.val ≠ 0 := by
            intro j' hj'; apply hnz; simp only [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hj'
          have := ih' hnz' (swapWord i k j M)
          unfold seqC at this; rw [this]
          have h0 : ∀ r, swapWord i k j M r ⟨0, hs⟩ = M r ⟨0, hs⟩ := by
            intro r; unfold swapWord
            have : (⟨0, hs⟩ : Fin s) ≠ j := fun h => hj0 (congrArg Fin.val h).symm
            simp [this]
          rw [h0, h0, if_pos hP, if_pos hP]
          rfl
      · rw [if_neg hP]
        cases js with
        | nil => simp only [List.map_nil]; rw [if_neg hP]; rfl
        | cons j2 js2 =>
          have hnz' : ∀ j' ∈ (j2 :: js2).dropLast, j'.val ≠ 0 := by
            intro j' hj'; apply hnz; simp only [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hj'
          have := ih' hnz' M
          unfold seqC at this; rw [this, if_neg hP, if_neg hP]
  unfold recSwapC
  rw [gen (List.finRange s).reverse (List.nodup_reverse.2 (List.nodup_finRange s))]
  · split_ifs with hP
    · congr 1
      exact swapWords_all i k hik _ (List.nodup_reverse.2 (List.nodup_finRange s))
        (fun j => by simp) M
    · rfl
  · intro j hj
    rw [List.dropLast_reverse] at hj
    simp only [List.mem_reverse] at hj
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [List.finRange_succ, List.tail_cons] at hj
    simp only [List.mem_map] at hj
    obtain ⟨a, -, rfl⟩ := hj
    simp
end RecSwap
end OptCompactLib
end
section
namespace OptCompactLib
open OblivCircuit OptCompact
section SortNet
variable {w s n : ℕ}
def recAct (hs : 0 < s) (key : Word w → ℕ) (c : Comparator n) (y : Fin n → Rec w s) :
    Fin n → Rec w s :=
  if key (header hs (y c.j)) < key (header hs (y c.i)) then y ∘ Equiv.swap c.i c.j else y
def tauOf (c : Comparator n) (k : Fin n → ℕ) : Equiv.Perm (Fin n) :=
  if k c.j < k c.i then Equiv.swap c.i c.j else 1
def permOf : List (Comparator n) → (Fin n → ℕ) → Equiv.Perm (Fin n)
  | [], _ => 1
  | c :: cs, k => tauOf c k * permOf cs (k ∘ tauOf c k)
theorem fold_recAct_eq (hs : 0 < s) (key : Word w → ℕ) :
    ∀ (cs : List (Comparator n)) (y : Fin n → Rec w s),
    cs.foldl (fun y c => recAct hs key c y) y =
      y ∘ permOf cs (fun i => key (header hs (y i)))
  | [], y => by simp [permOf]
  | c :: cs, y => by
    simp only [List.foldl_cons, permOf]
    set k : Fin n → ℕ := fun i => key (header hs (y i)) with hk
    have hτ : recAct hs key c y = y ∘ tauOf c k := by
      unfold recAct tauOf; split_ifs <;> simp_all
    rw [hτ, fold_recAct_eq hs key cs]
    have : (fun i => key (header hs ((y ∘ ⇑(tauOf c k)) i))) = k ∘ tauOf c k := rfl
    rw [this, Equiv.Perm.coe_mul]; rfl
theorem keys_fold_recAct (hs : 0 < s) (key : Word w → ℕ) :
    ∀ (cs : List (Comparator n)) (y : Fin n → Rec w s),
    (fun i => key (header hs ((cs.foldl (fun y c => recAct hs key c y) y) i))) =
      cs.foldl (fun acc c => c.apply acc) (fun i => key (header hs (y i)))
  | [], y => rfl
  | c :: cs, y => by
    simp only [List.foldl_cons]
    rw [keys_fold_recAct hs key cs]
    congr 1
    funext t
    unfold recAct Comparator.apply
    have hij : c.i ≠ c.j := ne_of_lt c.h
    split_ifs with h1 h2 h3 h2 h3
    · subst h2; simp [Equiv.swap_apply_left]; omega
    · subst h3; simp [Equiv.swap_apply_right]; omega
    · simp [Equiv.swap_apply_of_ne_of_ne h2 h3]
    · subst h2; simp; omega
    · subst h3; simp; omega
    · rfl
theorem cost_netC_le (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit.cost (netC (w := w) s key cs) ≤ cs.length * (4 * s) := by
  unfold netC
  have := cost_seqC_le (cs.map (compC (w := w) s key)) (4 * s) (by
    intro c hc; simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc
    exact cost_recSwapC _ _ _ _)
  simpa using this
theorem det_netC (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit.Deterministic (netC (w := w) s key cs) := by
  unfold netC; apply det_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc; exact det_recSwapC _ _ _ _
theorem arity_netC (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit.MaxArity (netC (w := w) s key cs) 4 := by
  unfold netC; apply arity_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc; exact arity_recSwapC _ _ _ _
theorem MaxArity.mono {W : Type} {c : Circuit W} {K K' : ℕ} (h : Circuit.MaxArity c K)
    (hK : K ≤ K') : Circuit.MaxArity c K' := fun g hg => (h g hg).trans hK
end SortNet
end OptCompactLib
end
section
namespace OptShuffleAux
open OblivCircuit
variable {W : Type}
def tapeAppend : (c₁ c₂ : Circuit W) → Circuit.Tape (c₁ ++ c₂) ≃ c₁.Tape × c₂.Tape
  | [], c₂ => (Equiv.punitProd _).symm
  | g :: c₁, c₂ =>
      ((Equiv.refl (Fin g.m)).prodCongr (tapeAppend c₁ c₂)).trans
        (Equiv.prodAssoc _ _ _).symm
theorem run_append : (c₁ c₂ : Circuit W) → (t : Circuit.Tape (c₁ ++ c₂)) → (mem : ℕ → W) →
    Circuit.run (c₁ ++ c₂) t mem =
      Circuit.run c₂ (tapeAppend c₁ c₂ t).2 (Circuit.run c₁ (tapeAppend c₁ c₂ t).1 mem)
  | [], c₂, t, mem => rfl
  | g :: c₁, c₂, t, mem => by
      show Circuit.run (c₁ ++ c₂) t.2 (g.apply mem t.1) = _
      rw [run_append c₁ c₂ t.2]
      rfl
theorem Gate.apply_of_not_mem (g : Gate W) (mem : ℕ → W) (ρ : Fin g.m) (a : ℕ)
    (ha : ∀ i, g.addr i ≠ a) : g.apply mem ρ a = mem a := by
  unfold Gate.apply
  have : ¬ ∃ i, g.addr i = a := fun ⟨i, hi⟩ => ha i hi
  simp only [this, dite_false]
theorem Gate.apply_addr (g : Gate W) (mem : ℕ → W) (ρ : Fin g.m) (i : Fin g.k) :
    g.apply mem ρ (g.addr i) = g.f (fun j => mem (g.addr j)) ρ i := by
  unfold Gate.apply
  have h : ∃ j, g.addr j = g.addr i := ⟨i, rfl⟩
  simp only [h, dite_true]
  congr 1
  exact g.addr_inj (Classical.choose_spec h)
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
instance tape_nonempty {W : Type} : (c : Circuit W) → Nonempty (Circuit.Tape c)
  | [] => ⟨PUnit.unit⟩
  | g :: c => by
      haveI := tape_nonempty c
      haveI : Nonempty (Fin g.m) := ⟨⟨0, g.m_pos⟩⟩
      exact inferInstanceAs (Nonempty (Fin g.m × Circuit.Tape c))
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
variable {W : Type}
theorem shiftC_cost (c : Circuit W) (d : ℕ) : (shiftC c d).cost = c.cost := by
  simp [shiftC, Circuit.cost, Function.comp_def, shiftGate]
theorem shiftGate_apply_low (g : Gate W) (d : ℕ) (mem : ℕ → W) (ρ : Fin (shiftGate g d).m)
    (a : ℕ) (ha : a < d) : (shiftGate g d).apply mem ρ a = mem a := by
  apply Gate.apply_of_not_mem
  intro i; simp only [shiftGate]; omega
theorem shiftGate_apply_high (g : Gate W) (d : ℕ) (mem : ℕ → W) (ρ : Fin (shiftGate g d).m)
    (b : ℕ) : (shiftGate g d).apply mem ρ (b + d) = g.apply (fun b => mem (b + d)) ρ b := by
  by_cases h : ∃ i, g.addr i = b
  · obtain ⟨i, rfl⟩ := h
    have e1 := Gate.apply_addr (shiftGate g d) mem ρ i
    have e2 := Gate.apply_addr g (fun b => mem (b + d)) ρ i
    exact e1.trans e2.symm
  · rw [Gate.apply_of_not_mem g _ ρ b (fun i hi => h ⟨i, hi⟩)]
    apply Gate.apply_of_not_mem
    intro i hi
    exact h ⟨i, by simpa [shiftGate] using hi⟩
end OptShuffleAux
end
section
namespace OblivRAMLib.CExt
open OblivCircuit OptCompact OptCompactLib
section Pass
variable {W : Type} [Inhabited W]
theorem runD_cellC (g : CG W) (mem : ℕ → W) :
    runD (cellC g) mem = Function.update mem g.t (g.φ (mem g.t) (g.src.map mem)) := by
  unfold cellC; rw [runD_opC]; funext x
  have hr : ∀ a ∈ g.t :: g.src, restrictL (g.t :: g.src).dedup mem a = mem a := by
    intro a ha; unfold restrictL; rw [if_pos (List.mem_dedup.2 ha)]
  have hsrc : g.src.map (restrictL (g.t :: g.src).dedup mem) = g.src.map mem :=
    List.map_congr_left (fun a ha => hr a (List.mem_cons_of_mem _ ha))
  rw [Function.update_apply]
  by_cases hx : x = g.t
  · subst hx
    rw [if_pos (List.mem_dedup.2 (by simp)), if_pos rfl, if_pos rfl, hsrc, hr _ (by simp)]
  · rw [if_neg hx]
    split_ifs with h
    · exact hr x (List.mem_dedup.1 h)
    · rfl
theorem cost_cellC (g : CG W) : Circuit.cost (cellC g) ≤ g.src.length + 1 := by
  unfold cellC; rw [cost_opC]
  have := (List.dedup_sublist (g.t :: g.src)).length_le
  simpa using this
theorem det_cellC (g : CG W) : Circuit.Deterministic (cellC g) := det_opC _ _ _
theorem arity_cellC (g : CG W) {K : ℕ} (hK : g.src.length + 1 ≤ K) :
    Circuit.MaxArity (cellC g) K := by
  apply arity_opC
  have := (List.dedup_sublist (g.t :: g.src)).length_le
  simp at this; omega
theorem runD_passC_cons (g : CG W) (gs : List (CG W)) (mem : ℕ → W) :
    runD (passC (g :: gs)) mem = runD (passC gs) (runD (cellC g) mem) := by
  simp only [passC, List.map_cons, seqC, List.flatten_cons]; rw [runD_append]
theorem passC_spec : ∀ (gs : List (CG W)), (gs.map CG.t).Nodup →
    (∀ g ∈ gs, ∀ h ∈ gs, g.t ∉ h.src) → ∀ mem : ℕ → W,
    (∀ a, a ∉ gs.map CG.t → runD (passC gs) mem a = mem a) ∧
    (∀ g ∈ gs, runD (passC gs) mem g.t = g.φ (mem g.t) (g.src.map mem))
  | [], _, _, _ => ⟨fun _ _ => rfl, fun _ h => by simp at h⟩
  | g :: gs, hT, hS, mem => by
    rw [List.map_cons, List.nodup_cons] at hT
    have ih := passC_spec gs hT.2 (fun a ha b hb => hS a (by simp [ha]) b (by simp [hb]))
      (Function.update mem g.t (g.φ (mem g.t) (g.src.map mem)))
    rw [runD_passC_cons, runD_cellC]
    constructor
    · intro a ha
      have ha1 : a ≠ g.t := fun e => ha (by simp [e])
      have ha2 : a ∉ gs.map CG.t := fun h => ha (List.mem_cons_of_mem _ h)
      rw [ih.1 a ha2, Function.update_apply, if_neg ha1]
    · intro h hh
      rcases List.mem_cons.1 hh with rfl | hh
      · rw [ih.1 h.t hT.1, Function.update_apply, if_pos rfl]
      · rw [ih.2 h hh]
        have hne : h.t ≠ g.t := fun e => hT.1 (e ▸ List.mem_map_of_mem hh)
        rw [Function.update_apply, if_neg hne]
        congr 1
        refine List.map_congr_left (fun a ha => ?_)
        rw [Function.update_apply, if_neg]
        intro e; subst e
        exact hS g (by simp) h (by simp [hh]) ha
theorem det_passC (gs : List (CG W)) : Circuit.Deterministic (passC gs) :=
  det_seqC _ (fun c hc => by
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 hc; exact det_cellC g)
theorem arity_passC (gs : List (CG W)) {K : ℕ} (hK : ∀ g ∈ gs, g.src.length + 1 ≤ K) :
    Circuit.MaxArity (passC gs) K :=
  arity_seqC _ (fun c hc => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc; exact arity_cellC g (hK g hg))
theorem cost_passC (gs : List (CG W)) {B : ℕ} (hB : ∀ g ∈ gs, g.src.length + 1 ≤ B) :
    Circuit.cost (passC gs) ≤ gs.length * B := by
  have := cost_seqC_le (gs.map cellC) B (fun c hc => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc; exact (cost_cellC g).trans (hB g hg))
  simpa [passC] using this
end Pass
section Shift
variable {W : Type}
theorem runD_shiftC (d : ℕ) : ∀ (c : Circuit W) (mem : ℕ → W),
    runD (OptShuffleAux.shiftC c d) mem =
      fun a => if a < d then mem a else runD c (fun b => mem (b + d)) (a - d)
  | [], mem => by
    funext a
    show mem a = if a < d then mem a else mem (a - d + d)
    split_ifs with h
    · rfl
    · rw [Nat.sub_add_cancel (by omega)]
  | g :: c, mem => by
    show runD (OptShuffleAux.shiftC c d)
      ((OptShuffleAux.shiftGate g d).apply mem ⟨0, g.m_pos⟩) = _
    rw [runD_shiftC d c]
    funext a
    split_ifs with ha
    · exact OptShuffleAux.shiftGate_apply_low g d mem ⟨0, g.m_pos⟩ a ha
    · show runD c (fun b => (OptShuffleAux.shiftGate g d).apply mem ⟨0, g.m_pos⟩ (b + d)) (a - d) =
        runD c (g.apply (fun b => mem (b + d)) ⟨0, g.m_pos⟩) (a - d)
      congr 2; funext b
      exact OptShuffleAux.shiftGate_apply_high g d mem ⟨0, g.m_pos⟩ b
theorem det_shiftC (d : ℕ) (c : Circuit W) (h : c.Deterministic) :
    (OptShuffleAux.shiftC c d).Deterministic := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact h g' hg'
theorem arity_shiftC (d : ℕ) (c : Circuit W) {K : ℕ} (h : c.MaxArity K) :
    (OptShuffleAux.shiftC c d).MaxArity K := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact h g' hg'
end Shift
section SortSec
variable {w : ℕ}
def extM {s N : ℕ} (y : Fin N → Rec w s) (R : ℕ → Rec w s) : ℕ → Rec w s :=
  fun r => if h : r < N then y ⟨r, h⟩ else R r
theorem extM_swap {s N : ℕ} (y : Fin N → Rec w s) (R : ℕ → Rec w s) (a b : Fin N) :
    extM y R ∘ Equiv.swap (a : ℕ) (b : ℕ) = extM (y ∘ Equiv.swap a b) R := by
  funext r
  simp only [Function.comp]
  by_cases ha : r = a
  · subst ha; simp [extM, Equiv.swap_apply_left]
  · by_cases hb : r = b
    · subst hb; simp [extM, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      unfold extM
      split_ifs with h
      · have ha' : (⟨r, h⟩ : Fin N) ≠ a := fun e => ha (congrArg Fin.val e ▸ rfl)
        have hb' : (⟨r, h⟩ : Fin N) ≠ b := fun e => hb (congrArg Fin.val e ▸ rfl)
        simp [Equiv.swap_apply_of_ne_of_ne ha' hb']
      · rfl
theorem runD_compC_ext {s N : ℕ} (hs : 0 < s) (key : Word w → ℕ) (c : Comparator N)
    (y : Fin N → Rec w s) (R : ℕ → Rec w s) :
    runD (compC s key c) (lay hs (extM y R)) = lay hs (extM (recAct hs key c y) R) := by
  unfold compC
  have hne : (c.i : ℕ) ≠ c.j := Nat.ne_of_lt c.h
  rw [runD_recSwapC hs _ _ hne]
  have e1 : extM y R c.i = y c.i := by simp [extM]
  have e2 : extM y R c.j = y c.j := by simp [extM]
  rw [e1, e2]
  unfold recAct header
  split_ifs with h1 h2 h2
  · rw [extM_swap]
  · simp at h1; omega
  · simp at h1; omega
  · rfl
theorem runD_netC_ext {s N : ℕ} (hs : 0 < s) (key : Word w → ℕ) (R : ℕ → Rec w s) :
    ∀ (cs : List (Comparator N)) (y : Fin N → Rec w s),
    runD (netC s key cs) (lay hs (extM y R)) =
      lay hs (extM (cs.foldl (fun y c => recAct hs key c y) y) R)
  | [], y => rfl
  | c :: cs, y => by
    unfold netC; simp only [List.map_cons, seqC, List.flatten_cons, List.foldl_cons]
    rw [runD_append, runD_compC_ext]
    exact runD_netC_ext hs key R cs _
end SortSec
end OblivRAMLib.CExt
end
section
namespace PerfORAM
open OblivCircuit Circ
theorem uniform_map_fst {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    (PMF.uniformOfFintype (A × B)).map Prod.fst = PMF.uniformOfFintype A := by
  classical
  ext a
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod]
  rw [Finset.sum_eq_single a]
  · simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
    rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), mul_one]
  · intro b _ hb; simp [Ne.symm hb]
  · simp
theorem map_uniform_equiv {A B C : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (e : A ≃ B) (F : B → C) :
    (PMF.uniformOfFintype A).map (F ∘ e) = (PMF.uniformOfFintype B).map F := by
  classical
  rw [← PMF.map_comp]
  congr 1
  ext b
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    have : b ≠ e a := fun h => ha (by rw [h]; simp)
    simp [this]
  · simp
end PerfORAM
end
section
namespace PerfORAM
open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt
variable {w : ℕ}
theorem det_sortS (s n d : ℕ) (key : Word w → ℕ) : (sortS s n d key).Deterministic :=
  det_shiftC d _ (det_netC _ _)
theorem arity_sortS (s n d : ℕ) (key : Word w → ℕ) : (sortS s n d key).MaxArity 8 :=
  arity_shiftC d _ (MaxArity.mono (arity_netC _ _) (by norm_num))
theorem cost_sortS (s n d : ℕ) (key : Word w → ℕ) :
    (sortS s n d key).cost ≤ 10 ^ 65 * s * n * Nat.clog 2 n := by
  unfold sortS; rw [OptShuffleAux.shiftC_cost]
  have h1 := cost_netC_le (w := w) (s := s) key (network n).comparators
  have h2 := network_size_le n
  unfold ComparatorNetwork.size at h2
  calc Circuit.cost (netC s key (network n).comparators)
      ≤ (network n).comparators.length * (4 * s) := h1
    _ ≤ 705 * 10 ^ 61 * n * Nat.clog 2 n * (4 * s) := Nat.mul_le_mul_right _ h2
    _ ≤ 10 ^ 65 * s * n * Nat.clog 2 n := by
      have : 705 * 10 ^ 61 * 4 ≤ 10 ^ 65 := by norm_num
      calc 705 * 10 ^ 61 * n * Nat.clog 2 n * (4 * s)
          = (705 * 10 ^ 61 * 4) * (s * n * Nat.clog 2 n) := by ring
        _ ≤ 10 ^ 65 * (s * n * Nat.clog 2 n) := Nat.mul_le_mul_right _ this
        _ = _ := by ring
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem netC_addr (s : ℕ) (key : Word w → ℕ) (n : ℕ) (hs : 0 < s) (cs : List (Comparator n)) :
    ∀ g ∈ netC s key cs, ∀ i, g.addr i < s * n := by
  intro g hg i
  simp only [netC, seqC, List.mem_flatten, List.mem_map] at hg
  obtain ⟨_, ⟨c, _, rfl⟩, hg⟩ := hg
  simp only [compC, recSwapC, seqC, List.mem_flatten, List.mem_map] at hg
  obtain ⟨_, ⟨j, _, rfl⟩, hg⟩ := hg
  unfold wordSwapC at hg
  split_ifs at hg with h
  · simp only [cswapC, opC, List.mem_singleton] at hg
    subst hg
    have hmem : ∀ a ∈ cellsJ s c.i c.j j.val, a < s * n := by
      intro a ha
      have hi := c.i.2; have hj := c.j.2; have hjs := j.2
      have e1 : s * c.i + j < s * n := by nlinarith
      have e2 : s * c.j + j < s * n := by nlinarith
      unfold cellsJ at ha
      split_ifs at ha <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha <;> omega
    exact hmem _ (List.get_mem _ _)
  · simp at hg
theorem addr_sortS (s n d : ℕ) (key : Word w → ℕ) (hs : 0 < s) :
    ∀ g ∈ sortS s n d key, ∀ i, d ≤ g.addr i ∧ g.addr i < d + s * n := by
  intro g hg i
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  have := netC_addr s key n hs _ g' hg' i
  simp [OptShuffleAux.shiftGate]; omega
theorem sortS_spec (s n d : ℕ) (hs : 0 < s) (key : Word w → ℕ) (mem : ℕ → Word w)
    (t : (sortS s n d key).Tape) :
    Circuit.run (sortS s n d key) t mem = writeRecs mem d (readRecs w s n d mem ∘
      permOf (network n).comparators (fun i => key (header hs (readRecs w s n d mem i)))) ∧
    Monotone (fun i => key (header hs ((readRecs w s n d mem ∘
      permOf (network n).comparators (fun i => key (header hs (readRecs w s n d mem i)))) i))) := by
  set R : ℕ → Rec w s := unlay s (fun b => mem (b + d)) with hRdef
  set y : Fin n → Rec w s := fun i => R i with hydef
  have hyR : extM y R = R := funext fun r => by unfold extM; split_ifs <;> rfl
  have hR : (fun b => mem (b + d)) = lay hs (extM y R) := by rw [hyR, lay_unlay]
  set cs := (network n).comparators
  have hy : readRecs w s n d mem = y := by
    funext i j; simp only [readRecs, hydef, hRdef, unlay]; congr 1; omega
  have hfold := fold_recAct_eq hs key cs y
  set F := cs.foldl (fun y c => recAct hs key c y) y with hF
  have hrun : Circuit.run (sortS s n d key) t mem =
      fun a => if a < d then mem a else lay hs (extM F R) (a - d) := by
    rw [run_eq_runD _ (det_sortS s n d key)]
    unfold sortS; rw [runD_shiftC, hR, runD_netC_ext]
  rw [hy]
  refine ⟨?_, ?_⟩
  · rw [hrun, ← hfold]
    funext a
    unfold writeRecs
    by_cases h1 : a < d
    · rw [if_pos h1, dif_neg (by omega)]
    rw [if_neg h1]
    by_cases h2 : d ≤ a ∧ a < d + s * n
    · rw [dif_pos h2]
      simp only [lay, extM]
      rw [dif_pos (by
        have := (Nat.div_lt_iff_lt_mul hs).2 (show a - d < n * s by rw [Nat.mul_comm]; omega)
        exact this)]
    · rw [dif_neg h2]
      simp only [lay, extM]
      rw [dif_neg (by
        intro hc
        have := Nat.div_mul_le_self (a - d) s
        have : s * n ≤ a - d := by omega
        have := (Nat.le_div_iff_mul_le hs).2 (show n * s ≤ a - d by rw [Nat.mul_comm]; exact this)
        omega)]
      simp only [hRdef, unlay]
      congr 1
      have := Nat.div_add_mod (a - d) s
      omega
  · have hk := keys_fold_recAct hs key cs y
    have hmono := network_sorts n ℕ (fun i => key (header hs (y i)))
    unfold ComparatorNetwork.exec at hmono
    intro a b hab
    have := hmono hab
    rw [← hk] at this
    rw [← hfold]
    exact this
end PerfORAM
end
section
set_option autoImplicit false
namespace OblivRAMLib.CkPos
open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt
def PosAr {W : Type} (c : Circuit W) : Prop := ∀ g ∈ c, 1 ≤ g.k
variable {W : Type}
theorem length_le_cost : ∀ c : Circuit W, PosAr c → c.length ≤ c.cost
  | [], _ => by simp
  | g :: c, h => by
    have h1 := h g (by simp)
    have h2 := length_le_cost c (fun g' hg' => h g' (by simp [hg']))
    simp only [List.length_cons, Circuit.cost, List.map_cons, List.sum_cons] at h2 ⊢
    omega
theorem pos_append {c₁ c₂ : Circuit W} (h₁ : PosAr c₁) (h₂ : PosAr c₂) : PosAr (c₁ ++ c₂) := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h
theorem pos_nil : PosAr ([] : Circuit W) := fun g hg => by simp at hg
theorem pos_seqC (cs : List (Circuit W)) (h : ∀ c ∈ cs, PosAr c) : PosAr (seqC cs) := by
  intro g hg
  simp only [seqC, List.mem_flatten] at hg
  obtain ⟨c, hc, hg⟩ := hg
  exact h c hc g hg
theorem pos_opC [Inhabited W] (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) (hne : L ≠ []) :
    PosAr (opC L hL G) := by
  intro g hg; simp [opC] at hg; subst hg
  simp only [gateOf]; exact List.length_pos_of_ne_nil hne
theorem pos_cellC [Inhabited W] (g : CG W) : PosAr (cellC g) := by
  unfold cellC; apply pos_opC
  intro h; have : g.t ∈ (g.t :: g.src).dedup := List.mem_dedup.2 (by simp)
  rw [h] at this; simp at this
theorem pos_passC [Inhabited W] (gs : List (CG W)) : PosAr (passC gs) := by
  unfold passC; apply pos_seqC; intro c hc
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hc; exact pos_cellC g
theorem pos_shiftC (d : ℕ) (c : Circuit W) (h : PosAr c) : PosAr (OptShuffleAux.shiftC c d) := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact h g' hg'
variable {w : ℕ}
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_netC (s : ℕ) (key : Word w → ℕ) {n : ℕ} (cs : List (Comparator n)) :
    PosAr (netC (w := w) s key cs) := by
  unfold netC; apply pos_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc
  unfold compC recSwapC; apply pos_seqC; intro c' hc'
  simp only [List.mem_map] at hc'; obtain ⟨j, -, rfl⟩ := hc'
  unfold wordSwapC; split_ifs
  · unfold cswapC; apply pos_opC; unfold cellsJ; split_ifs <;> simp
  · exact pos_nil
end OblivRAMLib.CkPos
end
section
set_option autoImplicit false
namespace Headline.CircC
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr
variable {w : ℕ}
def bpass : List (Ent w) → List (Ent w)
  | [] => []
  | x :: xs => match bpass xs with
    | [] => [x]
    | y :: ys => if sw x y then y :: x :: ys else x :: y :: ys
theorem bpass_perm : ∀ l : List (Ent w), (bpass l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => by
    have ih := bpass_perm xs
    simp only [bpass]
    split
    · rename_i h; rw [h] at ih; rw [List.Perm.eq_nil ih.symm]
    · rename_i y ys h
      rw [h] at ih
      split
      · exact (List.Perm.swap x y ys).trans (ih.cons x)
      · exact ih.cons x
theorem bpass_sorted : ∀ l : List (Ent w), Dict.Sorted l → Dict.Sorted (bpass l)
  | [] => fun _ => List.Pairwise.nil
  | x :: xs => fun hs => by
    unfold Dict.Sorted at hs ⊢
    rw [List.pairwise_cons] at hs
    have ih := bpass_sorted xs hs.2
    have hp := bpass_perm xs
    unfold Dict.Sorted at ih
    simp only [bpass]
    split
    · exact List.pairwise_singleton _ _
    · rename_i y ys h
      rw [h] at ih hp
      have hx : ∀ z ∈ y :: ys, key x ≤ key z := fun z hz => hs.1 z (hp.subset hz)
      split
      · rename_i hsw
        simp only [sw, decide_eq_true_eq] at hsw
        rw [List.pairwise_cons] at ih ⊢
        refine ⟨fun z hz => ?_, List.pairwise_cons.2 ⟨fun z hz => hx z (List.mem_cons_of_mem _ hz), ih.2⟩⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact le_of_eq hsw.1.symm
        · exact ih.1 z hz
      · exact List.pairwise_cons.2 ⟨hx, ih⟩
theorem bpass_first : ∀ l : List (Ent w), Dict.Sorted l → ∀ (k : ℕ) (e : Ent w),
    (bpass l).find? (fk k) = some e → ∀ e' ∈ l, key e' = k → tg e ≤ tg e'
  | [] => fun _ k e h => by simp [bpass] at h
  | x :: xs => fun hs k e hf e' he' hk => by
    have hs' := hs
    unfold Dict.Sorted at hs
    rw [List.pairwise_cons] at hs
    have ih := bpass_first xs hs.2
    have hp := bpass_perm xs
    have hso := bpass_sorted xs hs.2
    simp only [bpass] at hf
    split at hf
    · rename_i h
      rw [h] at hp
      have hxs : xs = [] := List.Perm.eq_nil hp.symm
      subst hxs
      rw [List.find?_cons] at hf
      have he : e' = x := by simpa using he'
      subst he
      split at hf
      · cases hf; exact le_rfl
      · simp at hf
    · rename_i y ys h
      rw [h] at hp hso ih
      unfold Dict.Sorted at hso
      rw [List.pairwise_cons] at hso
      have hyx : ∀ z ∈ xs, key z = key x → key y = key x := by
        intro z hz hzk
        have h1 : key x ≤ key y := hs.1 y (hp.subset List.mem_cons_self)
        rcases List.mem_cons.1 (hp.symm.subset hz) with rfl | hz'
        · exact hzk
        · have := hso.1 z hz'; omega
      split at hf
      · rename_i hsw
        simp only [sw, decide_eq_true_eq] at hsw
        rw [List.find?_cons] at hf
        by_cases hky : key y = k
        · have : fk k y = true := by simp [fk, hky]
          rw [this] at hf; cases hf
          rcases List.mem_cons.1 he' with rfl | he'
          · exact le_of_lt hsw.2
          · exact ih k e (by rw [List.find?_cons, this]) e' he' hk
        · have h1 : fk k y = false := by simp [fk, hky]
          have h2 : fk k x = false := by simp [fk]; omega
          rw [h1, List.find?_cons, h2] at hf
          rcases List.mem_cons.1 he' with rfl | he'
          · simp [fk] at h2; exact absurd hk h2
          · exact ih k e (by rw [List.find?_cons, h1]; exact hf) e' he' hk
      · rename_i hsw
        simp only [sw, decide_eq_true_eq, not_and, not_lt] at hsw
        rw [List.find?_cons] at hf
        by_cases hkx : key x = k
        · have : fk k x = true := by simp [fk, hkx]
          rw [this] at hf; cases hf
          rcases List.mem_cons.1 he' with rfl | he'
          · exact le_rfl
          · have hy := hyx e' he' (hk.trans hkx.symm)
            have hfy : (y :: ys).find? (fk k) = some y := by
              rw [List.find?_cons]; simp [fk, hy, hkx]
            exact (hsw hy.symm).trans (ih k y hfy e' he' hk)
        · have h2 : fk k x = false := by simp [fk, hkx]
          rw [h2] at hf
          rcases List.mem_cons.1 he' with rfl | he'
          · exact absurd hk hkx
          · exact ih k e hf e' he' hk
open OblivCircuit OptCompactLib
theorem mem_six {d x : ℕ} : x ∈ six d ↔ d ≤ x ∧ x < d + 6 := by
  simp only [six, List.mem_cons, List.mem_nil_iff, or_false]; omega
theorem cxG_out (d : ℕ) (mem : Mem w) (x : ℕ) (hx : x < d ∨ d + 6 ≤ x) : cxG d mem x = mem x := by
  unfold cxG
  split_ifs with h1
  · beta_reduce; rw [if_neg (by omega), if_neg (by omega)]
  · rfl
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem entAt_restr (d : ℕ) (mem : Mem w) (j : ℕ) (hj : j < 2) :
    entAt (restrictL (six d) mem) d j = entAt mem d j := by
  funext c
  simp only [entAt, restrictL]
  rw [if_pos (mem_six.2 (by have := c.2; omega))]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cxG_reads (d : ℕ) (mem : Mem w) (x : ℕ) (hx : x ∈ six d) :
    cxG d (restrictL (six d) mem) x = cxG d mem x := by
  have hx' := mem_six.1 hx
  unfold cxG
  rw [entAt_restr d mem 0 (by norm_num), entAt_restr d mem 1 (by norm_num)]
  split_ifs with h1
  · beta_reduce; simp only [restrictL, mem_six]; split_ifs <;> first | rfl | omega
  · simp only [restrictL, mem_six]; rw [if_pos hx']
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem runD_cxC (d : ℕ) (mem : Mem w) : runD (cxC d) mem = cxG d mem := by
  unfold cxC
  rw [runD_opC_of_reads _ _ _ (fun m x hx => cxG_reads d m x hx)]
  funext x; split_ifs with h
  · rfl
  · exact (cxG_out d mem x (by rw [mem_six] at h; omega)).symm
theorem entAt_cxG0 (d : ℕ) (mem : Mem w) :
    entAt (cxG d mem) d 0 = if sw (entAt mem d 0) (entAt mem d 1) then entAt mem d 1 else entAt mem d 0 := by
  unfold cxG
  split_ifs with h
  · funext c; simp only [entAt]; rw [if_pos (by have := c.2; omega)]; congr 1; omega
  · rfl
theorem entAt_cxG1 (d : ℕ) (mem : Mem w) :
    entAt (cxG d mem) (d + 3) 0 =
      if sw (entAt mem d 0) (entAt mem d 1) then entAt mem d 0 else entAt mem d 1 := by
  unfold cxG
  split_ifs with h
  · funext c; simp only [entAt]; rw [if_neg (by omega), if_pos (by have := c.2; omega)]; congr 1; omega
  · funext c; simp only [entAt]
theorem bpC_spec : ∀ (n d : ℕ) (mem : Mem w),
    (∀ x, x < d ∨ d + 3 * n ≤ x → runD (bpC d n) mem x = mem x) ∧
      arr (runD (bpC d n) mem) d n = bpass (arr mem d n)
  | 0, d, mem => ⟨fun _ _ => rfl, rfl⟩
  | 1, d, mem => ⟨fun _ _ => rfl, by simp [bpC, runD, arr, bpass]⟩
  | n + 2, d, mem => by
    obtain ⟨hf, ha⟩ := bpC_spec (n + 1) (d + 3) mem
    set m1 := runD (bpC (d + 3) (n + 1)) mem
    have hrun : runD (bpC d (n + 2)) mem = cxG d m1 := by
      simp only [bpC]; rw [runD_append, runD_cxC]
    rw [hrun]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [cxG_out d m1 x (by omega), hf x (by omega)]
    · have hx0 : entAt m1 d 0 = entAt mem d 0 := by
        funext c; simp only [entAt]; exact hf _ (by omega)
      have hy : entAt m1 d 1 = entAt m1 (d + 3) 0 := by funext c; simp only [entAt]
      rw [arr_succ, arr_succ mem, bpass, ← ha, arr_succ m1, arr_succ (cxG d m1)]
      have hrest : arr (cxG d m1) (d + 3 + 3) n = arr m1 (d + 3 + 3) n := by
        simp only [arr]; apply List.map_congr_left; intro j _; funext c
        simp only [entAt]; exact cxG_out d m1 _ (by omega)
      rw [hrest, entAt_cxG0, entAt_cxG1, hx0, ← hy]
      simp only [hy]
      split_ifs <;> rfl
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_bpC : ∀ (n d : ℕ), (bpC (w := w) d n).Deterministic
  | 0, _ => det_nil
  | 1, _ => det_nil
  | n + 2, d => det_append (det_bpC (n + 1) (d + 3)) (det_opC _ _ _)
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_bpC : ∀ (n d : ℕ), (bpC (w := w) d n).MaxArity 6
  | 0, _ => arity_nil 6
  | 1, _ => arity_nil 6
  | n + 2, d => arity_append (arity_bpC (n + 1) (d + 3)) (arity_opC _ _ _ (by simp [six]))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_bpC : ∀ (n d : ℕ), (bpC (w := w) d n).cost ≤ 6 * n
  | 0, _ => le_of_eq rfl
  | 1, _ => by simp [bpC, cost_nil]
  | n + 2, d => by
    simp only [bpC]; rw [cost_append, cxC, cost_opC]
    have := cost_bpC (n + 1) (d + 3); simp [six]; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem addr_bpC : ∀ (n d : ℕ), ∀ g ∈ bpC (w := w) d n, ∀ i, d ≤ g.addr i ∧ g.addr i < d + 3 * n
  | 0, _ => fun g hg => by simp [bpC] at hg
  | 1, _ => fun g hg => by simp [bpC] at hg
  | n + 2, d => fun g hg i => by
    simp only [bpC, List.mem_append] at hg
    rcases hg with hg | hg
    · have := addr_bpC (n + 1) (d + 3) g hg i; omega
    · simp only [cxC, opC, List.mem_singleton] at hg; subst hg
      have := mem_six.1 (List.get_mem (six d) i)
      simp only [gateOf]; omega
theorem dumW_val : (dumW (w := w)).val = 2 ^ w - 1 :=
  val_ofNat (by have := Nat.two_pow_pos w; omega)
def srec (b T : ℕ) (mem : Mem w) (p : ℕ) : Ent w :=
  ![if mem (b + 3 * p) = Word.ofNat w 1 then mem (b + 3 * p + 1) else dumW, Word.ofNat w T,
    mem (b + 3 * p + 2)]
theorem srec_shift (b T m q : ℕ) (mem : Mem w) : srec b T mem (m + q) = srec (b + 3 * m) T mem q := by
  unfold srec; rw [show b + 3 * (m + q) = b + 3 * m + 3 * q by ring]
theorem cpG_t (d2 n2 sc t m₁ src a : ℕ) : (cpG (w := w) d2 n2 sc t m₁ src a).t = src + a := by
  unfold cpG; split_ifs <;> rfl
theorem cpG_src (d2 n2 sc t m₁ m₂ src a : ℕ) (ha : a < 3 * (n2 + m₁ + m₂)) :
    ∀ x ∈ (cpG (w := w) d2 n2 sc t m₁ src a).src,
      (d2 ≤ x ∧ x < d2 + 3 * n2) ∨ (sc ≤ x ∧ x < sc + 3 * (m₁ + m₂)) := by
  intro x hx
  unfold cpG at hx
  split_ifs at hx with h1 h2 h3 <;> simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx <;> omega
theorem cpG_len (d2 n2 sc t m₁ src a : ℕ) : (cpG (w := w) d2 n2 sc t m₁ src a).src.length ≤ 2 := by
  unfold cpG; split_ifs <;> simp
theorem cpG_val (d2 n2 sc t m₁ src a : ℕ) (mem : Mem w) :
    (cpG (w := w) d2 n2 sc t m₁ src a).φ (mem (src + a)) ((cpG (w := w) d2 n2 sc t m₁ src a).src.map mem) =
      if a / 3 < n2 then mem (d2 + a)
      else srec sc (stTag t m₁ (a / 3 - n2)) mem (a / 3 - n2) ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩ := by
  unfold cpG
  split_ifs with h1 h2 h3
  · rfl
  · have : (⟨a % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 0 := Fin.ext h2
    rw [this]; simp [srec]
  · have : (⟨a % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 1 := Fin.ext h3
    rw [this]; simp [srec]
  · have : (⟨a % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 2 := Fin.ext (by simp; omega)
    rw [this]; simp [srec]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cpC_spec (d2 n2 sc t m₁ m₂ src : ℕ) (mem : Mem w)
    (h1 : d2 + 3 * n2 ≤ src ∨ src + 3 * (n2 + m₁ + m₂) ≤ d2)
    (h2 : sc + 3 * (m₁ + m₂) ≤ src ∨ src + 3 * (n2 + m₁ + m₂) ≤ sc) :
    (∀ x, x < src ∨ src + 3 * (n2 + m₁ + m₂) ≤ x → runD (cpC d2 n2 sc t m₁ m₂ src) mem x = mem x) ∧
      arr (runD (cpC d2 n2 sc t m₁ m₂ src) mem) src (n2 + m₁ + m₂) =
        arr mem d2 n2 ++ (List.range (m₁ + m₂)).map (fun p => srec sc (stTag t m₁ p) mem p) := by
  set gs := (List.range (3 * (n2 + m₁ + m₂))).map (cpG (w := w) d2 n2 sc t m₁ src)
  have hts : gs.map CExt.CG.t = (List.range (3 * (n2 + m₁ + m₂))).map (src + ·) := by
    simp only [gs, List.map_map]; apply List.map_congr_left; intro a _; exact cpG_t _ _ _ _ _ _ _
  have hT : (gs.map CExt.CG.t).Nodup := by
    rw [hts]; exact List.nodup_range.map (fun a b h => by simpa using h)
  have hS : ∀ g ∈ gs, ∀ h ∈ gs, g.t ∉ h.src := by
    intro g hg h hh hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hh
    rw [List.mem_range] at ha hb
    rw [cpG_t] at hm
    have := cpG_src d2 n2 sc t m₁ m₂ src b hb _ hm
    omega
  obtain ⟨hf, hv⟩ := CExt.passC_spec gs hT hS mem
  have hval : ∀ a < 3 * (n2 + m₁ + m₂), runD (CExt.passC gs) mem (src + a) =
      if a / 3 < n2 then mem (d2 + a)
      else srec sc (stTag t m₁ (a / 3 - n2)) mem (a / 3 - n2) ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩ := by
    intro a ha
    have := hv (cpG d2 n2 sc t m₁ src a) (List.mem_map.2 ⟨a, List.mem_range.2 ha, rfl⟩)
    rw [cpG_t] at this; rw [this, cpG_val]
  refine ⟨fun x hx => hf x ?_, ?_⟩
  · rw [hts]; intro hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    rw [List.mem_range] at ha; omega
  · show arr (runD (CExt.passC gs) mem) src (n2 + m₁ + m₂) = _
    rw [arr, show List.range (n2 + m₁ + m₂) = List.range (n2 + (m₁ + m₂)) by rw [Nat.add_assoc],
      List.range_add, List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
      funext c
      simp only [entAt]
      have hc := c.2
      rw [show src + 3 * j + ↑c = src + (3 * j + ↑c) by ring, hval (3 * j + c) (by omega), if_pos (by omega)]
      congr 1; omega
    · apply List.map_congr_left; intro p hp; rw [List.mem_range] at hp
      funext c
      simp only [Function.comp_apply, entAt]
      have hc := c.2
      rw [show src + 3 * (n2 + p) + ↑c = src + (3 * (n2 + p) + ↑c) by ring, hval (3 * (n2 + p) + c) (by omega),
        if_neg (by omega)]
      have e1 : (3 * (n2 + p) + c) / 3 - n2 = p := by omega
      have e2 : (⟨(3 * (n2 + p) + ↑c) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = c := Fin.ext (by simp)
      simp only [e1, e2]
theorem srec_cases (b T : ℕ) (mem : Mem w) (p : ℕ) :
    (decElem (fun j : Fin 3 => mem (b + 3 * p + j)) = none ∧ realE (srec b T mem p) = false) ∨
      ∃ k v, decElem (fun j : Fin 3 => mem (b + 3 * p + j)) = some (k, v) ∧
        srec b T mem p = DView.tagE T k v := by
  unfold decElem
  by_cases h : mem (b + 3 * p + ((0 : Fin 3) : ℕ)) = Word.ofNat w 1
  · right
    refine ⟨_, _, if_pos h, ?_⟩
    have h' : mem (b + 3 * p) = Word.ofNat w 1 := by simpa using h
    funext c; fin_cases c <;> simp [srec, DView.tagE, h']
  · left
    refine ⟨if_neg h, ?_⟩
    have h' : ¬ mem (b + 3 * p) = Word.ofNat w 1 := by simpa using h
    simp [srec, realE, key, h', dumW_val]
theorem filt_tg {m : ℕ} (b T : ℕ) (mem : Mem w) (g : ℕ → Ent w) (hg : ∀ p < m, g p = srec b T mem p)
    (l : List (Fin m)) :
    ((l.map fun p => g p.val).filter realE) =
      (l.filterMap fun p => ((readArrAt b m mem) p).map fun kv => DView.tagE T kv.1 kv.2).filter realE := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons, List.filterMap_cons, hg p p.2]
    rcases srec_cases b T mem p with ⟨h1, h2⟩ | ⟨k, v, h1, h2⟩
    · have : readArrAt b m mem p = none := h1
      rw [this, List.filter_cons, h2]; simpa using ih
    · have : readArrAt b m mem p = some (k, v) := h1
      rw [this, h2]; simp only [Option.map_some]
      rw [List.filter_cons, List.filter_cons, ih]
theorem sr_filter (sc t m₁ m₂ : ℕ) (mem : Mem w) :
    ((List.range (m₁ + m₂)).map (fun p => srec sc (stTag t m₁ p) mem p)).filter realE =
      (lvE t (readArrAt sc m₁ mem) (readArrAt (sc + 3 * m₁) m₂ mem)).filter realE := by
  rw [List.range_add, List.map_append, List.map_map, lvE, List.filter_append, List.filter_append]
  unfold tgE
  congr 1
  · rw [← List.map_coe_finRange_eq_range, List.map_map]
    exact filt_tg sc (8 * t + 1) mem (fun p => srec sc (stTag t m₁ p) mem p)
      (fun p hp => by simp [stTag, hp]) _
  · rw [← List.map_coe_finRange_eq_range, List.map_map]
    refine filt_tg (sc + 3 * m₁) (8 * t + 2) mem (fun q => srec sc (stTag t m₁ (m₁ + q)) mem (m₁ + q))
      (fun q _ => by rw [srec_shift]; simp [stTag]) _
theorem arr_writeRecs (mem : Mem w) (d n : ℕ) (y : Fin n → OblivCircuit.Rec w 3) :
    arr (PerfORAM.writeRecs mem d y) d n = List.ofFn y := by
  rw [List.ofFn_eq_map, arr, ← List.map_coe_finRange_eq_range, List.map_map]
  apply List.map_congr_left; intro i _
  funext c
  simp only [Function.comp_apply, entAt, PerfORAM.writeRecs]
  have hc := c.2; have hi := i.2
  rw [dif_pos ⟨by omega, by omega⟩]
  have e1 : (d + 3 * ↑i + ↑c - d) / 3 = i := by omega
  have e2 : (d + 3 * ↑i + ↑c - d) % 3 = c := by omega
  congr 1
  · exact Fin.ext e1
  · exact Fin.ext e2
theorem ofFn_readRecs (mem : Mem w) (d n : ℕ) :
    List.ofFn (OblivCircuit.readRecs w 3 n d mem) = arr mem d n := by
  rw [List.ofFn_eq_map, arr, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl
theorem tapeNE {W : Type} : ∀ c : Circuit W, Nonempty (Circuit.Tape c)
  | [] => ⟨PUnit.unit⟩
  | g :: c => let ⟨t⟩ := tapeNE c; ⟨(⟨0, g.m_pos⟩, t)⟩
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_cCc (d2 n2 sc t m₁ m₂ src : ℕ) : (cCc (w := w) d2 n2 sc t m₁ m₂ src).Deterministic :=
  det_append (CExt.det_passC _) (det_append (PerfORAM.det_sortS _ _ _ _) (det_bpC _ _))
structure CLay (d2 n2 sc m₁ m₂ src : ℕ) : Prop where
  h1 : d2 + 3 * n2 ≤ src ∨ src + 3 * (n2 + m₁ + m₂) ≤ d2
  h2 : sc + 3 * (m₁ + m₂) ≤ src ∨ src + 3 * (n2 + m₁ + m₂) ≤ sc
def SR (sc t m₁ m₂ : ℕ) (mem : Mem w) : List (Ent w) :=
  (List.range (m₁ + m₂)).map (fun p => srec sc (stTag t m₁ p) mem p)
section cc
variable (d2 n2 sc t m₁ m₂ src : ℕ) (hL : CLay d2 n2 sc m₁ m₂ src) (mem : Mem w)
  (tp : Circuit.Tape (cCc (w := w) d2 n2 sc t m₁ m₂ src))
include hL in
theorem cCc_run :
    (∀ x, x < src ∨ src + 3 * (n2 + m₁ + m₂) ≤ x →
      Circuit.run (cCc d2 n2 sc t m₁ m₂ src) tp mem x = mem x) ∧
    ∃ Y : List (Ent w), Dict.Sorted Y ∧ Y.Perm (arr mem d2 n2 ++ SR sc t m₁ m₂ mem) ∧
      arr (Circuit.run (cCc d2 n2 sc t m₁ m₂ src) tp mem) src (n2 + m₁ + m₂) = bpass Y := by
  rw [run_eq_runD _ (det_cCc d2 n2 sc t m₁ m₂ src), cCc, runD_append, runD_append]
  set N := n2 + m₁ + m₂
  obtain ⟨hf1, ha1⟩ := cpC_spec d2 n2 sc t m₁ m₂ src mem hL.h1 hL.h2
  set m1 := runD (cpC d2 n2 sc t m₁ m₂ src) mem
  obtain ⟨t'⟩ := tapeNE (PerfORAM.sortS (w := w) 3 N src (fun x => x.val))
  obtain ⟨hs1, hs2⟩ := PerfORAM.sortS_spec 3 N src (by norm_num) (fun x => x.val) m1 t'
  rw [run_eq_runD _ (PerfORAM.det_sortS _ _ _ _)] at hs1
  rw [hs1]
  set σ := permOf (network N).comparators
    (fun i => (OptCompact.header (by norm_num) (OblivCircuit.readRecs w 3 N src m1 i)).val)
  set m2 := PerfORAM.writeRecs m1 src (OblivCircuit.readRecs w 3 N src m1 ∘ σ)
  obtain ⟨hf3, ha3⟩ := bpC_spec N src m2
  refine ⟨fun x hx => ?_, List.ofFn (OblivCircuit.readRecs w 3 N src m1 ∘ σ), ?_, ?_, ?_⟩
  · rw [hf3 x hx]
    simp only [m2, PerfORAM.writeRecs]
    rw [dif_neg (by omega)]
    exact hf1 x hx
  · unfold Dict.Sorted
    rw [List.pairwise_ofFn]
    intro i j hij
    exact hs2 (le_of_lt hij)
  · refine (Equiv.Perm.ofFn_comp_perm σ _).trans ?_
    rw [ofFn_readRecs]
    exact List.Perm.of_eq ha1
  · rw [ha3, arr_writeRecs]
include hL in
theorem cCc_perm :
    ((arr (Circuit.run (cCc d2 n2 sc t m₁ m₂ src) tp mem) src (n2 + m₁ + m₂)).filter realE).Perm
      ((arr mem d2 n2).filter realE ++
        (lvE t (readArrAt sc m₁ mem) (readArrAt (sc + 3 * m₁) m₂ mem)).filter realE) := by
  obtain ⟨_, Y, _, hY, hO⟩ := cCc_run d2 n2 sc t m₁ m₂ src hL mem tp
  rw [hO, ← sr_filter, ← List.filter_append]
  exact ((bpass_perm Y).trans hY).filter realE
include hL in
theorem cCc_bspec :
    BSpec (fun e => e ∈ arr mem d2 n2 ∨ e ∈ lvE t (readArrAt sc m₁ mem) (readArrAt (sc + 3 * m₁) m₂ mem))
      (arr (Circuit.run (cCc d2 n2 sc t m₁ m₂ src) tp mem) src (n2 + m₁ + m₂)) := by
  obtain ⟨_, Y, hs, hY, hO⟩ := cCc_run d2 n2 sc t m₁ m₂ src hL mem tp
  have hSR : ∀ e, key e < 2 ^ w - 1 → (e ∈ SR sc t m₁ m₂ mem ↔
      e ∈ lvE t (readArrAt sc m₁ mem) (readArrAt (sc + 3 * m₁) m₂ mem)) := by
    intro e he
    rw [← mem_filter_real he, SR, sr_filter, mem_filter_real he]
  have hm : ∀ e, key e < 2 ^ w - 1 → (e ∈ Y ↔
      (e ∈ arr mem d2 n2 ∨ e ∈ lvE t (readArrAt sc m₁ mem) (readArrAt (sc + 3 * m₁) m₂ mem))) := by
    intro e he
    rw [hY.mem_iff, List.mem_append, hSR e he]
  rw [hO]
  refine ⟨bpass_sorted Y hs, fun e he => (bpass_perm Y).mem_iff.trans (hm e he), ?_⟩
  intro k e hf hk e' hU hke
  exact bpass_first Y hs k e hf e' ((hm e' (by rw [hke]; exact hk)).2 hU) hke
end cc
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_cCc (d2 n2 sc t m₁ m₂ src : ℕ) : (cCc (w := w) d2 n2 sc t m₁ m₂ src).MaxArity 8 :=
  arity_append (CExt.arity_passC _ fun g hg => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; have := cpG_len (w := w) d2 n2 sc t m₁ src a; omega)
    (arity_append (PerfORAM.arity_sortS _ _ _ _) (fun g hg => (arity_bpC _ _ g hg).trans (by norm_num)))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_cCc (d2 n2 sc t m₁ m₂ src : ℕ) :
    (cCc (w := w) d2 n2 sc t m₁ m₂ src).cost ≤
      9 * (n2 + m₁ + m₂) + 10 ^ 65 * 3 * (n2 + m₁ + m₂) * Nat.clog 2 (n2 + m₁ + m₂) + 6 * (n2 + m₁ + m₂) := by
  rw [cCc, cost_append, cost_append]
  have h1 := CExt.cost_passC ((List.range (3 * (n2 + m₁ + m₂))).map (cpG (w := w) d2 n2 sc t m₁ src))
    (B := 3) fun g hg => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; have := cpG_len (w := w) d2 n2 sc t m₁ src a; omega
  simp only [List.length_map, List.length_range] at h1
  have h2 := PerfORAM.cost_sortS (w := w) 3 (n2 + m₁ + m₂) src (fun x => x.val)
  have h3 := cost_bpC (w := w) (n2 + m₁ + m₂) src
  unfold cpC; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_bpC : ∀ (n d : ℕ), CkPos.PosAr (bpC (w := w) d n)
  | 0, _ => CkPos.pos_nil
  | 1, _ => CkPos.pos_nil
  | n + 2, d => CkPos.pos_append (pos_bpC (n + 1) (d + 3)) (CkPos.pos_opC _ _ _ (by simp [six]))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_cCc (d2 n2 sc t m₁ m₂ src : ℕ) : CkPos.PosAr (cCc (w := w) d2 n2 sc t m₁ m₂ src) :=
  CkPos.pos_append (CkPos.pos_passC _) (CkPos.pos_append
    (CkPos.pos_shiftC _ _ (CkPos.pos_netC _ _ _)) (pos_bpC _ _))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem addr_cCc (d2 n2 sc t m₁ m₂ src : ℕ) :
    ∀ g ∈ cCc (w := w) d2 n2 sc t m₁ m₂ src, ∀ i,
      (src ≤ g.addr i ∧ g.addr i < src + 3 * (n2 + m₁ + m₂)) ∨ (d2 ≤ g.addr i ∧ g.addr i < d2 + 3 * n2) ∨
        (sc ≤ g.addr i ∧ g.addr i < sc + 3 * (m₁ + m₂)) := by
  intro g hg i
  rcases List.mem_append.1 hg with hg | hg
  · simp only [cpC, CExt.passC, seqC, List.mem_flatten, List.mem_map] at hg
    obtain ⟨_, ⟨cg, ⟨a, ha, rfl⟩, rfl⟩, hg⟩ := hg
    rw [List.mem_range] at ha
    simp only [CExt.cellC, opC, List.mem_singleton] at hg
    subst hg
    have hm : (List.dedup ((cpG d2 n2 sc t m₁ src a).t :: (cpG d2 n2 sc t m₁ src a).src)).get i ∈
        (cpG (w := w) d2 n2 sc t m₁ src a).t :: (cpG d2 n2 sc t m₁ src a).src :=
      List.mem_dedup.1 (List.get_mem _ i)
    simp only [gateOf]
    rcases List.mem_cons.1 hm with h | h
    · rw [h, cpG_t]; left; omega
    · right; exact cpG_src d2 n2 sc t m₁ m₂ src a ha _ h
  rcases List.mem_append.1 hg with hg | hg
  · left; exact PerfORAM.addr_sortS 3 (n2 + m₁ + m₂) src _ (by norm_num) g hg i
  · left; exact addr_bpC _ _ g hg i
section rcon
variable {m₁ m₂ : ℕ} (a : Access.APar w) (p : Rebuild.RPar w) (nT n2 nE : ℕ → ℕ) (d2 : ℕ)
  (hC : ∀ c, p.cC c = cCc d2 (n2 c) (a.cbase (p.tj c) + 3 * nT (p.tj c)) (p.tj c) m₁ m₂ p.src)
  (hE : ∀ c, nE c = n2 c + m₁ + m₂)
  (hL : ∀ c, CLay d2 (n2 c) (a.cbase (p.tj c) + 3 * nT (p.tj c)) m₁ m₂ p.src)
include hC in
theorem run_cC (c : ℕ) (t : Circuit.Tape (p.cC c)) (m : Mem w) :
    ∃ tp : Circuit.Tape (cCc (w := w) d2 (n2 c) (a.cbase (p.tj c) + 3 * nT (p.tj c)) (p.tj c) m₁ m₂ p.src),
      Circuit.run (p.cC c) t m =
        Circuit.run (cCc d2 (n2 c) (a.cbase (p.tj c) + 3 * nT (p.tj c)) (p.tj c) m₁ m₂ p.src) tp m := by
  obtain ⟨tp⟩ := tapeNE (cCc (w := w) d2 (n2 c) (a.cbase (p.tj c) + 3 * nT (p.tj c)) (p.tj c) m₁ m₂ p.src)
  refine ⟨tp, ?_⟩
  rw [run_eq_runD _ (by rw [hC c]; exact det_cCc _ _ _ _ _ _ _) t m, hC c, run_eq_runD _ (det_cCc _ _ _ _ _ _ _)]
include hC hE hL in
theorem rcon_cC_B : ∀ c (t : Circuit.Tape (p.cC c)) (m : Mem w),
    BSpec (fun e => e ∈ arr m d2 (n2 c) ∨ e ∈ lvE (p.tj c)
        (readArrAt (a.cbase (p.tj c) + 3 * nT (p.tj c)) m₁ m)
        (readArrAt (a.cbase (p.tj c) + 3 * nT (p.tj c) + 3 * m₁) m₂ m))
      (arr (Circuit.run (p.cC c) t m) p.src (nE c)) := by
  intro c t m
  obtain ⟨tp, e⟩ := run_cC a p nT n2 d2 hC c t m
  rw [e, hE c]
  exact cCc_bspec _ _ _ _ _ _ _ (hL c) m tp
include hC hE hL in
theorem rcon_cC_perm : ∀ c (t : Circuit.Tape (p.cC c)) (m : Mem w),
    ((arr (Circuit.run (p.cC c) t m) p.src (nE c)).filter realE).Perm
      ((arr m d2 (n2 c)).filter realE ++ (lvE (p.tj c)
        (readArrAt (a.cbase (p.tj c) + 3 * nT (p.tj c)) m₁ m)
        (readArrAt (a.cbase (p.tj c) + 3 * nT (p.tj c) + 3 * m₁) m₂ m)).filter realE) := by
  intro c t m
  obtain ⟨tp, e⟩ := run_cC a p nT n2 d2 hC c t m
  rw [e, hE c]
  exact cCc_perm _ _ _ _ _ _ _ (hL c) m tp
end rcon
end Headline.CircC
end
section
set_option autoImplicit false
namespace Headline.CircA
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr Headline.CircC Headline.Access OblivCircuit OptCompactLib
variable {w : ℕ}
theorem realE_dumE : realE (dumE (w := w)) = false := by
  simp [dumE, realE, key, dumW_val]
theorem drop_real : ∀ (n : ℕ) (S : List (Ent w)), Dict.Sorted S → S.countP realE ≤ n →
    ∀ e ∈ S.drop n, realE e = false
  | 0, S, _, hc, e, he => by
    rw [List.drop_zero] at he
    by_contra h
    rw [Bool.not_eq_false] at h
    have := List.countP_pos_iff.2 ⟨e, he, h⟩
    omega
  | n + 1, [], _, _, e, he => by simp at he
  | n + 1, x :: xs, hs, hc, e, he => by
    unfold Dict.Sorted at hs
    rw [List.pairwise_cons] at hs
    rw [List.drop_succ_cons] at he
    by_cases hx : realE x = true
    · rw [List.countP_cons, if_pos hx] at hc
      exact drop_real n xs hs.2 (by omega) e he
    · by_contra h
      rw [Bool.not_eq_false] at h
      have h1 := hs.1 e (List.mem_of_mem_drop he)
      simp only [realE, decide_eq_true_eq, not_lt] at h hx
      omega
theorem filter_take_real (n : ℕ) (S : List (Ent w)) (hs : Dict.Sorted S) (hc : S.countP realE ≤ n) :
    (S.take n).filter realE = S.filter realE := by
  conv_rhs => rw [← List.take_append_drop n S]
  rw [List.filter_append]
  have : (S.drop n).filter realE = [] :=
    List.filter_eq_nil_iff.2 fun e he => by simp [drop_real n S hs hc e he]
  rw [this, List.append_nil]
theorem arr_take (m : Mem w) (d n N : ℕ) (h : n ≤ N) : (arr m d N).take n = arr m d n := by
  simp only [arr, ← List.map_take, List.take_range, Nat.min_eq_left h]
end Headline.CircA
end
section
set_option autoImplicit false
namespace Headline.CircA1
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr Headline.CircC Headline.CircA
variable {w : ℕ}
def ldL (dr : Ent w → Bool) (V : List (Ent w)) : List (Ent w) :=
  (List.finRange V.length).map fun j => ldRec dr j.1 (V[j.1]'j.2)
theorem mem_ldL {dr : Ent w → Bool} {V : List (Ent w)} {r : Ent w} :
    r ∈ ldL dr V ↔ ∃ (j : ℕ) (h : j < V.length), r = ldRec dr j V[j] := by
  simp only [ldL, List.mem_map]
  constructor
  · rintro ⟨j, -, rfl⟩; exact ⟨j, j.2, rfl⟩
  · rintro ⟨j, h, rfl⟩; exact ⟨⟨j, h⟩, List.mem_finRange _, rfl⟩
theorem key_ldRec (dr : Ent w → Bool) (j : ℕ) (e : Ent w) : key (ldRec dr j e) = key e := rfl
theorem tg_ldRec (dr : Ent w → Bool) (j : ℕ) (e : Ent w) (h : 2 * j + 1 < 2 ^ w) :
    tg (ldRec dr j e) = 2 * j + (dr e).toNat :=
  val_ofNat (by cases dr e <;> simp <;> omega)
def outN (Y : List (Ent w)) (i : ℕ) : Elem w :=
  if h : i < Y.length then
    if (i = 0 ∨ key (Y.getD (i - 1) dumE) ≠ key Y[i]) ∧ tg Y[i] % 2 = 0 ∧ key Y[i] < 2 ^ w - 1 then
      some (Y[i] 0, Y[i] 2)
    else none
  else none
theorem outN_some {Y : List (Ent w)} {i : ℕ} {k v : Word w} (h : outN Y i = some (k, v)) :
    ∃ hi : i < Y.length, (i = 0 ∨ key (Y.getD (i - 1) dumE) ≠ key Y[i]) ∧ tg Y[i] % 2 = 0 ∧
      Y[i] 0 = k ∧ Y[i] 2 = v := by
  unfold outN at h
  split_ifs at h with h1 h2
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h1, h2.1, h2.2.1, h.1, h.2⟩
theorem run_first {Y : List (Ent w)} (hs : Dict.Sorted Y) {i j : ℕ} (hi : i < Y.length)
    (hj : j < Y.length) (hij : i < j) (hk : key Y[i] = key Y[j])
    (hf : j = 0 ∨ key (Y.getD (j - 1) dumE) ≠ key Y[j]) : False := by
  unfold Dict.Sorted at hs
  rw [List.pairwise_iff_getElem] at hs
  rcases hf with h0 | hf
  · omega
  · rw [List.getD_eq_getElem _ _ (by omega)] at hf
    by_cases he : i = j - 1
    · subst he; exact hf hk
    · have h1 := hs i (j - 1) hi (by omega) (by omega)
      have h2 := hs (j - 1) j (by omega) hj (by omega)
      exact hf (by omega)
theorem outN_distinct {Y : List (Ent w)} (hs : Dict.Sorted Y) {i j : ℕ} {k v v' : Word w}
    (hi : outN Y i = some (k, v)) (hj : outN Y j = some (k, v')) : i = j := by
  obtain ⟨hi1, hfi, -, hki, -⟩ := outN_some hi
  obtain ⟨hj1, hfj, -, hkj, -⟩ := outN_some hj
  have hk : key Y[i] = key Y[j] := by simp only [key, hki, hkj]
  rcases lt_trichotomy i j with h | h | h
  · exact (run_first hs hi1 hj1 h hk hfj).elim
  · exact h
  · exact (run_first hs hj1 hi1 h hk.symm hfi).elim
theorem findKey_none' {m : ℕ} (S : Fin m → Elem w) (k : Word w) (h : ∀ i v, S i ≠ some (k, v)) :
    findKey S k = none := by
  unfold findKey; rw [dif_neg]; rintro ⟨i, v, hi⟩; exact h i v hi
theorem findKey_uniq {m : ℕ} (S : Fin m → Elem w) (k : Word w) (i : Fin m) (v : Word w)
    (hi : S i = some (k, v)) (hu : ∀ j v', S j = some (k, v') → j = i) : findKey S k = some v := by
  unfold findKey
  have hx : ∃ i v, S i = some (k, v) := ⟨i, v, hi⟩
  rw [dif_pos hx]
  have h2 := Classical.choose_spec (Classical.choose_spec hx)
  have e : S (Classical.choose hx) = S i := congrArg S (hu _ _ h2)
  have h3 : some (k, v) = some (k, Classical.choose (Classical.choose_spec hx)) := hi.symm.trans (e.symm.trans h2)
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h3
  rw [h3]
theorem findKey_outN (dr : Ent w → Bool) (V Z : List (Ent w)) (hZs : Dict.Sorted Z)
    (hZp : Z.Perm (ldL dr V)) (hV : 2 * V.length + 1 < 2 ^ w) (hlen : (bpass Z).length = V.length)
    (n : ℕ) (hVn : V.length = n) (k : Word w) (hk : k.val < 2 ^ w - 1) :
    findKey (fun i : Fin n => outN (bpass Z) i) k =
      (V.find? (fk k.val)).bind fun e => if dr e then none else some (e 2) := by
  subst hVn
  set Y := bpass Z with hYdef
  have hYs : Dict.Sorted Y := bpass_sorted Z hZs
  have hYp : Y.Perm (ldL dr V) := (bpass_perm Z).trans hZp
  have hmem : ∀ r ∈ Y, ∃ (j : ℕ) (h : j < V.length), r = ldRec dr j V[j] := fun r hr =>
    mem_ldL.1 (hYp.subset hr)
  cases hf : V.find? (fk k.val) with
  | none =>
    rw [Option.bind_none]
    refine findKey_none' _ _ fun i v hi => ?_
    obtain ⟨hi1, -, -, hki, -⟩ := outN_some hi
    obtain ⟨j, hj, hr⟩ := hmem _ (List.getElem_mem hi1)
    have h1 := List.find?_eq_none.1 hf V[j] (List.getElem_mem hj)
    apply h1
    have h2 : key Y[i.val] = k.val := by simp only [key, hki]
    rw [hr, key_ldRec] at h2
    simp [fk, h2]
  | some e0 =>
    rw [Option.bind_some]
    obtain ⟨hk0, j0, hj0, he0, hmin⟩ := List.find?_eq_some_iff_getElem.1 hf
    simp only [fk, decide_eq_true_eq] at hk0
    have hex : ldRec dr j0 V[j0] ∈ Y := hYp.symm.subset (mem_ldL.2 ⟨j0, hj0, rfl⟩)
    have hsome : (Y.find? (fk k.val)).isSome := by
      rw [List.find?_isSome]; exact ⟨_, hex, by simp [fk, key_ldRec, he0, hk0]⟩
    obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.1 hsome
    obtain ⟨hkr0, i0, hi0, hYi0, hmin'⟩ := List.find?_eq_some_iff_getElem.1 hr0
    simp only [fk, decide_eq_true_eq] at hkr0
    have hle := bpass_first Z hZs k.val r0 (by rw [← hYdef]; exact hr0) (ldRec dr j0 V[j0])
      (hZp.symm.subset (mem_ldL.2 ⟨j0, hj0, rfl⟩)) (by rw [key_ldRec, he0, hk0])
    obtain ⟨j1, hj1, hr1⟩ := hmem r0 (by rw [← hYi0]; exact List.getElem_mem hi0)
    have hk1 : key V[j1] = k.val := by rw [← key_ldRec dr j1, ← hr1, hkr0]
    have hj01 : j0 ≤ j1 := by
      by_contra hc
      have := hmin j1 (by omega)
      simp [fk, hk1] at this
    rw [hr1, tg_ldRec _ _ _ (by omega), tg_ldRec _ _ _ (by omega)] at hle
    have hj10 : j1 = j0 := by
      have := Bool.toNat_le (dr V[j1]); have := Bool.toNat_le (dr V[j0]); omega
    subst hj10
    rw [he0] at hr1
    have hfirst : i0 = 0 ∨ key (Y.getD (i0 - 1) dumE) ≠ key Y[i0] := by
      rcases Nat.eq_zero_or_pos i0 with h | h
      · exact Or.inl h
      · right
        rw [List.getD_eq_getElem _ _ (by omega)]
        have := hmin' (i0 - 1) (by omega)
        simp only [fk, Bool.not_eq_true', decide_eq_false_iff_not] at this
        rw [hYi0, hkr0]; exact this
    have huniq : ∀ (i : Fin V.length) v', outN Y i = some (k, v') → i.val = i0 := by
      intro i v' hi
      obtain ⟨hi1, hfi, -, hki, -⟩ := outN_some hi
      have hkey : key Y[i.val] = k.val := by simp only [key, hki]
      rcases lt_trichotomy i.val i0 with h | h | h
      · have := hmin' i h
        simp [fk, hkey] at this
      · exact h
      · exact (run_first hYs hi0 hi1 h (by rw [hYi0, hkr0, hkey]) hfi).elim
    have hY0 : Y[i0] = ldRec dr j1 e0 := by rw [hYi0, hr1]
    have htg : tg Y[i0] = 2 * j1 + (dr e0).toNat := by rw [hY0]; exact tg_ldRec _ _ _ (by omega)
    have hi0V : i0 < V.length := by rw [← hlen]; exact hi0
    by_cases hd : dr e0 = true
    · rw [if_pos hd]
      refine findKey_none' _ _ fun i v hi => ?_
      have := huniq i v hi
      obtain ⟨hi1, -, hev, -, -⟩ := outN_some hi
      have : tg Y[i0] % 2 = 0 := by simpa [this] using hev
      rw [htg, hd] at this; simp at this
    · rw [if_neg hd]
      refine findKey_uniq _ _ ⟨i0, hi0V⟩ (e0 2) ?_ fun j v' hj => Fin.ext (huniq j v' hj)
      show outN Y i0 = some (k, e0 2)
      unfold outN
      rw [dif_pos hi0, if_pos ⟨hfirst, by rw [htg]; simp [hd], by rw [hYi0, hkr0]; exact hk⟩, hY0]
      have h0 : ldRec dr j1 e0 0 = k := Fin.ext (by rw [← hr1]; exact hkr0)
      rw [h0]; rfl
theorem arr_eq_map (m : Mem w) (b n : ℕ) :
    arr m b n = ((List.range n).map (fun j => b + 3 * j)).map (fun a => entAt m a 0) := by
  simp only [arr, List.map_map]; apply List.map_congr_left; intro j _
  funext c; simp [entAt]
theorem viewL_eq (m : Mem w) : ∀ n i c, viewL m n i c = (vAdL n i c).map (fun a => entAt m a 0)
  | 0, _, _ => rfl
  | n + 1, i, c => by
    simp only [viewL, vAdL, List.map_append, viewL_eq m n (i + 1) (c / 2)]
    congr 1
    split_ifs
    · exact arr_eq_map m _ _
    · rfl
theorem dview_eq (m : Mem w) (lv c bB nB : ℕ) :
    dview m lv c bB nB = (vAd lv c bB nB).map (fun a => entAt m a 0) := by
  simp only [dview, vAd, List.map_append, viewL_eq, arr_eq_map]
theorem dview_img (mem : Mem w) (xo lv c bB nB : ℕ) :
    dview (fun b => mem (xo + b - 0)) lv c bB nB =
      ((vAd lv c bB nB).map (xo + ·)).map (fun a => entAt mem a 0) := by
  rw [dview_eq, List.map_map]; apply List.map_congr_left; intro a _
  funext c; simp [entAt]; congr 1; omega
open OblivCircuit OptCompactLib
theorem decElem_encElem' (hw : 1 ≤ w) (e : Elem w) : decElem (encElem e) = e := by
  rcases e with _ | ⟨k, v⟩
  · unfold decElem encElem
    rw [if_neg]
    intro h
    have := congrArg Fin.val h
    simp only [OblivRAM.Word.zero, OblivRAM.Word.ofNat] at this
    have h2 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    omega
  · simp [decElem, encElem]
theorem ldL_map (dr : Ent w → Bool) (A : List ℕ) (f : ℕ → Ent w) :
    ldL dr (A.map f) = (List.range A.length).map (fun j => ldRec dr j (f (A.getD j 0))) := by
  apply List.ext_getElem
  · simp [ldL]
  · intro j h1 h2
    simp only [ldL, List.getElem_map, List.getElem_finRange, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h2)]
    rfl
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem ldC_spec (A : List ℕ) (W : ℕ) (dr : Ent w → Bool) (mem : Mem w)
    (hA : ∀ b ∈ A, b + 3 ≤ W ∨ W + 3 * A.length ≤ b) :
    (∀ x, x < W ∨ W + 3 * A.length ≤ x → runD (ldC A W dr) mem x = mem x) ∧
      arr (runD (ldC A W dr) mem) W A.length =
        (List.range A.length).map (fun j => ldRec dr j (entAt mem (A.getD j 0) 0)) := by
  set gs := (List.range (3 * A.length)).map (ldG (w := w) A W dr)
  have hts : gs.map CExt.CG.t = (List.range (3 * A.length)).map (W + ·) := by
    simp only [gs, List.map_map]; rfl
  have hT : (gs.map CExt.CG.t).Nodup := by
    rw [hts]; exact List.nodup_range.map (fun a b h => by simpa using h)
  have hsrc : ∀ b < 3 * A.length, ∀ x ∈ (ldG (w := w) A W dr b).src, x + 3 ≤ W + 2 ∨ W + 3 * A.length ≤ x := by
    intro b hb x hx
    have hm : A.getD (b / 3) 0 ∈ A := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have := hA _ hm
    simp only [ldG, List.mem_cons, List.mem_nil_iff, or_false] at hx
    omega
  have hS : ∀ g ∈ gs, ∀ h ∈ gs, g.t ∉ h.src := by
    intro g hg h hh hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hh
    rw [List.mem_range] at ha hb
    have := hsrc b hb _ hm
    simp only [ldG] at this
    omega
  obtain ⟨hf, hv⟩ := CExt.passC_spec gs hT hS mem
  refine ⟨fun x hx => hf x ?_, ?_⟩
  · rw [hts]; intro hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    rw [List.mem_range] at ha; omega
  · show arr (runD (CExt.passC gs) mem) W A.length = _
    rw [arr]
    apply List.map_congr_left; intro j hj
    rw [List.mem_range] at hj
    funext c
    simp only [entAt]
    have hc := c.2
    have := hv (ldG A W dr (3 * j + c)) (List.mem_map.2 ⟨3 * j + c, List.mem_range.2 (by omega), rfl⟩)
    simp only [ldG] at this
    rw [show W + 3 * ↑j + ↑c = W + (3 * ↑j + ↑c) by ring, this]
    have e1 : (3 * j + ↑c) / 3 = j := by omega
    have e2 : (⟨(3 * j + ↑c) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = c := Fin.ext (by simp)
    simp only [e1, e2, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    congr 2
    funext c'; fin_cases c' <;> simp [entAt]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem otC_spec (W n d1 : ℕ) (hw : 1 ≤ w) (mem : Mem w) (hd : W + 3 * n ≤ d1 ∨ d1 + 3 * n ≤ W) :
    (∀ x, x < d1 ∨ d1 + 3 * n ≤ x → runD (otC W n d1) mem x = mem x) ∧
      ∀ i : Fin n, readArrAt d1 n (runD (otC W n d1) mem) i = outN (arr mem W n) i := by
  set gs := (List.range (3 * n)).map (otG (w := w) W d1)
  have hts : gs.map CExt.CG.t = (List.range (3 * n)).map (d1 + ·) := by
    simp only [gs, List.map_map]; rfl
  have hT : (gs.map CExt.CG.t).Nodup := by
    rw [hts]; exact List.nodup_range.map (fun a b h => by simpa using h)
  have hS : ∀ g ∈ gs, ∀ h ∈ gs, g.t ∉ h.src := by
    intro g hg h hh hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hh
    rw [List.mem_range] at ha hb
    simp only [otG, List.mem_cons, List.mem_nil_iff, or_false] at hm
    omega
  obtain ⟨hf, hv⟩ := CExt.passC_spec gs hT hS mem
  refine ⟨fun x hx => hf x ?_, fun i => ?_⟩
  · rw [hts]; intro hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    rw [List.mem_range] at ha; omega
  · have hi := i.2
    have hval : ∀ c : Fin 3, runD (CExt.passC gs) mem (d1 + 3 * ↑i + ↑c) =
        encElem (otF i (mem (W + 3 * i)) (mem (W + 3 * i + 1)) (mem (W + 3 * i + 2))
          (mem (W + 3 * (i - 1)))) c := by
      intro c
      have hc := c.2
      have := hv (otG W d1 (3 * i + c)) (List.mem_map.2 ⟨3 * i + c, List.mem_range.2 (by omega), rfl⟩)
      simp only [otG] at this
      rw [show d1 + 3 * ↑i + ↑c = d1 + (3 * ↑i + ↑c) by ring, this]
      have e1 : (3 * ↑i + ↑c) / 3 = (i : ℕ) := by omega
      have e2 : (⟨(3 * ↑i + ↑c) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = c := Fin.ext (by simp)
      simp only [e1, e2, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    show decElem (fun j => runD (CExt.passC gs) mem (d1 + 3 * ↑i + ↑j)) = _
    simp only [hval]
    rw [show (fun c : Fin 3 => encElem (otF (↑i) (mem (W + 3 * ↑i)) (mem (W + 3 * ↑i + 1))
        (mem (W + 3 * ↑i + 2)) (mem (W + 3 * (↑i - 1)))) c) = encElem (otF (↑i) (mem (W + 3 * ↑i))
        (mem (W + 3 * ↑i + 1)) (mem (W + 3 * ↑i + 2)) (mem (W + 3 * (↑i - 1)))) from rfl,
      decElem_encElem' hw]
    unfold outN otF
    rw [dif_pos (by rw [arr_length]; exact hi)]
    have hY : (arr mem W n)[(i : ℕ)]'(by rw [arr_length]; exact hi) = entAt mem W i := by
      rw [arr_getElem]
    have hP : (i : ℕ) = 0 ∨ key ((arr mem W n).getD (↑i - 1) dumE) = (mem (W + 3 * (↑i - 1))).val := by
      rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
      · exact Or.inl h
      · right; rw [List.getD_eq_getElem _ _ (by rw [arr_length]; omega), arr_getElem]; simp [key, entAt]
    simp only [hY, key, tg, entAt]
    by_cases h0 : (i : ℕ) = 0
    · simp [h0]
    · rcases hP with h | h
      · exact absurd h h0
      · simp only [key] at h
        rw [h]
        have e0 : (((0 : Fin 3) : ℕ)) = 0 := rfl
        have e1 : (((1 : Fin 3) : ℕ)) = 1 := rfl
        have e2 : (((2 : Fin 3) : ℕ)) = 2 := rfl
        simp only [e0, e1, e2, Nat.add_zero]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_cA1c (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) : (cA1c (w := w) A W d1 dr).Deterministic :=
  det_append (CExt.det_passC _) (det_append (PerfORAM.det_sortS _ _ _ _)
    (det_append (det_bpC _ _) (CExt.det_passC _)))
structure A1Lay (A : List ℕ) (W d1 : ℕ) : Prop where
  hA : ∀ b ∈ A, b + 3 ≤ W ∨ W + 3 * A.length ≤ b
  hAd : ∀ b ∈ A, b + 3 ≤ d1 ∨ d1 + 3 * A.length ≤ b
  hd : W + 3 * A.length ≤ d1 ∨ d1 + 3 * A.length ≤ W
section ca1
variable (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) (hL : A1Lay A W d1) (mem : Mem w)
  (tp : Circuit.Tape (cA1c (w := w) A W d1 dr))
include hL in
theorem cA1c_run (hw : 1 ≤ w) :
    (∀ x, (x < W ∨ W + 3 * A.length ≤ x) → (x < d1 ∨ d1 + 3 * A.length ≤ x) →
      Circuit.run (cA1c A W d1 dr) tp mem x = mem x) ∧
    ∃ Z : List (Ent w), Dict.Sorted Z ∧ Z.Perm (ldL dr (A.map fun b => entAt mem b 0)) ∧
      readArrAt d1 A.length (Circuit.run (cA1c A W d1 dr) tp mem) = fun i : Fin A.length => outN (bpass Z) i := by
  rw [run_eq_runD _ (det_cA1c A W d1 dr), cA1c, runD_append, runD_append, runD_append]
  set n := A.length
  obtain ⟨hf1, ha1⟩ := ldC_spec A W dr mem hL.hA
  set m1 := runD (ldC A W dr) mem
  obtain ⟨t'⟩ := tapeNE (PerfORAM.sortS (w := w) 3 n W (fun x => x.val))
  obtain ⟨hs1, hs2⟩ := PerfORAM.sortS_spec 3 n W (by norm_num) (fun x => x.val) m1 t'
  rw [run_eq_runD _ (PerfORAM.det_sortS _ _ _ _)] at hs1
  rw [hs1]
  set σ := permOf (network n).comparators
    (fun i => (OptCompact.header (by norm_num) (OblivCircuit.readRecs w 3 n W m1 i)).val)
  set m2 := PerfORAM.writeRecs m1 W (OblivCircuit.readRecs w 3 n W m1 ∘ σ)
  obtain ⟨hf3, ha3⟩ := bpC_spec n W m2
  set m3 := runD (bpC W n) m2
  obtain ⟨hf4, ha4⟩ := otC_spec W n d1 hw m3 hL.hd
  refine ⟨fun x hx1 hx2 => ?_, List.ofFn (OblivCircuit.readRecs w 3 n W m1 ∘ σ), ?_, ?_, ?_⟩
  · rw [hf4 x hx2, hf3 x hx1]
    simp only [m2, PerfORAM.writeRecs]
    rw [dif_neg (by omega)]
    exact hf1 x hx1
  · unfold Dict.Sorted
    rw [List.pairwise_ofFn]
    intro i j hij
    exact hs2 (le_of_lt hij)
  · refine (Equiv.Perm.ofFn_comp_perm σ _).trans ?_
    rw [ofFn_readRecs, ldL_map]
    exact List.Perm.of_eq ha1
  · funext i
    rw [ha4 i, ha3, arr_writeRecs]
include hL in
theorem cA1c_D1 (hw : 1 ≤ w) (hn : 2 * A.length + 1 < 2 ^ w) :
    DistinctKeys (readArrAt d1 A.length (Circuit.run (cA1c A W d1 dr) tp mem)) ∧
    ∀ k : OblivRAM.Word w, k.val < 2 ^ w - 1 →
      findKey (readArrAt d1 A.length (Circuit.run (cA1c A W d1 dr) tp mem)) k =
        ((A.map fun b => entAt mem b 0).find? (fk k.val)).bind
          fun e => if dr e then none else some (e 2) := by
  obtain ⟨_, Z, hZs, hZp, hO⟩ := cA1c_run A W d1 dr hL mem tp hw
  rw [hO]
  have hlen : (bpass Z).length = (A.map fun b => entAt mem b 0).length := by
    rw [(bpass_perm Z).length_eq, hZp.length_eq]; simp [ldL]
  refine ⟨fun i j k v v' hi hj => Fin.ext (outN_distinct (bpass_sorted Z hZs) hi hj), fun k hk => ?_⟩
  exact findKey_outN dr (A.map fun b => entAt mem b 0) Z hZs hZp (by simpa using hn) hlen A.length
    (List.length_map _) k hk
end ca1
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_cA1c (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) : CkPos.PosAr (cA1c (w := w) A W d1 dr) :=
  CkPos.pos_append (CkPos.pos_passC _) (CkPos.pos_append (CkPos.pos_shiftC _ _ (CkPos.pos_netC _ _ _))
    (CkPos.pos_append (pos_bpC _ _) (CkPos.pos_passC _)))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_cA1c (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) : (cA1c (w := w) A W d1 dr).MaxArity 8 :=
  arity_append (CExt.arity_passC _ fun g hg => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [ldG])
    (arity_append (PerfORAM.arity_sortS _ _ _ _) (arity_append
      (fun g hg => (arity_bpC _ _ g hg).trans (by norm_num))
      (CExt.arity_passC _ fun g hg => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [otG])))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_cA1c (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) :
    (cA1c (w := w) A W d1 dr).cost ≤
      12 * A.length + 10 ^ 65 * 3 * A.length * Nat.clog 2 A.length + 6 * A.length + 15 * A.length := by
  rw [cA1c, cost_append, cost_append, cost_append]
  have h1 := CExt.cost_passC ((List.range (3 * A.length)).map (ldG (w := w) A W dr))
    (B := 4) fun g hg => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [ldG]
  have h4 := CExt.cost_passC ((List.range (3 * A.length)).map (otG (w := w) W d1))
    (B := 5) fun g hg => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [otG]
  simp only [List.length_map, List.length_range] at h1 h4
  have h2 := PerfORAM.cost_sortS (w := w) 3 A.length W (fun x => x.val)
  have h3 := cost_bpC (w := w) A.length W
  unfold ldC otC; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem addr_passC {gs : List (CExt.CG (OblivRAM.Word w))} {g : OblivCircuit.Gate (OblivRAM.Word w)}
    (hg : g ∈ CExt.passC gs) (i : Fin g.k) : ∃ cg ∈ gs, g.addr i ∈ cg.t :: cg.src := by
  simp only [CExt.passC, seqC, List.mem_flatten, List.mem_map] at hg
  obtain ⟨_, ⟨cg, hcg, rfl⟩, hg⟩ := hg
  simp only [CExt.cellC, opC, List.mem_singleton] at hg
  subst hg
  exact ⟨cg, hcg, List.mem_dedup.1 (List.get_mem _ i)⟩
theorem addr_cA1c (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) :
    ∀ g ∈ cA1c (w := w) A W d1 dr, ∀ i,
      (W ≤ g.addr i ∧ g.addr i < W + 3 * A.length) ∨ (d1 ≤ g.addr i ∧ g.addr i < d1 + 3 * A.length) ∨
        ∃ b ∈ A, b ≤ g.addr i ∧ g.addr i < b + 3 := by
  intro g hg i
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨cg, hcg, hm⟩ := addr_passC hg i
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hcg
    rw [List.mem_range] at ha
    simp only [ldG, List.mem_cons, List.mem_nil_iff, or_false] at hm
    have hb : A.getD (a / 3) 0 ∈ A := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    rcases hm with h | h | h | h
    · left; omega
    · right; right; exact ⟨_, hb, by omega, by omega⟩
    · right; right; exact ⟨_, hb, by omega, by omega⟩
    · right; right; exact ⟨_, hb, by omega, by omega⟩
  rcases List.mem_append.1 hg with hg | hg
  · left; exact PerfORAM.addr_sortS 3 A.length W _ (by norm_num) g hg i
  rcases List.mem_append.1 hg with hg | hg
  · left; exact addr_bpC _ _ g hg i
  · obtain ⟨cg, hcg, hm⟩ := addr_passC hg i
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hcg
    rw [List.mem_range] at ha
    simp only [otG, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with h | h | h | h | h
    · right; left; omega
    all_goals (left; omega)
theorem run_split {c₁ c₂ cc : Circuit (OblivRAM.Word w)} (he : cc = c₁ ++ c₂) (t : Circuit.Tape cc)
    (m : Mem w) : ∃ t₁ t₂, Circuit.run cc t m = Circuit.run c₂ t₂ (Circuit.run c₁ t₁ m) := by
  subst he; exact ⟨_, _, OptShuffleAux.run_append _ _ t m⟩
end Headline.CircA1
end
section
namespace PerfORAM
open OblivCircuit Circ
variable {w : ℕ}
theorem writeRecs_apply_in {s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin n → Rec w s) (i : Fin n) (j : Fin s) :
    writeRecs mem S y (S + s * i + j) = y i j := by
  have hj := j.2
  have hi := i.2
  have hlt : s * (i : ℕ) + j < s * n := by nlinarith
  unfold writeRecs
  rw [dif_pos (by omega)]
  have hs : 0 < s := by omega
  have e1 : (S + s * i + j - S) / s = i := by
    rw [show S + s * i + j - S = j + s * i by omega, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hj]; simp
  have e2 : (S + s * i + j - S) % s = j := by
    rw [show S + s * i + j - S = j + s * i by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have key : ∀ (p : Fin n) (q : Fin s), p = i → q = j → y p q = y i j := by
    rintro _ _ rfl rfl; rfl
  exact key _ _ (Fin.ext e1) (Fin.ext e2)
theorem writeRecs_apply_out {s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin n → Rec w s) (a : ℕ)
    (h : a < S ∨ S + s * n ≤ a) : writeRecs mem S y a = mem a := by
  unfold writeRecs; rw [dif_neg (by omega)]
theorem region_cases {s n : ℕ} (S a : ℕ) (h : S ≤ a ∧ a < S + s * n) :
    ∃ (i : Fin n) (j : Fin s), a = S + s * i + j := by
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
  refine ⟨⟨(a - S) / s, (Nat.div_lt_iff_lt_mul hs).2 (by rw [Nat.mul_comm]; omega)⟩,
    ⟨(a - S) % s, Nat.mod_lt _ hs⟩, ?_⟩
  have := Nat.div_add_mod (a - S) s
  simp only; omega
noncomputable def RunD {W : Type} (c : Circuit W) (mem : ℕ → W) : PMF (ℕ → W) :=
  (PMF.uniformOfFintype c.Tape).map fun t => Circuit.run c t mem
theorem uniform_prod_bind {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    PMF.uniformOfFintype (A × B) =
      (PMF.uniformOfFintype A).bind fun a => (PMF.uniformOfFintype B).map fun b => (a, b) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
    · simp [Fintype.card_prod, ENNReal.mul_inv]
    · intro b' _ hb; simp [Ne.symm hb]
    · simp
  · intro a' _ ha
    rw [PMF.map_apply, tsum_fintype]
    simp [Ne.symm ha]
  · simp
theorem RunD_append {W : Type} (c₁ c₂ : Circuit W) (mem : ℕ → W) :
    RunD (c₁ ++ c₂) mem = (RunD c₁ mem).bind (RunD c₂) := by
  unfold RunD
  have : (fun t => Circuit.run (c₁ ++ c₂) t mem) =
      (fun p : c₁.Tape × c₂.Tape => Circuit.run c₂ p.2 (Circuit.run c₁ p.1 mem)) ∘ tapeAppend c₁ c₂ := by
    funext t; exact run_append c₁ c₂ t mem
  rw [this, map_uniform_equiv, uniform_prod_bind, PMF.map_bind, PMF.bind_map]
  congr 1; funext t₁
  rw [PMF.map_comp]; rfl
theorem RunD_det {W : Type} (c : Circuit W) (mem : ℕ → W) (m' : ℕ → W)
    (h : ∀ t, Circuit.run c t mem = m') : RunD c mem = PMF.pure m' := by
  unfold RunD
  have : (fun t => Circuit.run c t mem) = fun _ => m' := funext h
  rw [this]; exact PMF.map_const ..
end PerfORAM
end
section
set_option autoImplicit false
namespace PerfORAM
open OblivCircuit
variable {W : Type}
theorem apply_k0 (g : Gate W) (hg : g.k = 0) (mem : ℕ → W) (ρ : Fin g.m) : g.apply mem ρ = mem := by
  funext a
  unfold Gate.apply
  rw [dif_neg]
  rintro ⟨i, -⟩
  exact absurd i.2 (by omega)
theorem RunD_single (g : Gate W) (hg : g.k = 0) (mem : ℕ → W) : RunD [g] mem = PMF.pure mem :=
  RunD_det _ _ _ fun t => by simp [Circuit.run, apply_k0 g hg]
theorem RunD_prune : ∀ (c : Circuit W) (mem : ℕ → W), RunD (prune c) mem = RunD c mem := by
  intro c
  induction c with
  | nil => intro mem; rfl
  | cons g c ih =>
    intro mem
    by_cases hg : g.k = 0
    · have : prune (g :: c) = prune c := by simp [prune, hg]
      rw [this, ih, show g :: c = [g] ++ c from rfl, RunD_append, RunD_single g hg, PMF.pure_bind]
    · have : prune (g :: c) = [g] ++ prune c := by simp [prune, hg]
      rw [this, show g :: c = [g] ++ c from rfl, RunD_append, RunD_append]
      congr 1; funext m; exact ih m
theorem prune_cost : ∀ c : Circuit W, Circuit.cost (prune c) = Circuit.cost c := by
  intro c
  induction c with
  | nil => rfl
  | cons g c ih =>
    by_cases hg : g.k = 0
    · simp only [prune, List.filter_cons, hg, ne_eq, not_true_eq_false, decide_false] at ih ⊢
      simp [Circuit.cost, hg] at ih ⊢; exact ih
    · simp only [prune, List.filter_cons, hg, ne_eq, not_false_eq_true, decide_true] at ih ⊢
      simp [Circuit.cost] at ih ⊢; exact ih
theorem prune_length : ∀ c : Circuit W, (prune c).length ≤ Circuit.cost c := by
  intro c
  induction c with
  | nil => simp [prune]
  | cons g c ih =>
    by_cases hg : g.k = 0
    · simp only [prune, List.filter_cons, hg, ne_eq, not_true_eq_false, decide_false] at ih ⊢
      simp [Circuit.cost] at ih ⊢; omega
    · simp only [prune, List.filter_cons, hg, ne_eq, not_false_eq_true, decide_true] at ih ⊢
      simp [Circuit.cost] at ih ⊢; omega
theorem mem_prune {c : Circuit W} {g : Gate W} (h : g ∈ prune c) : g ∈ c := (List.mem_filter.mp h).1
end PerfORAM
end
section
set_option autoImplicit false
namespace Headline.CircB
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
variable {w : ℕ}
theorem pre_lt {α : Type} (Z : List (Option α)) (n : ℕ)
    (hpre : ∀ i j (hi : i < Z.length) (hj : j < Z.length), i ≤ j → (Z[j]).isSome → (Z[i]).isSome)
    (hc : Z.countP (fun o => o.isSome) ≤ n) (j : ℕ) (hj : j < Z.length) (hs : (Z[j]).isSome) : j < n := by
  have h1 : (Z.take (j + 1)).countP (fun o => o.isSome) = j + 1 := by
    rw [List.countP_eq_length.2]
    · simp; omega
    · intro o ho
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
      rw [List.getElem_take]
      simp only [List.length_take] at hi
      exact hpre i j (by omega) hj (by omega) hs
  have h2 := (List.take_sublist (j + 1) Z).countP_le (p := fun o => o.isSome)
  omega
theorem nd_pos {α β : Type} (g : α → Option β) {b : β} :
    ∀ (l : List α), (l.filterMap g).Nodup → ∀ i j (hi : i < l.length) (hj : j < l.length),
      g l[i] = some b → g l[j] = some b → i = j
  | [], _, i, _, hi, _, _, _ => absurd hi (by simp)
  | a :: t, hn, i, j, hi, hj, h1, h2 => by
    have hrest : (t.filterMap g).Nodup := by
      rw [List.filterMap_cons] at hn
      split at hn
      · exact hn
      · exact (List.nodup_cons.1 hn).2
    have hnot : g a = some b → b ∉ t.filterMap g := by
      intro ha
      rw [List.filterMap_cons, ha] at hn
      exact (List.nodup_cons.1 hn).1
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
      exact absurd (List.mem_filterMap.2 ⟨_, List.getElem_mem _, h2⟩) (hnot h1)
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
      exact absurd (List.mem_filterMap.2 ⟨_, List.getElem_mem _, h1⟩) (hnot h2)
    · simp only [List.getElem_cons_succ] at h1 h2
      simp only [List.length_cons] at hi hj
      have := nd_pos g t hrest i j (by omega) (by omega) h1 h2
      omega
def kOf (e : Elem w) : Option (Word w) := e.map Prod.fst
theorem keys_nodup {n : ℕ} (S : Fin n → Elem w) (h : DistinctKeys S) :
    ((List.ofFn S).filterMap kOf).Nodup := by
  rw [List.ofFn_eq_map, List.filterMap_map]
  refine (List.nodup_finRange n).filterMap ?_
  intro i j k hi hj
  simp only [Function.comp_apply, kOf, Option.mem_def, Option.map_eq_some_iff] at hi hj
  obtain ⟨⟨k1, v1⟩, h1, rfl⟩ := hi
  obtain ⟨⟨k2, v2⟩, h2, e⟩ := hj
  simp only at e; subst e
  exact h i j _ _ _ h1 h2
theorem findKey_iff {n : ℕ} (S : Fin n → Elem w) (h : DistinctKeys S) (k v : Word w) :
    findKey S k = some v ↔ ∃ i, S i = some (k, v) := by
  constructor
  · intro hf
    unfold findKey at hf
    split_ifs at hf with hx
    · have h2 := Classical.choose_spec (Classical.choose_spec hx)
      simp only [Option.some.injEq] at hf
      rw [hf] at h2
      exact ⟨_, h2⟩
  · rintro ⟨i, hi⟩
    exact CircA1.findKey_uniq S k i v hi (fun j v' hj => h j i k v' v hj hi)
theorem findKey_none_iff {n : ℕ} (S : Fin n → Elem w) (k : Word w) :
    findKey S k = none ↔ ∀ i v, S i ≠ some (k, v) := by
  constructor
  · intro hf i v hi
    unfold findKey at hf
    rw [dif_pos ⟨i, v, hi⟩] at hf
    cases hf
  · exact CircA1.findKey_none' S k
def SrcD (As : List (Σ n, Fin n → Elem w)) : Prop :=
  (∀ A ∈ As, DistinctKeys A.2) ∧
    As.Pairwise (fun A B => ∀ i j (k v v' : Word w), A.2 i = some (k, v) → B.2 j = some (k, v') → False)
theorem nwFind_iff (k v : Word w) : ∀ (As : List (Σ n, Fin n → Elem w)), SrcD As →
    (nwFind k As = some v ↔ ∃ A ∈ As, ∃ i, A.2 i = some (k, v))
  | [], _ => by simp [nwFind]
  | A :: As, ⟨hD, hP⟩ => by
    have ih := nwFind_iff k v As ⟨fun B hB => hD B (List.mem_cons_of_mem _ hB), (List.pairwise_cons.1 hP).2⟩
    simp only [nwFind, List.mem_cons, exists_eq_or_imp]
    rw [← findKey_iff A.2 (hD A List.mem_cons_self), ← ih]
    cases hA : findKey A.2 k with
    | none => simp
    | some v0 =>
      simp only [Option.some_or, Option.some.injEq]
      constructor
      · intro e; exact Or.inl e
      · rintro (e | e)
        · exact e
        · exfalso
          obtain ⟨i, hi⟩ := (findKey_iff A.2 (hD A List.mem_cons_self) k v0).1 hA
          obtain ⟨B, hB, j, hj⟩ := ih.1 e
          exact (List.pairwise_cons.1 hP).1 B hB i j k v0 v hi hj
def flatS (As : List (Σ n, Fin n → Elem w)) : List (Elem w) := As.flatMap fun A => List.ofFn A.2
theorem mem_flatS (As : List (Σ n, Fin n → Elem w)) (x : Elem w) :
    x ∈ flatS As ↔ ∃ A ∈ As, ∃ i, A.2 i = x := by
  simp [flatS, List.mem_flatMap, List.mem_ofFn]
theorem flatS_nodup (As : List (Σ n, Fin n → Elem w)) (h : SrcD As) : ((flatS As).filterMap kOf).Nodup := by
  rw [flatS, List.filterMap_flatMap, List.nodup_flatMap]
  refine ⟨fun A hA => keys_nodup A.2 (h.1 A hA), ?_⟩
  refine h.2.imp fun {A B} hAB => ?_
  intro k hA hB
  obtain ⟨x, hx, ex⟩ := List.mem_filterMap.1 hA
  obtain ⟨y, hy, ey⟩ := List.mem_filterMap.1 hB
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
  simp only [kOf, Option.map_eq_some_iff] at ex ey
  obtain ⟨⟨k1, v1⟩, h1, rfl⟩ := ex
  obtain ⟨⟨k2, v2⟩, h2, e⟩ := ey
  simp only at e; subst e
  exact hAB i j _ _ _ h1 h2
theorem countP_ofFn {n : ℕ} (S : Fin n → Elem w) :
    (List.ofFn S).countP (fun o => o.isSome) = (Finset.univ.filter fun i => (S i).isSome).card := by
  rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter, Finset.card_filter,
    Finset.sum_boole]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i; simp
theorem flatS_count (As : List (Σ n, Fin n → Elem w)) :
    (flatS As).countP (fun o => o.isSome) =
      (As.map fun A => (Finset.univ.filter fun i => (A.2 i).isSome).card).sum := by
  rw [flatS, List.countP_flatMap]
  congr 1
  apply List.map_congr_left; intro A _
  exact countP_ofFn A.2
open OblivCircuit OptCompactLib
theorem map_range_getD {β : Type} (A : List ℕ) (f : ℕ → β) :
    A.map f = (List.range A.length).map (fun j => f (A.getD j 0)) := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem gC_spec (A : List ℕ) (W : ℕ) (mem : Mem w)
    (hA : ∀ b ∈ A, b + 3 ≤ W ∨ W + 3 * A.length ≤ b) :
    (∀ x, x < W ∨ W + 3 * A.length ≤ x → runD (gC A W) mem x = mem x) ∧
      arr (runD (gC A W) mem) W A.length = A.map (fun b => nrm (entAt mem b 0)) := by
  set gs := (List.range (3 * A.length)).map (gG (w := w) A W)
  have hts : gs.map CExt.CG.t = (List.range (3 * A.length)).map (W + ·) := by
    simp only [gs, List.map_map]; rfl
  have hT : (gs.map CExt.CG.t).Nodup := by
    rw [hts]; exact List.nodup_range.map (fun a b h => by simpa using h)
  have hsrc : ∀ b < 3 * A.length, ∀ x ∈ (gG (w := w) A W b).src, x + 3 ≤ W + 2 ∨ W + 3 * A.length ≤ x := by
    intro b hb x hx
    have hm : A.getD (b / 3) 0 ∈ A := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have := hA _ hm
    simp only [gG, List.mem_cons, List.mem_nil_iff, or_false] at hx
    omega
  have hS : ∀ g ∈ gs, ∀ h ∈ gs, g.t ∉ h.src := by
    intro g hg h hh hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hh
    rw [List.mem_range] at ha hb
    have := hsrc b hb _ hm
    simp only [gG] at this
    omega
  obtain ⟨hf, hv⟩ := CExt.passC_spec gs hT hS mem
  refine ⟨fun x hx => hf x ?_, ?_⟩
  · rw [hts]; intro hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    rw [List.mem_range] at ha; omega
  · show arr (runD (CExt.passC gs) mem) W A.length = _
    rw [arr, map_range_getD A]
    apply List.map_congr_left; intro j hj
    rw [List.mem_range] at hj
    funext c
    simp only [entAt]
    have hc := c.2
    have := hv (gG A W (3 * j + c)) (List.mem_map.2 ⟨3 * j + c, List.mem_range.2 (by omega), rfl⟩)
    simp only [gG] at this
    rw [show W + 3 * ↑j + ↑c = W + (3 * ↑j + ↑c) by ring, this]
    have e1 : (3 * j + ↑c) / 3 = j := by omega
    have e2 : (⟨(3 * j + ↑c) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = c := Fin.ext (by simp)
    simp only [e1, e2, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    congr 2
    funext c'; fin_cases c' <;> simp [entAt]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_gC (A : List ℕ) (W : ℕ) : (gC (w := w) A W).Deterministic := CExt.det_passC _
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_gC (A : List ℕ) (W : ℕ) : (gC (w := w) A W).MaxArity 8 :=
  CExt.arity_passC _ fun g hg => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [gG]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_gC (A : List ℕ) (W : ℕ) : (gC (w := w) A W).cost ≤ 12 * A.length := by
  have h1 := CExt.cost_passC ((List.range (3 * A.length)).map (gG (w := w) A W))
    (B := 4) fun g hg => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [gG]
  simp only [List.length_map, List.length_range] at h1
  unfold gC; omega
theorem addr_gC (A : List ℕ) (W : ℕ) : ∀ g ∈ gC (w := w) A W, ∀ i,
    (W ≤ g.addr i ∧ g.addr i < W + 3 * A.length) ∨ ∃ b ∈ A, b ≤ g.addr i ∧ g.addr i < b + 3 := by
  intro g hg i
  obtain ⟨cg, hcg, hm⟩ := CircA1.addr_passC hg i
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hcg
  rw [List.mem_range] at ha
  simp only [gG, List.mem_cons, List.mem_nil_iff, or_false] at hm
  have hb : A.getD (a / 3) 0 ∈ A := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  rcases hm with h | h | h | h
  · left; omega
  · right; exact ⟨_, hb, by omega, by omega⟩
  · right; exact ⟨_, hb, by omega, by omega⟩
  · right; exact ⟨_, hb, by omega, by omega⟩
theorem ofNat1_ne (hw : 1 ≤ w) : (Word.ofNat w 1 : OblivRAM.Word w) ≠ OblivRAM.Word.zero w := by
  intro h
  have := congrArg Fin.val h
  simp only [OblivRAM.Word.zero, OblivRAM.Word.ofNat] at this
  have h2 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  omega
theorem dec_nrm (hw : 1 ≤ w) (e : Ent w) : decElem (nrm e) = decElem e :=
  CircA1.decElem_encElem' hw _
theorem mk_nrm (hw : 1 ≤ w) (e : Ent w) : mkW (nrm e 0) = (decElem (nrm e)).isSome := by
  rw [dec_nrm hw]
  unfold nrm
  cases decElem e with
  | none =>
    simp only [encElem, mkW, Option.isSome_none]
    exact decide_eq_false fun h => ofNat1_ne hw h.symm
  | some kv => simp [encElem, mkW]
theorem runD_prune {c : Circuit (OblivRAM.Word w)} (hc : c.Deterministic) (mem : Mem w) :
    runD (PerfORAM.prune c) mem = runD c mem := by
  have hp : (PerfORAM.prune c).Deterministic := fun g hg => hc g (PerfORAM.mem_prune hg)
  have h1 : PerfORAM.RunD c mem = PMF.pure (runD c mem) :=
    PerfORAM.RunD_det _ _ _ fun t => run_eq_runD c hc t mem
  have h2 : PerfORAM.RunD (PerfORAM.prune c) mem = PMF.pure (runD (PerfORAM.prune c) mem) :=
    PerfORAM.RunD_det _ _ _ fun t => run_eq_runD _ hp t mem
  have h3 := PerfORAM.RunD_prune c mem
  rw [h1, h2] at h3
  have := (PMF.mem_support_pure_iff (runD c mem) (runD (PerfORAM.prune c) mem)).1
    (by rw [← h3]; exact (PMF.mem_support_pure_iff _ _).2 rfl)
  exact this
theorem cmpK_props (hC : PerfORAM.CompactStmt) (S W Q : ℕ) :
    (cmpK (w := w) hC S W Q).Deterministic ∧ (cmpK (w := w) hC S W Q).MaxArity 8 ∧
      (cmpK (w := w) hC S W Q).cost ≤ 2 * (2 ^ 1000 * 3 * S) ∧ CkPos.PosAr (cmpK (w := w) hC S W Q) ∧
      ∀ g ∈ cmpK (w := w) hC S W Q, ∀ i, (W ≤ g.addr i ∧ g.addr i < W + 3 * S) ∨
        (Q ≤ g.addr i ∧ g.addr i < Q + 2 ^ 1000 * 3 * S) := by
  unfold cmpK
  split_ifs with h
  · obtain ⟨hd, ha, hc, hadr, -⟩ :=
      Classical.choose_spec (PerfORAM.compact_place hC w 3 S W Q (by norm_num) (mkW (w := w)) h.1 h.2)
    refine ⟨fun g hg => hd g (PerfORAM.mem_prune hg), fun g hg => ha g (PerfORAM.mem_prune hg),
      by rw [PerfORAM.prune_cost]; exact hc, fun g hg => ?_, fun g hg => hadr g (PerfORAM.mem_prune hg)⟩
    have := (List.mem_filter.1 hg).2
    simp only [ne_eq, decide_eq_true_eq] at this
    omega
  · exact ⟨det_nil, arity_nil 8, by simp [cost_nil], CkPos.pos_nil, fun g hg => by simp at hg⟩
theorem cmpK_run (hC : PerfORAM.CompactStmt) (S W Q : ℕ) (h : CmpH (w := w) S W Q) :
    ∃ σ : (Fin S → Bool) → Equiv.Perm (Fin S),
      (∀ x : Fin S → Rec w 3, OptCompact.IsTightCompaction (fun r => mkW (OptCompact.header (by norm_num) r)) x
        (x ∘ σ (fun i => mkW (OptCompact.header (by norm_num) (x i))))) ∧
      ∀ mem : Mem w, (∀ a, Q ≤ a → a < Q + 2 ^ 1000 * 3 * S → mem a = OblivRAM.Word.zero w) →
        runD (cmpK hC S W Q) mem = PerfORAM.writeRecs mem W (readRecs w 3 S W mem ∘
          σ (fun i => mkW (OptCompact.header (by norm_num) (readRecs w 3 S W mem i)))) := by
  have hs := Classical.choose_spec (PerfORAM.compact_place hC w 3 S W Q (by norm_num) (mkW (w := w)) h.1 h.2)
  obtain ⟨hd, -, -, -, σ, hT, hr⟩ := hs
  refine ⟨σ, hT, fun mem hz => ?_⟩
  unfold cmpK
  rw [dif_pos h, runD_prune hd]
  obtain ⟨t⟩ := CircC.tapeNE (Classical.choose
    (PerfORAM.compact_place hC w 3 S W Q (by norm_num) (mkW (w := w)) h.1 h.2))
  rw [← run_eq_runD _ hd t mem]
  exact hr mem t hz
theorem cpA_length (W k : ℕ) : (cpA W k).length = k := by simp [cpA]
theorem runD_fill (lo len : ℕ) (mem : Mem w) :
    runD (PerfORAM.Circ.fillC lo len (OblivRAM.Word.zero w)) mem =
      fun a => if lo ≤ a ∧ a < lo + len then OblivRAM.Word.zero w else mem a := by
  obtain ⟨t⟩ := CircC.tapeNE (PerfORAM.Circ.fillC lo len (OblivRAM.Word.zero w))
  rw [← run_eq_runD _ (PerfORAM.Circ.fillC_det _ _ _) t mem]
  exact PerfORAM.Circ.run_fillC lo _ len t mem
theorem arr_get {m : Mem w} {d n : ℕ} {l : List (Ent w)} (h : arr m d n = l) (j : ℕ) (hj : j < n) :
    entAt m d j = l[j]'(by rw [← h, arr_length]; exact hj) := by
  have := List.getElem_of_eq h (by rw [arr_length]; exact hj)
  simpa [arr] using this
theorem gC_at (A : List ℕ) (W : ℕ) (mem : Mem w) (hA : ∀ b ∈ A, b + 3 ≤ W ∨ W + 3 * A.length ≤ b)
    (j : ℕ) (hj : j < A.length) : entAt (runD (gC A W) mem) W j = nrm (entAt mem (A.getD j 0) 0) := by
  rw [arr_get (gC_spec A W mem hA).2 j hj, List.getElem_map, List.getD_eq_getElem _ _ hj]
theorem cpA_getD (W k j : ℕ) (hj : j < k) : (cpA W k).getD j 0 = W + 3 * j := by
  rw [List.getD_eq_getElem _ _ (by rw [cpA_length]; exact hj)]; simp [cpA]
def PreC (Z : List (Elem w)) : Prop :=
  ∀ i j (hi : i < Z.length) (hj : j < Z.length), i ≤ j → (Z[j]).isSome → (Z[i]).isSome
def outI (Z : List (Elem w)) (nT : ℕ) : Fin nT → Elem w :=
  fun j => if h : j.val < Z.length then Z[j.val] else none
theorem pos_fillC (lo len : ℕ) : CkPos.PosAr (PerfORAM.Circ.fillC (W := OblivRAM.Word w) lo len (OblivRAM.Word.zero w)) := by
  intro g hg; simp only [PerfORAM.Circ.fillC, List.mem_map] at hg; obtain ⟨i, -, rfl⟩ := hg
  simp [PerfORAM.Circ.setGate]
theorem readArr_view (b Sp n : ℕ) (m : Mem w) (h : 3 * n ≤ Sp) :
    readArr n (view b Sp m) = readArrAt b n m := by
  funext j
  simp only [readArr, readArrAt, view]
  congr 1; funext c
  have := j.2; have := c.2
  rw [if_pos (by omega)]; congr 1; omega
end Headline.CircB
end
section
set_option autoImplicit false
namespace Headline.Exch
open Equiv
variable {α : Type}
section exch
variable [DecidableEq α] (mark : α → Bool) (z : α) {S T : ℕ}
  (σc : (Fin S → Bool) → Perm (Fin S))
def cmpT (y : Fin S → α) : Fin T → α :=
  fun j => if h : j.val < S then y (σc (fun i => mark (y i)) ⟨j.val, h⟩) else z
abbrev Gs (u : Fin T → α) := {ρ : Perm (Fin T) // ∀ i, mark (u i) = false → ρ i = i}
instance instNonemptyGs (u : Fin T → α) : Nonempty (Gs mark u) := ⟨⟨1, fun _ _ => rfl⟩⟩
end exch
end Headline.Exch
end
section
set_option autoImplicit false
namespace Headline.Shuf
open OblivCircuit PerfORAM PerfORAM.Circ Equiv
variable {w : ℕ}
theorem toReal_map {T β : Type} [Fintype T] [Nonempty T] (F : T → β) (y : β) :
    ((PMF.uniformOfFintype T).map F y).toReal = uprob (fun t => F t = y) := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  unfold uprob
  simp only [ENNReal.toReal_natCast, div_eq_mul_inv]
  simp_rw [eq_comm (a := y)]
theorem map_eq_of_uprob {A B β : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (F : A → β) (G : B → β) (h : ∀ y, uprob (fun a => F a = y) = uprob (fun b => G b = y)) :
    (PMF.uniformOfFintype A).map F = (PMF.uniformOfFintype B).map G := by
  ext y
  have h1 := toReal_map F y
  have h2 := toReal_map G y
  rw [h y] at h1
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 (h1.trans h2.symm)
theorem range_of_map_eq {A B β : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (F : A → β) (G : B → β) (h : (PMF.uniformOfFintype A).map F = (PMF.uniformOfFintype B).map G)
    (a : A) : ∃ b, G b = F a := by
  have : F a ∈ ((PMF.uniformOfFintype A).map F).support := by
    rw [PMF.support_map]; exact ⟨a, by simp, rfl⟩
  rw [h, PMF.support_map] at this
  obtain ⟨b, -, hb⟩ := this
  exact ⟨b, hb⟩
def zW (Q B : ℕ) (mem : ℕ → Word w) : ℕ → Word w :=
  fun a => if Q ≤ a ∧ a < Q + B then Word.zero w else mem a
theorem renP_run (c0 : Circuit (Word w)) (s n B S Q : ℕ) (hs : 0 < s) (hB : c0.cost ≤ B)
    (h : S + s * n ≤ Q ∨ Q + B ≤ S) (t : (renP c0 (s * n) B S Q h).Tape) (mem : ℕ → Word w)
    (hz : ∀ a, Q ≤ a → a < Q + B → mem a = Word.zero w) (a : ℕ) (ha : ¬ (Q ≤ a ∧ a < Q + B)) :
    (renP c0 (s * n) B S Q h).run t mem a = writeRecs mem S (OptShuffle.output c0
      (tapeRen _ _ c0 (tapeRen _ _ (cmpC c0 (s * n)) t)) (readRecs w s n S mem)) a := by
  have hinj := placeMap_inj (s * n) B S Q h
  have hlt : ∀ g ∈ cmpC c0 (s * n), ∀ i, g.addr i < s * n + B := by
    intro g hg i; have := cmpC_addr_lt c0 (s * n) g hg i; omega
  unfold writeRecs
  by_cases hA : S ≤ a ∧ a < S + s * n
  · rw [dif_pos hA]
    obtain ⟨b, rfl⟩ : ∃ b, a = S + b := ⟨a - S, by omega⟩
    have hb : b < s * n := by omega
    have e1 := congrFun (run_renC_img (placeMap (s * n) B S Q) hinj (cmpC c0 (s * n)) t mem) b
    have hpb : placeMap (s * n) B S Q b = S + b := by simp [placeMap, hb]
    simp only [hpb] at e1
    unfold renP
    rw [e1, cmpC_spec c0 (s * n) (Word.zero w) _ _ (fun a h1 h2 => by
      apply hz
      · simp only [placeMap]; rw [if_neg (by omega), if_pos (by omega)]; omega
      · simp only [placeMap]; rw [if_neg (by omega), if_pos (by omega)]; omega) b hb]
    have hview : (fun b => if b < s * n then mem (placeMap (s * n) B S Q b) else Word.zero w) =
        loadRecs (readRecs w s n S mem) := by
      rw [← readRecs_view_load hs]
      funext b; split_ifs with h
      · simp [placeMap, h, Nat.add_comm]
      · rfl
    rw [hview]
    unfold OptShuffle.output readRecs
    congr 1
    have := Nat.div_add_mod b s
    simp only [Nat.add_sub_cancel_left]; omega
  · rw [dif_neg hA]
    apply run_untouched
    intro g hg i heq
    simp only [renP, renC, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    have := hlt g' hg' i
    revert heq
    show placeMap _ _ _ _ (g'.addr i) ≠ a
    unfold placeMap; split_ifs <;> omega
theorem uniform_map_snd {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    (PMF.uniformOfFintype (A × B)).map Prod.snd = PMF.uniformOfFintype B := by
  have : (Prod.snd : A × B → B) = Prod.fst ∘ Equiv.prodComm A B := rfl
  rw [this, map_uniform_equiv, uniform_map_fst]
theorem readRecs_zW (s n S Q B : ℕ) (mem : ℕ → Word w) (h : S + s * n ≤ Q ∨ Q + B ≤ S) :
    readRecs w s n S (zW Q B mem) = readRecs w s n S mem := by
  funext i j
  simp only [readRecs, zW]
  have hi := i.2; have hj := j.2
  have : s * i.val + j.val < s * n := by
    calc s * i.val + j.val < s * i.val + s := by omega
      _ = s * (i.val + 1) := by ring
      _ ≤ s * n := Nat.mul_le_mul_left _ (by omega)
  rw [if_neg (by omega)]
theorem plc_law (c0 : Circuit (Word w)) (s n B S Q : ℕ) (hs : 0 < s) (hB : c0.cost ≤ B)
    (h : S + s * n ≤ Q ∨ Q + B ≤ S) (mem : ℕ → Word w) :
    RunD (plc c0 (s * n) B S Q) mem = (PMF.uniformOfFintype c0.Tape).map
      (fun u => writeRecs (zW Q B mem) S (OptShuffle.output c0 u (readRecs w s n S mem))) := by
  unfold plc
  rw [dif_pos h, RunD_prune]
  set A := fillC Q B (Word.zero w)
  set Bc := renP c0 (s * n) B S Q h
  set G := fun u => writeRecs (zW Q B mem) S (OptShuffle.output c0 u (readRecs w s n S mem))
  let φ : (A ++ (Bc ++ A)).Tape ≃ A.Tape × (c0.Tape × A.Tape) :=
    (tapeAppend A (Bc ++ A)).trans ((Equiv.refl _).prodCongr ((tapeAppend Bc A).trans
      (((tapeRen _ _ (cmpC c0 (s * n))).trans (tapeRen _ _ c0)).prodCongr (Equiv.refl _))))
  have hrun : (fun t => Circuit.run (A ++ (Bc ++ A)) t mem) = (G ∘ Prod.fst ∘ Prod.snd) ∘ φ := by
    funext t
    rw [run_append, run_append, run_fillC, run_fillC]
    funext a
    simp only [Function.comp, G, φ, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Prod.map_fst, Prod.map_snd, id]
    by_cases ha : Q ≤ a ∧ a < Q + B
    · rw [if_pos ha]
      unfold writeRecs
      rw [dif_neg (by omega)]
      simp only [zW]; rw [if_pos ha]
    · rw [if_neg ha]
      have := renP_run c0 s n B S Q hs hB h ((tapeAppend Bc A) (tapeAppend A (Bc ++ A) t).2).1 (zW Q B mem)
        (fun a h1 h2 => by simp only [zW]; rw [if_pos ⟨h1, h2⟩]) a ha
      rw [readRecs_zW s n S Q B mem h] at this
      exact this
  unfold RunD
  rw [hrun, map_uniform_equiv, ← PMF.map_comp, ← PMF.map_comp, uniform_map_snd, uniform_map_fst]
theorem plc_props (c0 : Circuit (Word w)) (m B S Q : ℕ) (hk : c0.MaxArity 8)
    (hm : c0.MaxSample (2 ^ w)) (hB : c0.cost ≤ B) :
    (plc c0 m B S Q).MaxArity 8 ∧ (plc c0 m B S Q).MaxSample (2 ^ w) ∧
      (plc c0 m B S Q).cost ≤ c0.cost + 2 * B ∧ OblivRAMLib.CkPos.PosAr (plc c0 m B S Q) ∧
      (∀ g ∈ plc c0 m B S Q, ∀ i, (S ≤ g.addr i ∧ g.addr i < S + m) ∨ (Q ≤ g.addr i ∧ g.addr i < Q + B)) ∧
      (plc c0 m B S Q).length ≤ c0.cost + 2 * B := by
  unfold plc
  split_ifs with h
  · set c1 := fillC Q B (Word.zero w) ++ (renP c0 m B S Q h ++ fillC Q B (Word.zero w))
    have hc1 : c1.cost = c0.cost + 2 * B := by
      simp only [c1, cost_append, fillC_cost, renP, renC_cost, cmpC_cost]; ring
    have hmem : ∀ g ∈ c1, (g ∈ fillC Q B (Word.zero w)) ∨ g ∈ renP c0 m B S Q h := by
      intro g hg
      simp only [c1, List.mem_append] at hg
      rcases hg with hg | hg | hg
      · exact Or.inl hg
      · exact Or.inr hg
      · exact Or.inl hg
    refine ⟨fun g hg => ?_, fun g hg => ?_, ?_, fun g hg => ?_, fun g hg i => ?_, ?_⟩
    · rcases hmem g (mem_prune hg) with hg | hg
      · exact (fillC_arity _ _ _ g hg).trans (by norm_num)
      · exact renC_arity (renC_arity hk _ _) _ _ g hg
    · rcases hmem g (mem_prune hg) with hg | hg
      · rw [fillC_det _ _ _ g hg]; exact Nat.one_le_two_pow
      · exact renC_sample (renC_sample hm _ _) _ _ g hg
    · rw [prune_cost, hc1]
    · have := (List.mem_filter.1 hg).2
      simp only [ne_eq, decide_eq_true_eq] at this
      omega
    · rcases hmem g (mem_prune hg) with hg | hg
      · right; exact fillC_addr _ _ _ g hg i
      · simp only [renP, renC, List.mem_map] at hg
        obtain ⟨g', hg', rfl⟩ := hg
        have := cmpC_addr_lt c0 m g' hg' i
        have e : (renGate g' (placeMap m B S Q) (placeMap_inj m B S Q h)).addr i =
            placeMap m B S Q (g'.addr i) := rfl
        rw [e]
        unfold placeMap
        split_ifs with h1 h2
        · left; omega
        · right; omega
        · exfalso; omega
    · rw [← hc1]; exact prune_length c1
  · refine ⟨fun g hg => by simp at hg, fun g hg => by simp at hg, by simp [Circuit.cost],
      fun g hg => by simp at hg, fun g hg => by simp at hg, by simp⟩
end Headline.Shuf
end
section
set_option autoImplicit false
namespace Headline.CircBS
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB OblivCircuit OptCompactLib Equiv
variable {w : ℕ}
theorem orp0_spec (hO : PerfORAM.ORPStmt) (n : ℕ) (h : n < 2 ^ w) :
    ∃ c : Circuit (OblivRAM.Word w), orp0 hO n = c ∧ c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * 3 * n * (Nat.clog 2 n + 1) ∧
      ∀ x : Fin n → Rec w 3, (PMF.uniformOfFintype c.Tape).map (fun t => OptShuffle.output c t x) =
        (PMF.uniformOfFintype (Perm (Fin n))).map (fun π : Perm (Fin n) => x ∘ π) := by
  refine ⟨_, by unfold orp0; rw [dif_pos h], ?_⟩
  obtain ⟨ha, hs, hc, hp⟩ := Classical.choose_spec (hO w 3 n (by norm_num) h)
  refine ⟨ha, hs, hc, fun x => Shuf.map_eq_of_uprob _ _ fun y => ?_⟩
  exact hp x y
theorem mul0_spec (hM : Shuf.MultiStmt) {k : ℕ} (ns : Fin k → ℕ) (h : ∑ i, ns i < 2 ^ w) :
    ∃ c : Circuit (OblivRAM.Word w), mul0 hM ns = c ∧ c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * 3 * ∑ i : Fin k, (k - (i : ℕ)) * ns i ∧
      ∀ x : Fin (∑ i, ns i) → Rec w 3,
        (PMF.uniformOfFintype (((i : Fin k) → Perm (Fin (ns i))) × c.Tape)).map
          (fun ω => OptShuffle.output c ω.2 (x ∘ OptShuffle.multiBlockPerm ns ω.1)) =
        (PMF.uniformOfFintype (Perm (Fin (∑ i, ns i)))).map (fun π : Perm (Fin (∑ i, ns i)) => x ∘ π) := by
  refine ⟨_, by unfold mul0; rw [dif_pos h], ?_⟩
  obtain ⟨ha, hs, hc, hp⟩ := Classical.choose_spec (hM w 3 k ns (by norm_num) h)
  exact ⟨ha, hs, hc, fun x => Shuf.map_eq_of_uprob _ _ fun y => hp x y⟩
def zR : Rec w 3 := fun _ => OblivRAM.Word.zero w
theorem rd0_spec (hR : Shuf.RDStmt) (n : ℕ) (h : n < 2 ^ w) :
    ∃ c : Circuit (OblivRAM.Word w), rd0 hR n = c ∧ c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1002 * 3 * n ∧
      ∀ x : Fin n → Rec w 3, (∀ i, mkR (x i) = false → x i = zR) →
        (PMF.uniformOfFintype (Exch.Gs mkR x × c.Tape)).map
          (fun ω => OptShuffle.output c ω.2 (x ∘ ω.1.1)) =
        (PMF.uniformOfFintype (Perm (Fin n))).map (fun π : Perm (Fin n) => x ∘ π) := by
  refine ⟨_, by unfold rd0; rw [dif_pos h], ?_⟩
  obtain ⟨ha, hs, hc, hp⟩ := Classical.choose_spec (hR w 3 n (by norm_num) mkW h)
  exact ⟨ha, hs, hc, fun x hx => Shuf.map_eq_of_uprob _ _ fun y => hp zR x y hx⟩
section blocks
variable {k : ℕ} (ns : Fin k → ℕ) (bs : Fin k → ℕ)
theorem adrL_length : (adrL ns bs).length = ∑ i, ns i := by simp [adrL]
theorem adrL_getD (j : Fin (∑ i, ns i)) : (adrL ns bs).getD j 0 = adr ns bs j := by
  rw [List.getD_eq_getElem _ _ (by rw [adrL_length]; exact j.2)]
  simp [adrL]
def BDisj : Prop := ∀ i j : Fin k, i ≠ j → bs i + 3 * ns i ≤ bs j ∨ bs j + 3 * ns j ≤ bs i
theorem cat_comp {α : Type} (y : (i : Fin k) → Fin (ns i) → α) (σs : (i : Fin k) → Perm (Fin (ns i))) :
    cat ns (fun i => y i ∘ σs i) = cat ns y ∘ OptShuffle.multiBlockPerm ns σs := by
  funext j
  simp only [cat, Function.comp, OptShuffle.multiBlockPerm, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  rfl
end blocks
def nrmA {n : ℕ} (x : Fin n → Rec w 3) : Fin n → Rec w 3 := fun j => nrm (x j)
theorem mkR_nrm (hw : 1 ≤ w) (r : Rec w 3) : mkR (nrm r) = mkR r := by
  have h1 := mk_nrm hw r
  rw [dec_nrm hw] at h1
  show mkW (nrm r 0) = mkW (r 0)
  rw [h1]
  unfold mkW decElem
  by_cases h : r 0 = Word.ofNat w 1
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp [h]
theorem nrm_dummy (hw : 1 ≤ w) (r : Rec w 3) (h : mkR (nrm r) = false) : nrm r = zR := by
  have h1 := mk_nrm hw r
  change mkW (nrm r 0) = false at h
  rw [h, dec_nrm hw] at h1
  unfold nrm
  cases hd : decElem r with
  | none => rfl
  | some kv => rw [hd] at h1; simp at h1
theorem RunD_detA {c c' : Circuit (OblivRAM.Word w)} (hc : c.Deterministic) (m : Mem w) :
    PerfORAM.RunD (c ++ c') m = PerfORAM.RunD c' (runD c m) := by
  rw [PerfORAM.RunD_append, PerfORAM.RunD_det c m (runD c m) (fun t => run_eq_runD c hc t m), PMF.pure_bind]
theorem RunD_detE {c : Circuit (OblivRAM.Word w)} (hc : c.Deterministic) (m : Mem w) :
    PerfORAM.RunD c m = PMF.pure (runD c m) :=
  PerfORAM.RunD_det c m (runD c m) (fun t => run_eq_runD c hc t m)
theorem RunD_plcA (c0 c' : Circuit (OblivRAM.Word w)) (s n B S Q : ℕ) (hs : 0 < s) (hB : c0.cost ≤ B)
    (h : S + s * n ≤ Q ∨ Q + B ≤ S) (m : Mem w) :
    PerfORAM.RunD (Shuf.plc c0 (s * n) B S Q ++ c') m = (PMF.uniformOfFintype c0.Tape).bind fun u =>
      PerfORAM.RunD c' (PerfORAM.writeRecs (Shuf.zW Q B m) S (OptShuffle.output c0 u (readRecs w s n S m))) := by
  rw [PerfORAM.RunD_append, Shuf.plc_law c0 s n B S Q hs hB h m, PMF.bind_map]; rfl
theorem det_zBlk_aux {k : ℕ} (bs rz : Fin k → ℕ) : ∀ l : List (Fin k),
    Circuit.Deterministic (l.flatMap fun i => PerfORAM.Circ.fillC (W := OblivRAM.Word w) (bs i) (rz i)
      (OblivRAM.Word.zero w)) ∧
    ∀ m : Mem w, runD (l.flatMap fun i => PerfORAM.Circ.fillC (bs i) (rz i) (OblivRAM.Word.zero w)) m =
      fun a => if ∃ i ∈ l, bs i ≤ a ∧ a < bs i + rz i then OblivRAM.Word.zero w else m a := by
  intro l
  induction l with
  | nil => exact ⟨fun g hg => by simp at hg, fun m => by funext a; rw [if_neg (by simp)]; rfl⟩
  | cons j l ih =>
    refine ⟨?_, fun m => ?_⟩
    · rw [List.flatMap_cons]; exact det_append (PerfORAM.Circ.fillC_det _ _ _) ih.1
    · rw [List.flatMap_cons, runD_append, runD_fill, ih.2]
      funext a
      by_cases h1 : bs j ≤ a ∧ a < bs j + rz j
      · rw [if_pos (show ∃ i ∈ j :: l, bs i ≤ a ∧ a < bs i + rz i from ⟨j, List.mem_cons_self .., h1⟩)]
        split_ifs <;> rfl
      · rw [if_neg h1]
        congr 1
        apply propext
        constructor
        · rintro ⟨i, hi, h⟩; exact ⟨i, List.mem_cons_of_mem _ hi, h⟩
        · rintro ⟨i, hi, h⟩
          rcases List.mem_cons.1 hi with rfl | hi
          · exact absurd h h1
          · exact ⟨i, hi, h⟩
theorem det_zBlk {k : ℕ} (bs rz : Fin k → ℕ) : (zBlk (w := w) bs rz).Deterministic :=
  (det_zBlk_aux bs rz _).1
theorem runD_zBlk {k : ℕ} (bs rz : Fin k → ℕ) (m : Mem w) :
    runD (zBlk bs rz) m = fun a => if ∃ i, bs i ≤ a ∧ a < bs i + rz i then OblivRAM.Word.zero w else m a := by
  unfold zBlk
  rw [(det_zBlk_aux bs rz (List.finRange k)).2 m]
  funext a; simp
section circ
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} (ns bs rz : Fin (k + 1) → ℕ) (W Q tb tSp nT : ℕ)
def gath (mem : Mem w) : Fin (Sz ns) → Rec w 3 := fun j => nrm (entAt mem (adr ns bs j) 0)
def clean (mem : Mem w) : Mem w := fun a =>
  if (Q ≤ a ∧ a < Q + Bq ns nT) ∨ (W ≤ a ∧ a < W + 3 * Sz ns) ∨ (tb ≤ a ∧ a < tb + tSp) ∨
      (∃ i, bs i ≤ a ∧ a < bs i + rz i) then OblivRAM.Word.zero w else mem a
variable {ns bs rz W Q tb tSp nT}
theorem B_le (h : BSL (w := w) ns bs rz W Q tb tSp nT) :
    Bo ns ≤ Bq ns nT ∧ Bm ns ≤ Bq ns nT ∧ Bc ns ≤ Bq ns nT ∧ Br nT ≤ Bq ns nT := by
  unfold Bq; omega
theorem adr_lt (j : Fin (∑ i, ns i)) :
    ∃ i, bs i ≤ adr ns bs j ∧ adr ns bs j + 3 ≤ bs i + 3 * ns i := by
  refine ⟨(finSigmaFinEquiv.symm j).1, ?_, ?_⟩
  · unfold adr; omega
  · unfold adr; have := (finSigmaFinEquiv.symm j).2.2; omega
theorem hA_gath (h : BSL (w := w) ns bs rz W Q tb tSp nT) :
    ∀ b ∈ adrL ns bs, b + 3 ≤ W ∨ W + 3 * (adrL ns bs).length ≤ b := by
  intro b hb
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
  rw [adrL_length]
  obtain ⟨i, h1, h2⟩ := adr_lt (ns := ns) (bs := bs) j
  have := h.hrz i
  rcases h.hBW i with h3 | h3
  · left; omega
  · right; show W + 3 * Sz ns ≤ _; omega
theorem readRecs_gath (h : BSL (w := w) ns bs rz W Q tb tSp nT) (mem : Mem w) :
    readRecs w 3 (Sz ns) W (runD (gC (adrL ns bs) W) mem) = gath ns bs mem := by
  funext j c
  have e := congrFun (gC_at (adrL ns bs) W mem (hA_gath h) j (by rw [adrL_length]; exact j.2)) c
  simp only [entAt] at e
  simp only [readRecs, gath]
  rw [show W + 3 * (j : ℕ) + (c : ℕ) = W + 3 * j + c from rfl, e, adrL_getD]
theorem readRecs_zgath (h : BSL (w := w) ns bs rz W Q tb tSp nT) (mem : Mem w) :
    readRecs w 3 (Sz ns) W (runD (zBlk bs rz) (runD (gC (adrL ns bs) W) mem)) = gath ns bs mem := by
  rw [← readRecs_gath h mem, runD_zBlk]
  funext j c
  simp only [readRecs]
  have hj := j.2; have hc := c.2
  rw [if_neg]
  rintro ⟨i, h1, h2⟩
  rcases h.hBW i with h3 | h3 <;> omega
theorem rest_law (h : BSL (w := w) ns bs rz W Q tb tSp nT) :
    ∃ σc : (Fin (Sz ns) → Bool) → Perm (Fin (Sz ns)),
      (∀ y : Fin (Sz ns) → Rec w 3, ∀ i j : Fin (Sz ns), i ≤ j →
        mkR (y (σc (fun k => mkR (y k)) j)) = true → mkR (y (σc (fun k => mkR (y k)) i)) = true) ∧
      ∀ mem : Mem w, PerfORAM.RunD (rest hM hC hR ns bs rz W Q tb tSp nT) mem =
        (PMF.uniformOfFintype (mul0 hM ns).Tape).bind fun tm =>
          (PMF.uniformOfFintype (rd0 (w := w) hR nT).Tape).map fun tr =>
            PerfORAM.writeRecs (clean ns bs rz W Q tb tSp nT mem) tb
              (OptShuffle.output (rd0 hR nT) tr (Exch.cmpT (T := nT) mkR zR σc
                (nrmA (OptShuffle.output (mul0 hM ns) tm (gath ns bs mem))))) := by
  obtain ⟨σ, hT, hr⟩ := cmpK_run hC (Sz ns) W Q ⟨h.hS, by have := (B_le h).2.2.1; unfold Bc at this; rcases h.hWQ with h1 | h1 <;> [left; right] <;> omega⟩
  refine ⟨σ, fun y i j hij hj => (hT y).2 i j hij hj, fun mem => ?_⟩
  have hBl := B_le h
  have hcM : (mul0 (w := w) hM ns).cost ≤ Bm ns := by
    obtain ⟨c, hc, -, -, h1, -⟩ := mul0_spec (w := w) hM ns h.hS; rw [hc]; exact h1
  have hcR : (rd0 (w := w) hR nT).cost ≤ Br nT := by
    obtain ⟨c, hc, -, -, h1, -⟩ := rd0_spec (w := w) hR nT h.hnT; rw [hc]; exact h1
  have hWQm : W + 3 * Sz ns ≤ Q ∨ Q + Bm ns ≤ W := by rcases h.hWQ with h1 | h1 <;> [left; right] <;> omega
  have hTQr : tb + 3 * nT ≤ Q ∨ Q + Br nT ≤ tb := by
    have := h.hTs; rcases h.hQT with h1 | h1 <;> [right; left] <;> omega
  unfold rest
  rw [RunD_detA (det_gC _ _), RunD_detA (det_zBlk bs rz),
    RunD_plcA (mul0 hM ns) _ 3 (Sz ns) (Bm ns) W Q (by norm_num) hcM hWQm]
  refine congrArg (PMF.bind _) (funext fun tm => ?_)
  rw [RunD_detA (PerfORAM.Circ.fillC_det _ _ _), RunD_detA (cmpK_props hC _ _ _).1,
    RunD_detA (PerfORAM.Circ.fillC_det _ _ _), RunD_detA (det_gC _ _),
    RunD_plcA (rd0 hR nT) _ 3 nT (Br nT) tb Q (by norm_num) hcR hTQr]
  refine congrArg (PMF.bind _) (funext fun tr => ?_)
  rw [RunD_detE (det_append (PerfORAM.Circ.fillC_det _ _ _) (PerfORAM.Circ.fillC_det _ _ _))]
  refine congrArg PMF.pure ?_
  have hBl' := hBl
  obtain ⟨hBo, hBm, hBc, hBr⟩ := hBl'
  have hTs := h.hTs
  rw [readRecs_zgath h mem]
  set m1 := runD (gC (adrL ns bs) W) mem with hm1
  obtain ⟨hf1, -⟩ := gC_spec (adrL ns bs) W mem (hA_gath h)
  rw [adrL_length] at hf1
  set m1z := runD (zBlk bs rz) m1 with hm1z
  set y := OptShuffle.output (mul0 hM ns) tm (gath ns bs mem) with hy0
  set m2 := PerfORAM.writeRecs (Shuf.zW Q (Bm ns) m1z) W y with hm2
  rw [runD_fill Q (Bc ns)]
  set m3a : Mem w := fun a => if Q ≤ a ∧ a < Q + Bc ns then OblivRAM.Word.zero w else m2 a with hm3a
  have hy : readRecs w 3 (Sz ns) W m3a = y := by
    funext j c
    have hj := j.2; have hc := c.2
    have hlt : 3 * (j : ℕ) + c < 3 * Sz ns := by omega
    simp only [readRecs, m3a]
    rw [if_neg (by rcases h.hWQ with h1 | h1 <;> omega)]
    exact PerfORAM.writeRecs_apply_in _ _ _ j c
  rw [hr m3a (fun a h1 h2 => by simp only [m3a]; rw [if_pos ⟨h1, h2⟩]), hy]
  set σy := σ (fun i => mkW (OptCompact.header (by norm_num) (y i))) with hσy
  set m3 := PerfORAM.writeRecs m3a W (y ∘ σy) with hm3
  rw [runD_fill tb tSp]
  set m4a : Mem w := fun a => if tb ≤ a ∧ a < tb + tSp then OblivRAM.Word.zero w else m3 a with hm4a
  set kk := min nT (Sz ns) with hkk
  have hAk : ∀ b ∈ cpA W kk, b + 3 ≤ tb ∨ tb + 3 * (cpA W kk).length ≤ b := by
    intro b hb
    simp only [cpA, List.mem_map, List.mem_range] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    rw [cpA_length]
    have : kk ≤ Sz ns := min_le_right _ _
    have : kk ≤ nT := min_le_left _ _
    rcases h.hWT with h1 | h1 <;> omega
  obtain ⟨hf5, -⟩ := gC_spec (cpA W kk) tb m4a hAk
  rw [cpA_length] at hf5
  set m4 := runD (gC (cpA W kk) tb) m4a with hm4
  have hmk : (fun k => mkR (nrmA y k)) = fun i => mkW (OptCompact.header (by norm_num) (y i)) := by
    funext i; exact mkR_nrm h.hw (y i)
  have hu : readRecs w 3 nT tb m4 = Exch.cmpT mkR zR σ (nrmA y) := by
    funext j c
    have hj := j.2; have hc := c.2
    simp only [readRecs, Exch.cmpT]
    rw [hmk]
    by_cases hjS : (j : ℕ) < Sz ns
    · rw [dif_pos hjS]
      have hjk : (j : ℕ) < kk := lt_min hj hjS
      have e := congrFun (gC_at (cpA W kk) tb m4a hAk j (by rw [cpA_length]; exact hjk)) c
      simp only [entAt] at e
      rw [← hm4] at e
      rw [e, cpA_getD W kk _ hjk]
      simp only [nrmA, ← hσy]
      congr 1
      funext c'
      simp only [entAt, m4a]
      have hc' := c'.2
      rw [if_neg (by rcases h.hWT with h1 | h1 <;> omega)]
      simp only [m3]
      rw [show W + 3 * (j : ℕ) + 3 * 0 + (c' : ℕ) = W + 3 * j + c' by ring]
      exact PerfORAM.writeRecs_apply_in _ _ _ ⟨j, hjS⟩ c'
    · rw [dif_neg hjS]
      rw [hf5 _ (Or.inr (by have : kk ≤ Sz ns := min_le_right _ _; omega))]
      simp only [m4a]
      rw [if_pos (by omega)]
      rfl
  rw [hu, runD_append, runD_fill Q (Bq ns nT), runD_fill W (3 * Sz ns)]
  set v := OptShuffle.output (rd0 hR nT) tr (Exch.cmpT mkR zR σ (nrmA y)) with hv
  funext a
  beta_reduce
  by_cases hA : tb ≤ a ∧ a < tb + 3 * nT
  · obtain ⟨i, c, rfl⟩ := PerfORAM.region_cases (s := 3) (n := nT) tb a hA
    have hi := i.2; have hc := c.2
    have n2 : ¬ (W ≤ tb + 3 * (i : ℕ) + c ∧ tb + 3 * (i : ℕ) + c < W + 3 * Sz ns) := by
      rcases h.hWT with h1 | h1 <;> omega
    have n3 : ¬ (Q ≤ tb + 3 * (i : ℕ) + c ∧ tb + 3 * (i : ℕ) + c < Q + Bq ns nT) := by
      rcases h.hQT with h1 | h1 <;> omega
    rw [if_neg n2, if_neg n3, PerfORAM.writeRecs_apply_in, PerfORAM.writeRecs_apply_in]
  · have hout : a < tb ∨ tb + 3 * nT ≤ a := by omega
    rw [PerfORAM.writeRecs_apply_out (clean ns bs rz W Q tb tSp nT mem) tb _ a hout,
      PerfORAM.writeRecs_apply_out (Shuf.zW Q (Br nT) m4) tb _ a hout]
    unfold clean
    beta_reduce
    by_cases hW : W ≤ a ∧ a < W + 3 * Sz ns
    · rw [if_pos hW, if_pos (Or.inr (Or.inl hW))]
    rw [if_neg hW]
    by_cases hQ : Q ≤ a ∧ a < Q + Bq ns nT
    · rw [if_pos hQ, if_pos (Or.inl hQ)]
    rw [if_neg hQ]
    have nQr : ¬ (Q ≤ a ∧ a < Q + Br nT) := fun h' => hQ ⟨h'.1, by omega⟩
    show (if Q ≤ a ∧ a < Q + Br nT then OblivRAM.Word.zero w else m4 a) = _
    rw [if_neg nQr, hf5 a (by have : kk ≤ nT := min_le_left _ _; omega)]
    show (if tb ≤ a ∧ a < tb + tSp then OblivRAM.Word.zero w else m3 a) = _
    by_cases hT' : tb ≤ a ∧ a < tb + tSp
    · rw [if_pos hT', if_pos (Or.inr (Or.inr (Or.inl hT')))]
    rw [if_neg hT']
    have hWo : a < W ∨ W + 3 * Sz ns ≤ a := by omega
    rw [hm3, PerfORAM.writeRecs_apply_out _ _ _ _ hWo]
    have nQc : ¬ (Q ≤ a ∧ a < Q + Bc ns) := fun h' => hQ ⟨h'.1, by omega⟩
    show (if Q ≤ a ∧ a < Q + Bc ns then OblivRAM.Word.zero w else m2 a) = _
    rw [if_neg nQc, hm2, PerfORAM.writeRecs_apply_out _ _ _ _ hWo]
    have nQm : ¬ (Q ≤ a ∧ a < Q + Bm ns) := fun h' => hQ ⟨h'.1, by omega⟩
    show (if Q ≤ a ∧ a < Q + Bm ns then OblivRAM.Word.zero w else m1z a) = _
    rw [if_neg nQm, hm1z, runD_zBlk]
    beta_reduce
    by_cases hB : ∃ i, bs i ≤ a ∧ a < bs i + rz i
    · rw [if_pos hB, if_pos (Or.inr (Or.inr (Or.inr hB)))]
    rw [if_neg hB, if_neg (show ¬ ((Q ≤ a ∧ a < Q + Bq ns nT) ∨ (W ≤ a ∧ a < W + 3 * Sz ns) ∨
      (tb ≤ a ∧ a < tb + tSp) ∨ ∃ i, bs i ≤ a ∧ a < bs i + rz i) from fun h' => by
        rcases h' with h' | h' | h' | h'
        · exact hQ h'
        · exact hW h'
        · exact hT' h'
        · exact hB h')]
    exact hf1 a hWo
end circ
end Headline.CircBS
namespace Headline.CircBS
open OblivCircuit OptCompactLib Headline.CircB
variable {w : ℕ}
def OkC (c : Circuit (OblivRAM.Word w)) : Prop :=
  c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧ OblivRAMLib.CkPos.PosAr c
theorem okC_append {c₁ c₂ : Circuit (OblivRAM.Word w)} (h₁ : OkC c₁) (h₂ : OkC c₂) : OkC (c₁ ++ c₂) :=
  ⟨fun g hg => (List.mem_append.1 hg).elim (h₁.1 g) (h₂.1 g),
    fun g hg => (List.mem_append.1 hg).elim (h₁.2.1 g) (h₂.2.1 g),
    OblivRAMLib.CkPos.pos_append h₁.2.2 h₂.2.2⟩
theorem okC_det {c : Circuit (OblivRAM.Word w)} (hd : c.Deterministic) (ha : c.MaxArity 8)
    (hp : OblivRAMLib.CkPos.PosAr c) : OkC c :=
  ⟨ha, fun g hg => by rw [hd g hg]; exact Nat.one_le_two_pow, hp⟩
theorem okC_fill (lo len : ℕ) : OkC (PerfORAM.Circ.fillC (W := OblivRAM.Word w) lo len (OblivRAM.Word.zero w)) :=
  okC_det (PerfORAM.Circ.fillC_det _ _ _) (fun g hg => (PerfORAM.Circ.fillC_arity _ _ _ g hg).trans (by norm_num))
    (pos_fillC _ _)
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem okC_gC (A : List ℕ) (W : ℕ) : OkC (gC (w := w) A W) :=
  okC_det (det_gC _ _) (arity_gC _ _) (OblivRAMLib.CkPos.pos_passC _)
theorem okC_zBlk {k : ℕ} (bs rz : Fin k → ℕ) : OkC (zBlk (w := w) bs rz) ∧
    (zBlk (w := w) bs rz).cost = ∑ i, rz i := by
  have : ∀ l : List (Fin k), OkC (l.flatMap fun i => PerfORAM.Circ.fillC (W := OblivRAM.Word w) (bs i) (rz i)
      (OblivRAM.Word.zero w)) ∧ Circuit.cost (l.flatMap fun i => PerfORAM.Circ.fillC (W := OblivRAM.Word w)
        (bs i) (rz i) (OblivRAM.Word.zero w)) = (l.map rz).sum := by
    intro l
    induction l with
    | nil => exact ⟨⟨fun g hg => by simp at hg, fun g hg => by simp at hg, fun g hg => by simp at hg⟩, rfl⟩
    | cons j l ih =>
      rw [List.flatMap_cons]
      refine ⟨okC_append (okC_fill _ _) ih.1, ?_⟩
      rw [PerfORAM.Circ.cost_append, PerfORAM.Circ.fillC_cost, ih.2]; simp
  refine ⟨(this _).1, ?_⟩
  unfold zBlk; rw [(this _).2, Fin.sum_univ_def]
section cost
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} (ns bs rz : Fin (k + 1) → ℕ) (W Q tb tSp nT : ℕ)
def costS : ℕ := 3 * Bo ns + 12 * Sz ns + 3 * Bm ns + 3 * Bc ns + tSp + 12 * nT + 3 * Br nT + Bq ns nT +
  3 * Sz ns + ∑ i, rz i
theorem cBs_props (hS : Sz ns < 2 ^ w) (hnT : nT < 2 ^ w) :
    OkC (w := w) (cBs hO hM hC hR ns bs rz W Q tb tSp nT) ∧
      (cBs (w := w) hO hM hC hR ns bs rz W Q tb tSp nT).cost ≤ costS ns rz tSp nT := by
  have hn0 : ns 0 < 2 ^ w := lt_of_le_of_lt (Finset.single_le_sum (fun i _ => Nat.zero_le (ns i))
    (Finset.mem_univ 0)) hS
  obtain ⟨cO, hcO, aO, sO, kO, -⟩ := orp0_spec (w := w) hO (ns 0) hn0
  obtain ⟨cM, hcM, aM, sM, kM, -⟩ := mul0_spec (w := w) hM ns hS
  obtain ⟨cR, hcR, aR, sR, kR, -⟩ := rd0_spec (w := w) hR nT hnT
  obtain ⟨pO1, pO2, pO3, pO4, -, -⟩ := Shuf.plc_props cO (3 * ns 0) (Bo ns) (bs 0) Q aO sO kO
  obtain ⟨pM1, pM2, pM3, pM4, -, -⟩ := Shuf.plc_props cM (3 * Sz ns) (Bm ns) W Q aM sM kM
  obtain ⟨pR1, pR2, pR3, pR4, -, -⟩ := Shuf.plc_props cR (3 * nT) (Br nT) tb Q aR sR kR
  obtain ⟨cd, ca, cc, cp, -⟩ := cmpK_props (w := w) hC (Sz ns) W Q
  obtain ⟨zok, zc⟩ := okC_zBlk (w := w) bs rz
  unfold cBs rest
  rw [hcO, hcM, hcR]
  refine ⟨?_, ?_⟩
  · exact okC_append ⟨pO1, pO2, pO4⟩ (okC_append (okC_gC _ _) (okC_append zok (okC_append ⟨pM1, pM2, pM4⟩
      (okC_append (okC_fill _ _) (okC_append (okC_det cd ca cp) (okC_append (okC_fill _ _)
      (okC_append (okC_gC _ _) (okC_append ⟨pR1, pR2, pR4⟩ (okC_append (okC_fill _ _)
      (okC_fill _ _))))))))))
  · simp only [PerfORAM.Circ.cost_append, PerfORAM.Circ.fillC_cost, zc]
    have h1 := cost_gC (w := w) (adrL ns bs) W
    rw [adrL_length] at h1
    have h3 := cost_gC (w := w) (cpA W (min nT (Sz ns))) tb
    rw [cpA_length] at h3
    have : min nT (Sz ns) ≤ nT := min_le_left _ _
    have cc' : (cmpK hC (Sz ns) W Q).cost ≤ 2 * Bc ns := cc
    have eO : cO.cost ≤ Bo ns := kO
    have eM : cM.cost ≤ Bm ns := kM
    have eR : cR.cost ≤ Br nT := kR
    have h1' : (gC (w := w) (adrL ns bs) W).cost ≤ 12 * Sz ns := h1
    unfold costS
    clear cc kO kM kR h1
    omega
end cost
end Headline.CircBS
end
section
set_option autoImplicit false
namespace Headline.CircBS
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB OblivCircuit OptCompactLib Equiv
variable {w : ℕ}
theorem univ_sig {k : ℕ} (ns : Fin k → ℕ) :
    (Finset.univ : Finset ((i : Fin k) × Fin (ns i))).val =
      Multiset.sigma Finset.univ.val (fun i => (Finset.univ : Finset (Fin (ns i))).val) := by
  rw [← Finset.univ_sigma_univ]; rfl
theorem cat_perm {k : ℕ} (ns : Fin k → ℕ) (Y : (i : Fin k) → Fin (ns i) → Elem w) :
    (List.ofFn (cat ns Y)).Perm (flatS (List.ofFn fun i => (⟨ns i, Y i⟩ : Σ n, Fin n → Elem w))) := by
  rw [← Multiset.coe_eq_coe, flatS, ← Multiset.coe_bind, ← Fin.univ_val_map, ← Fin.univ_val_map]
  simp only [← Fin.univ_val_map]
  have e : cat ns Y = (fun s : (i : Fin k) × Fin (ns i) => Y s.1 s.2) ∘ finSigmaFinEquiv.symm := rfl
  rw [e, ← Multiset.map_map, Multiset.map_univ_val_equiv, univ_sig, Multiset.sigma, Multiset.map_bind,
    Multiset.bind_map]
  congr 1; funext i
  rw [Multiset.map_map]; rfl
theorem load_of_perm (Z : List (Elem w)) (As : List (Σ n, Fin n → Elem w)) (nT : ℕ)
    (hZ : Z.Perm (flatS As)) (hpre : PreC Z) (hok : SrcOk As nT) :
    DistinctKeys (outI Z nT) ∧ ∀ k : OblivRAM.Word w, findKey (outI Z nT) k = nwFind k As := by
  have hD : SrcD As := ⟨hok.1, hok.2.1⟩
  have hc : Z.countP (fun o => o.isSome) ≤ nT := by
    rw [hZ.countP_eq, flatS_count]; exact hok.2.2
  have hnd : (Z.filterMap kOf).Nodup := ((hZ.filterMap kOf).nodup_iff).2 (flatS_nodup As hD)
  have hmem : ∀ kv, (∃ j, outI Z nT j = some kv) ↔ some kv ∈ flatS As := by
    intro kv; rw [← hZ.mem_iff]; constructor
    · rintro ⟨j, hj⟩
      unfold outI at hj
      split_ifs at hj with h
      rw [← hj]; exact List.getElem_mem _
    · intro hm
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
      have hlt := pre_lt Z nT hpre hc j hj (by rw [e]; rfl)
      exact ⟨⟨j, hlt⟩, by simp only [outI]; rw [dif_pos hj, e]⟩
  have hDI : DistinctKeys (outI Z nT) := by
    intro i j k v v' hi hj
    unfold outI at hi hj
    split_ifs at hi hj with h1 h2
    exact Fin.ext (nd_pos (b := k) kOf Z hnd i j h1 h2 (by simp [kOf, hi]) (by simp [kOf, hj]))
  refine ⟨hDI, fun k => Option.ext fun v => ?_⟩
  rw [findKey_iff _ hDI, nwFind_iff k v As hD]
  constructor
  · rintro ⟨i, hi⟩
    exact (mem_flatS As _).1 ((hmem _).1 ⟨i, hi⟩)
  · rintro ⟨B, hB, j, hj⟩
    exact (hmem _).2 ((mem_flatS As _).2 ⟨B, hB, j, hj⟩)
theorem dk_comp {n : ℕ} (J : Fin n → Elem w) (π : Perm (Fin n)) (h : DistinctKeys J) :
    DistinctKeys (J ∘ π) := fun i j k v v' hi hj => π.injective (h _ _ k v v' hi hj)
theorem findKey_comp {n : ℕ} (J : Fin n → Elem w) (π : Perm (Fin n)) (h : DistinctKeys J) (k : OblivRAM.Word w) :
    findKey (J ∘ π) k = findKey J k := by
  have h' := dk_comp J π h
  cases e : findKey J k with
  | none =>
    rw [findKey_none_iff] at e ⊢
    exact fun i v hi => e (π i) v hi
  | some v =>
    obtain ⟨i, hi⟩ := (findKey_iff J h k v).1 e
    exact (findKey_iff _ h' k v).2 ⟨π.symm i, by simp [hi]⟩
theorem out_perm {A : Type} [Fintype A] [Nonempty A] {n : ℕ} (F : A → Fin n → Rec w 3) (x : Fin n → Rec w 3)
    (h : (PMF.uniformOfFintype A).map F = (PMF.uniformOfFintype (Perm (Fin n))).map (fun π : Perm (Fin n) => x ∘ π))
    (a : A) : ∃ π : Perm (Fin n), F a = x ∘ π := by
  obtain ⟨π, hπ⟩ := Shuf.range_of_map_eq F (fun π : Perm (Fin n) => x ∘ π) h a
  exact ⟨π, hπ.symm⟩
theorem enc_nrm (hw : 1 ≤ w) (r : Rec w 3) : encElem (decElem (nrm r)) = nrm r := by
  unfold nrm; rw [CircA1.decElem_encElem' hw]
theorem zR_enc : (zR : Rec w 3) = encElem none := rfl
theorem dec_zR (hw : 1 ≤ w) : decElem (zR : Rec w 3) = none := by
  rw [zR_enc, CircA1.decElem_encElem' hw]
theorem mkR_dec (hw : 1 ≤ w) (r : Rec w 3) : mkR (nrm r) = (decElem (nrm r)).isSome :=
  mk_nrm hw r
section load
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} {ns bs rz : Fin (k + 1) → ℕ} {W Q tb tSp nT : ℕ}
noncomputable def srcB (ns bs : Fin (k + 1) → ℕ) (mem : Mem w) : List (Σ n, Fin n → Elem w) :=
  List.ofFn fun i => (⟨ns i, readArrAt (bs i) (ns i) mem⟩ : Σ n, Fin n → Elem w)
theorem cBs_load (h : BSL (w := w) ns bs rz W Q tb tSp nT) (mem : Mem w)
    (t : Circuit.Tape (cBs hO hM hC hR ns bs rz W Q tb tSp nT))
    (hok : SrcOk (srcB ns bs mem) nT) :
    ∃ I : Fin nT → Elem w, view tb tSp (Circuit.run (cBs hO hM hC hR ns bs rz W Q tb tSp nT) t mem) = loadArr I ∧
      DistinctKeys I ∧ ∀ k : OblivRAM.Word w, findKey I k = nwFind k (srcB ns bs mem) := by
  have hw := h.hw
  obtain ⟨σc, hT, hrest⟩ := rest_law hM hC hR h
  have hn0 : ns 0 < 2 ^ w := lt_of_le_of_lt (Finset.single_le_sum (fun i _ => Nat.zero_le (ns i))
    (Finset.mem_univ 0)) h.hS
  obtain ⟨cO, hcO, -, -, hcostO, hlawO⟩ := orp0_spec (w := w) hO (ns 0) hn0
  obtain ⟨cM, hcM, -, -, -, hlawM⟩ := mul0_spec (w := w) hM ns h.hS
  obtain ⟨cR, hcR, -, -, -, hlawR⟩ := rd0_spec (w := w) hR nT h.hnT
  rw [hcM, hcR] at hrest
  have hBo : Bo ns ≤ Bq ns nT := (B_le h).1
  have hO0 : bs 0 + 3 * ns 0 ≤ Q ∨ Q + Bo ns ≤ bs 0 := by
    have := h.hrz 0; rcases h.hBQ 0 with h1 | h1 <;> [left; right] <;> omega
  have hsup : Circuit.run (cBs hO hM hC hR ns bs rz W Q tb tSp nT) t mem ∈
      (PerfORAM.RunD (cBs hO hM hC hR ns bs rz W Q tb tSp nT) mem).support := by
    unfold PerfORAM.RunD; rw [PMF.support_map]; exact ⟨t, by simp, rfl⟩
  set out := Circuit.run (cBs hO hM hC hR ns bs rz W Q tb tSp nT) t mem with hout
  clear_value out
  have hlaw : PerfORAM.RunD (cBs hO hM hC hR ns bs rz W Q tb tSp nT) mem =
      (PMF.uniformOfFintype cO.Tape).bind fun u => PerfORAM.RunD (rest hM hC hR ns bs rz W Q tb tSp nT)
        (PerfORAM.writeRecs (Shuf.zW Q (Bo ns) mem) (bs 0)
          (OptShuffle.output cO u (readRecs w 3 (ns 0) (bs 0) mem))) := by
    unfold cBs; rw [hcO, RunD_plcA cO _ 3 (ns 0) (Bo ns) (bs 0) Q (by norm_num) hcostO hO0]
  rw [hlaw, PMF.mem_support_bind_iff] at hsup
  obtain ⟨u, -, hsup⟩ := hsup
  set x0 := readRecs w 3 (ns 0) (bs 0) mem with hx0
  obtain ⟨π0, hπ0⟩ := out_perm (fun u => OptShuffle.output cO u x0) x0 (hlawO x0) u
  rw [hπ0] at hsup
  set m' := PerfORAM.writeRecs (Shuf.zW Q (Bo ns) mem) (bs 0) (x0 ∘ π0) with hm'
  rw [hrest, PMF.mem_support_bind_iff] at hsup
  obtain ⟨tm, -, hsup⟩ := hsup
  rw [PMF.support_map] at hsup
  obtain ⟨tr, -, hsup⟩ := hsup
  set g := gath ns bs m' with hg
  let e1 := OptShuffle.multiBlockPerm ns (fun _ => (1 : Perm (Fin _)))
  obtain ⟨π1, hπ1⟩ := out_perm (fun ω : ((i : Fin (k + 1)) → Perm (Fin (ns i))) × cM.Tape =>
      OptShuffle.output cM ω.2 ((g ∘ e1.symm) ∘ OptShuffle.multiBlockPerm ns ω.1)) (g ∘ e1.symm)
    (hlawM (g ∘ e1.symm)) ((fun _ => 1), tm)
  have hg1 : (g ∘ ⇑e1.symm) ∘ ⇑(OptShuffle.multiBlockPerm ns (fun _ => (1 : Perm (Fin _)))) = g := by
    funext j; simp [e1]
  simp only [hg1] at hπ1
  set y := nrmA (OptShuffle.output cM tm g) with hy
  set mk := fun j => mkR (y j) with hmk
  set xc : Fin nT → Rec w 3 := Exch.cmpT mkR zR σc y with hxc
  have hxcz : ∀ i, mkR (xc i) = false → xc i = zR := by
    intro i hi
    simp only [hxc, Exch.cmpT] at hi ⊢
    split_ifs at hi ⊢ with h1
    · simp only [hy, nrmA] at hi ⊢; exact nrm_dummy hw _ (by rw [mkR_nrm hw] at hi ⊢; exact hi)
    · rfl
  obtain ⟨π2, hπ2⟩ := out_perm (fun ω : Exch.Gs mkR xc × cR.Tape => OptShuffle.output cR ω.2 (xc ∘ ω.1.1)) xc
    (hlawR xc hxcz) (⟨1, fun _ _ => rfl⟩, tr)
  simp only [Equiv.Perm.coe_one, Function.comp_id] at hπ2
  beta_reduce at hsup
  rw [hπ2] at hsup
  subst hsup
  set Z : List (Elem w) := List.ofFn fun j => decElem (y (σc mk j)) with hZ
  have hy_enc : ∀ j, encElem (decElem (y j)) = y j := fun j => by simp only [hy, nrmA]; exact enc_nrm hw _
  have hxc_dec : (fun j => decElem (xc j)) = outI Z nT := by
    funext j
    simp only [hxc, Exch.cmpT, outI, hZ, List.length_ofFn]
    split_ifs with h1
    · simp [hmk]
    · exact dec_zR hw
  refine ⟨outI Z nT ∘ π2, ?_, ?_⟩
  ·
    funext a
    unfold view loadArr
    by_cases ha : a < 3 * nT
    · have hTs := h.hTs
      rw [if_pos (by omega), dif_pos ha]
      have e : tb + a = tb + 3 * (a / 3 : ℕ) + (a % 3 : ℕ) := by omega
      rw [e, PerfORAM.writeRecs_apply_in (s := 3) (n := nT) _ tb (xc ∘ π2) ⟨a / 3, by omega⟩
        ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩]
      simp only [Function.comp_apply]
      rw [← hxc_dec]
      show _ = encElem (decElem (xc (π2 ⟨a / 3, _⟩))) ⟨a % 3, _⟩
      congr 1
      simp only [hxc, Exch.cmpT]
      split_ifs with h1
      · exact congrFun (hy_enc _).symm _
      · rw [dec_zR hw]; rfl
    · rw [dif_neg ha]
      split_ifs with hb
      · rw [PerfORAM.writeRecs_apply_out _ _ _ _ (Or.inr (by omega))]
        unfold clean; rw [if_pos (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
      · rfl
  set σs : (i : Fin (k + 1)) → Perm (Fin (ns i)) := Function.update (fun _ => 1) 0 π0 with hσs
  have hs0 : σs 0 = π0 := by rw [hσs]; exact Function.update_self _ _ _
  have hsi : ∀ i, i ≠ 0 → σs i = 1 := fun i hi => by rw [hσs]; exact Function.update_of_ne hi _ _
  have hY' : ∀ (i : Fin (k + 1)) (r : Fin (ns i)),
      readArrAt (bs i) (ns i) m' r = readArrAt (bs i) (ns i) mem (σs i r) := by
    intro i r
    have hD : BDisj ns bs := fun i j hij => by
      have := h.hrz i; have := h.hrz j; rcases h.hRD i j hij with h1 | h1 <;> [left; right] <;> omega
    simp only [readArrAt]
    congr 1; funext c
    have hr := r.2; have hc := c.2; have hri := h.hrz i
    by_cases hi : i = 0
    · subst hi
      rw [hs0, hm']
      rw [PerfORAM.writeRecs_apply_in (s := 3) _ (bs 0) (x0 ∘ π0) r c]
      simp only [Function.comp_apply, hx0, readRecs]
    · rw [hsi i hi, Equiv.Perm.coe_one, id, hm', PerfORAM.writeRecs_apply_out]
      · simp only [Shuf.zW]
        rw [if_neg (by rcases h.hBQ i with h1 | h1 <;> omega)]
      · have := h.hrz 0
        rcases h.hRD i 0 hi with h1 | h1 <;> omega
  have hgY : (fun j => decElem (g j)) = cat ns (fun i r => readArrAt (bs i) (ns i) mem (σs i r)) := by
    funext j
    simp only [hg, gath, cat, dec_nrm hw]
    rw [← hY']
    simp only [readArrAt, entAt]
    congr 1
  have hcat : cat ns (fun i r => readArrAt (bs i) (ns i) mem (σs i r)) =
      cat ns (fun i => readArrAt (bs i) (ns i) mem) ∘ OptShuffle.multiBlockPerm ns σs :=
    cat_comp ns (fun i => readArrAt (bs i) (ns i) mem) _
  have hZp : Z.Perm (flatS (srcB ns bs mem)) := by
    have p1 : Z.Perm (List.ofFn fun j => decElem (y j)) := by
      rw [hZ]; exact Equiv.Perm.ofFn_comp_perm (σc mk) (fun j => decElem (y j))
    have e2 : (fun j => decElem (y j)) = (fun j => decElem (g j)) ∘ e1.symm ∘ π1 := by
      funext j
      simp only [hy, nrmA, dec_nrm hw, hπ1, Function.comp_apply]
    have p2 : (List.ofFn fun j => decElem (y j)).Perm (List.ofFn fun j => decElem (g j)) := by
      rw [e2]
      refine (Equiv.Perm.ofFn_comp_perm (e1.symm * π1) _).trans ?_
      rfl
    have p3 : (List.ofFn fun j => decElem (g j)).Perm (List.ofFn (cat ns fun i => readArrAt (bs i) (ns i) mem)) := by
      rw [hgY, hcat]
      exact Equiv.Perm.ofFn_comp_perm _ _
    exact p1.trans (p2.trans (p3.trans (cat_perm ns _)))
  have hpre : PreC Z := by
    intro i j hi hj hij hs
    simp only [hZ, List.getElem_ofFn] at hs ⊢
    have hsy : ∀ q, mkR (y q) = (decElem (y q)).isSome := fun q => by
      simp only [hy, nrmA]; exact mkR_dec hw _
    have := hT y ⟨i, by simpa [hZ] using hi⟩ ⟨j, by simpa [hZ] using hj⟩ hij
    rw [← hsy]; rw [← hsy] at hs
    exact this hs
  obtain ⟨hDI, hfk⟩ := load_of_perm Z (srcB ns bs mem) nT hZp hpre hok
  exact ⟨dk_comp _ π2 hDI, fun k => by rw [findKey_comp _ π2 hDI, hfk]⟩
end load
section addr
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} (ns bs rz : Fin (k + 1) → ℕ) (W Q tb tSp nT : ℕ)
theorem addr_cBs (hS : Sz ns < 2 ^ w) (hnT : nT < 2 ^ w) (hrz : ∀ i, 3 * ns i ≤ rz i) (hTs : 3 * nT ≤ tSp) :
    ∀ g ∈ cBs (w := w) hO hM hC hR ns bs rz W Q tb tSp nT, ∀ i,
      (∃ j, bs j ≤ g.addr i ∧ g.addr i < bs j + rz j) ∨ (W ≤ g.addr i ∧ g.addr i < W + 3 * Sz ns) ∨
        (Q ≤ g.addr i ∧ g.addr i < Q + Bq ns nT) ∨ (tb ≤ g.addr i ∧ g.addr i < tb + tSp) := by
  have hn0 : ns 0 < 2 ^ w := lt_of_le_of_lt (Finset.single_le_sum (fun i _ => Nat.zero_le (ns i))
    (Finset.mem_univ 0)) hS
  obtain ⟨cO, hcO, aO, sO, kO, -⟩ := orp0_spec (w := w) hO (ns 0) hn0
  obtain ⟨cM, hcM, aM, sM, kM, -⟩ := mul0_spec (w := w) hM ns hS
  obtain ⟨cR, hcR, aR, sR, kR, -⟩ := rd0_spec (w := w) hR nT hnT
  have pO := (Shuf.plc_props cO (3 * ns 0) (Bo ns) (bs 0) Q aO sO kO).2.2.2.2.1
  have pM := (Shuf.plc_props cM (3 * Sz ns) (Bm ns) W Q aM sM kM).2.2.2.2.1
  have pR := (Shuf.plc_props cR (3 * nT) (Br nT) tb Q aR sR kR).2.2.2.2.1
  have hcA := (cmpK_props (w := w) hC (Sz ns) W Q).2.2.2.2
  have hB : Bo ns + Bm ns + Bc ns + Br nT = Bq ns nT := rfl
  have hc0 := hrz 0
  intro g hg i
  unfold cBs rest at hg
  rw [hcO, hcM, hcR] at hg
  simp only [List.mem_append] at hg
  rcases hg with hg | hg | hg | hg | hg | hg | hg | hg | hg | hg | hg
  · rcases pO g hg i with h | h
    · left; exact ⟨0, h.1, by omega⟩
    · right; right; left; omega
  · rcases addr_gC (adrL ns bs) W g hg i with h | ⟨b, hb, h⟩
    · right; left; rw [adrL_length] at h; exact h
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
      obtain ⟨i', h1, h2⟩ := adr_lt (ns := ns) (bs := bs) j
      have := hrz i'
      left; exact ⟨i', by omega, by omega⟩
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hg
    left; exact ⟨j, PerfORAM.Circ.fillC_addr _ _ _ g hj i⟩
  · rcases pM g hg i with h | h
    · right; left; exact h
    · right; right; left; omega
  · have := PerfORAM.Circ.fillC_addr _ _ _ g hg i; right; right; left; omega
  · rcases hcA g hg i with h | h
    · right; left; exact h
    · right; right; left; have : Bc ns = 2 ^ 1000 * 3 * Sz ns := rfl; omega
  · right; right; right; exact PerfORAM.Circ.fillC_addr _ _ _ g hg i
  · have hk : min nT (Sz ns) ≤ nT := min_le_left _ _
    have hk2 : min nT (Sz ns) ≤ Sz ns := min_le_right _ _
    rcases addr_gC (cpA W (min nT (Sz ns))) tb g hg i with h | ⟨b, hb, h⟩
    · rw [cpA_length] at h; right; right; right; omega
    · simp only [cpA, List.mem_map, List.mem_range] at hb
      obtain ⟨j, hj, rfl⟩ := hb
      right; left; omega
  · rcases pR g hg i with h | h
    · right; right; right; omega
    · right; right; left; omega
  · right; right; left; exact PerfORAM.Circ.fillC_addr _ _ _ g hg i
  · right; left; exact PerfORAM.Circ.fillC_addr _ _ _ g hg i
end addr
theorem srcB_eq (a : Access.APar w) (p : Rebuild.RPar w) (nT : ℕ → ℕ) (d1 : ℕ) (n1 : ℕ → ℕ) (c : ℕ)
    (m : Mem w) (hT : ∀ i, 3 * nT i ≤ a.cSp i) :
    srcB (blk (n1 c) nT (xsF a p c)) (blk d1 a.cbase (xsF a p c)) m = bSrcs a p nT d1 n1 c m := by
  unfold srcB bSrcs
  rw [List.ofFn_succ]
  congr 1
  rw [← List.ofFn_getElem_eq_map]
  congr 1; funext j
  simp only [blk_succ]
  rw [readArr_view _ _ _ _ (hT _)]
  rfl
theorem rcon_cBs_load (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
    (a : Access.APar w) (p : Rebuild.RPar w) (nT : ℕ → ℕ) (d1 : ℕ) (n1 : ℕ → ℕ)
    (rz : (c : ℕ) → Fin ((xsF a p c).length + 1) → ℕ) (W Q : ℕ)
    (hB : ∀ c, p.cB c = cBs hO hM hC hR (blk (n1 c) nT (xsF a p c)) (blk d1 a.cbase (xsF a p c)) (rz c) W Q
      (a.cbase (p.tj c)) (a.cSp (p.tj c)) (nT (p.tj c)))
    (hT : ∀ i, 3 * nT i ≤ a.cSp i)
    (hL : ∀ c, BSL (w := w) (blk (n1 c) nT (xsF a p c)) (blk d1 a.cbase (xsF a p c)) (rz c) W Q
      (a.cbase (p.tj c)) (a.cSp (p.tj c)) (nT (p.tj c))) :
    ∀ c (t : Circuit.Tape (p.cB c)) (m : Mem w),
      SrcOk (bSrcs a p nT d1 n1 c m) (nT (p.tj c)) →
      ∃ I : Fin (nT (p.tj c)) → Elem w,
        view (a.cbase (p.tj c)) (a.cSp (p.tj c)) (Circuit.run (p.cB c) t m) = loadArr I ∧
        DistinctKeys I ∧ ∀ k : OblivRAM.Word w, k.val < 2 ^ w - 1 → findKey I k = nwFind k (bSrcs a p nT d1 n1 c m) := by
  intro c t m hok
  rw [← srcB_eq a p nT d1 n1 c m hT] at hok ⊢
  have key : ∀ (cc : Circuit (OblivRAM.Word w)), cc = cBs hO hM hC hR (blk (n1 c) nT (xsF a p c))
      (blk d1 a.cbase (xsF a p c)) (rz c) W Q (a.cbase (p.tj c)) (a.cSp (p.tj c)) (nT (p.tj c)) →
      ∀ t : Circuit.Tape cc, ∃ I : Fin (nT (p.tj c)) → Elem w,
        view (a.cbase (p.tj c)) (a.cSp (p.tj c)) (Circuit.run cc t m) = loadArr I ∧
        DistinctKeys I ∧ ∀ k : OblivRAM.Word w, k.val < 2 ^ w - 1 →
          findKey I k = nwFind k (srcB (blk (n1 c) nT (xsF a p c)) (blk d1 a.cbase (xsF a p c)) m) := by
    intro cc e t
    subst e
    obtain ⟨I, h1, h2, h3⟩ := cBs_load hO hM hC hR (hL c) m t hok
    exact ⟨I, h1, h2, fun k _ => h3 k⟩
  exact key _ (hB c) t
end Headline.CircBS
end
section
set_option autoImplicit false
namespace Headline.HSched
open Headline.Access Headline.Rebuild Headline.GRun
theorem fullR_succ (K r i : ℕ) : fullR K (r + 1) i =
    ((fullR K r i && !(xlR K (r + 1) i) && decide (i ≠ tgt K (r + 1))) ||
      decide (i = tgt K (r + 1))) := by
  simp only [fullR, xlR]
  rcases lt_trichotomy i (tgt K (r + 1)) with h | h | h
  · have h1 : ¬ tgt K (r + 1) < i := by omega
    have h2 : i ≠ tgt K (r + 1) := by omega
    simp [h, h1, h2]
  · subst h; simp
  · have h1 : ¬ i < tgt K (r + 1) := by omega
    have h2 : i ≠ tgt K (r + 1) := by omega
    simp [h, h1, h2]
section counter
variable (P0 K : ℕ)
variable {P0}
theorem div_acc (_hP : 0 < P0) {c : ℕ} (h : due P0 (c + 1) = false) : (c + 1) / P0 = c / P0 := by
  rw [Nat.succ_div, if_neg]; · rfl
  intro hd
  simp only [due, decide_eq_false_iff_not, not_and] at h
  exact h (Nat.succ_pos c) (Nat.mod_eq_zero_of_dvd hd)
theorem sched_of {w : ℕ} (hP : 0 < P0) (hK : 0 < K) (hKw : 8 * K ≤ 2 ^ w) (a : APar w) (p : RPar w)
    (hL : a.L = K) (hd : a.due = due P0) (hf : a.full = full P0 K) (ht : p.tj = tj P0 K)
    (hx : p.xl = xl P0 K) : Contr.Sched a p := by
  refine ⟨by rw [hL]; exact hKw, fun c _ => by rw [ht, hL]; exact tgt_lt hK _, fun c hc i => ?_,
    fun c hc => ?_, fun c i hc hxi => ?_⟩
  · rw [hd] at hc
    rw [hf, hx, ht]
    have e := fullR_succ K ((c - 1) / P0) i
    rw [div_pred hP hc] at e
    simp only [full, xl, tj]
    exact e
  · rw [hd] at hc
    rw [hf]; funext i; simp only [full]; rw [div_acc hP hc]
  · rw [hd] at hc; rw [hx] at hxi
    rw [hf]; simp only [full, xl] at hxi ⊢
    have := xlR_full K _ i hxi
    rw [← div_pred hP hc, Nat.add_sub_cancel] at this
    exact this
theorem cDs_eq (hP : 0 < P0) : ∀ c, cDs (due P0) c = c % P0
  | 0 => by simp [cDs]
  | c + 1 => by
    simp only [cDs]
    by_cases hd : due P0 (c + 1) = true
    · rw [if_pos hd]
      simp only [due, decide_eq_true_eq] at hd
      exact hd.2.symm
    · rw [if_neg hd, cDs_eq hP c]
      have hd' : due P0 (c + 1) = false := by simpa using hd
      have e := div_acc hP hd'
      have h1 := Nat.mod_add_div (c + 1) P0
      have h2 := Nat.mod_add_div c P0
      rw [e] at h1; omega
end counter
theorem bt_tgt (K : ℕ) {r : ℕ} (hr : 1 ≤ r) : bt K r (tgt K r) = r :=
  Nat.findGreatest_eq ⟨hr, rfl⟩
theorem bt_succ (K r i : ℕ) (h : tgt K (r + 1) ≠ i) : bt K (r + 1) i = bt K r i := by
  unfold bt
  rw [Nat.findGreatest_succ, if_neg (fun h' => h h'.2)]
section counter2
variable {P0 : ℕ} (K : ℕ) (hP : 0 < P0)
include hP
theorem bt_build {c : ℕ} (h : due P0 c = true) : bt K (c / P0) (tj P0 K c) = c / P0 :=
  bt_tgt K (by rw [← div_pred hP h]; exact Nat.le_add_left 1 _)
theorem bt_reb {c i : ℕ} (h : due P0 c = true) (hi : i ≠ tj P0 K c) :
    bt K (c / P0) i = bt K ((c - 1) / P0) i := by
  rw [← div_pred hP h]
  exact bt_succ K _ i (by rw [div_pred hP h]; exact fun e => hi e.symm)
end counter2
end Headline.HSched
end
section
set_option autoImplicit false
namespace Headline.Inst
open OblivRAM OblivRAMLib OblivRAMLib.Machine Headline.Regmap Headline.Dict Headline.PExec Headline.DOp Headline.Frame Headline.Access Headline.Rebuild Headline.GRun Headline.HSched
variable {w : ℕ}
namespace IPar
variable (I : IPar w)
theorem nEs_mem (due : ℕ → Bool) (nE : ℕ → ℕ) (Q : ℕ → Prop) (h0 : Q 0) (h : ∀ c, Q (nE c)) :
    ∀ c, Q (nEs due nE c)
  | 0 => h0
  | c + 1 => by
    simp only [nEs]
    split_ifs
    · exact h _
    · exact nEs_mem due nE Q h0 h c
theorem lev_disj {i j : ℕ} (h : i ≠ j) (x : ℕ) (hi : I.cOff i ≤ x ∧ x < I.cOff i + 990 + I.cSp i) :
    x < I.cOff j ∨ I.cOff j + 990 + I.cSp j ≤ x := by
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · have := I.cOff_mono h'; omega
  · have := I.cOff_mono h'; omega
theorem outC_of_lt {x : ℕ} (hx : x < I.zb + I.Z) : OutC I.toA x := fun j _ => by
  have := I.cOff_ge j
  exact ⟨Or.inl (by show x < I.cOff j + 990; omega), Or.inl (by show x < I.cOff j; omega)⟩
theorem hdis : I.toA.baseP + I.toA.SpP ≤ I.toA.sbP ∨ I.toA.sbP + 990 ≤ I.toA.baseP :=
  Or.inl (by show 0 + I.SpP ≤ I.SpP; omega)
theorem hlay : ∀ j < I.toA.L, ∀ x, ((I.toA.csb j ≤ x ∧ x < I.toA.csb j + 990) ∨
    (I.toA.cbase j ≤ x ∧ x < I.toA.cbase j + I.toA.cSp j)) →
    (x < I.toA.baseP ∨ I.toA.baseP + I.toA.SpP ≤ x) ∧ (x < I.toA.sbP ∨ I.toA.sbP + 960 ≤ x) := by
  intro j _ x hx
  have := I.cOff_ge j
  have e1 : I.toA.csb j = I.cOff j := rfl
  have e2 : I.toA.cbase j = I.cOff j + 990 := rfl
  have e3 : I.toA.baseP = 0 := rfl
  have e4 : I.toA.SpP = I.SpP := rfl
  have e5 : I.toA.sbP = I.SpP := rfl
  have e6 : I.zb = I.SpP + 990 := rfl
  rw [e1, e2] at hx; rw [e3, e4, e5]
  exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
theorem hdS : ∀ i < 990, OutC I.toA (I.toA.sbP + i) := fun i hi =>
  I.outC_of_lt (by show I.SpP + i < I.SpP + 990 + I.Z; omega)
theorem rlay (c : ℕ) (hK : 0 < I.K)
    (hg : ∀ cc ∈ [I.cA c, I.cB c, I.cC c], ∀ g ∈ cc, ∀ i, I.zb ≤ g.addr i) :
    PRun.RLay I.toA I.toR c := by
  have e6 : I.zb = I.SpP + 990 := rfl
  refine ⟨fun j _ => ⟨Or.inr (by show 0 + I.SpP ≤ I.zb + j; omega), Or.inr (by show I.SpP + 990 ≤ I.zb + j; omega)⟩,
    fun j _ => ⟨Or.inr (by show 0 + I.SpP ≤ I.zb + I.nX + j; omega),
      Or.inr (by show I.SpP + 990 ≤ I.zb + I.nX + j; omega)⟩, ?_, ?_, ?_, ?_⟩
  · intro g hgm i; have := hg _ (by simp; exact Or.inl rfl) g hgm i; unfold PRun.PS
    show ¬ ((0 ≤ _ ∧ _ < 0 + I.SpP) ∨ (I.SpP ≤ _ ∧ _ < I.SpP + 960)); omega
  · intro g hgm i; have := hg _ (by simp; exact Or.inr (Or.inl rfl)) g hgm i; unfold PRun.PS
    show ¬ ((0 ≤ _ ∧ _ < 0 + I.SpP) ∨ (I.SpP ≤ _ ∧ _ < I.SpP + 960)); omega
  · intro g hgm i; have := hg _ (by simp; exact Or.inr (Or.inr rfl)) g hgm i; unfold PRun.PS
    show ¬ ((0 ≤ _ ∧ _ < 0 + I.SpP) ∨ (I.SpP ≤ _ ∧ _ < I.SpP + 960)); omega
  · intro x hx
    exact I.hlay (I.toR.tj c) (by show tgt I.K _ < I.K; unfold tgt; omega) x hx
      |>.imp id id
theorem ahyp (c : ℕ) (hw : 990 < 2 ^ w) (hKw : I.K < 2 ^ w) (hcC : ∀ j < I.K, I.cCL j < 2 ^ w * 2 ^ w)
    (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : I.CP c < 2 ^ w * 2 ^ w) (hlv : 2 ^ I.lv ≤ 2 ^ w - 1)
    (hnE : ∀ c, I.nE c ≤ 2 ^ w - 1) (hlL : (I.toA.pL c).length < 2 ^ w)
    (hlI : (I.toA.pI c).length < 2 ^ w) : AHyp I.toA c :=
  ⟨hw, hKw, hcC, hc, hCP, hlL, hlI,
    fun s h => allSt_lookupP hlv (nEs_mem _ _ (fun n => n ≤ 2 ^ w - 1) (Nat.zero_le _) hnE c) s h,
    fun s h => allSt_insertP hlv s h⟩
theorem rhyp (c : ℕ) (hw : 990 < 2 ^ w) (hKw : I.K < 2 ^ w) (hK : 0 < I.K) (hnX : I.nX < 2 ^ w)
    (hCX : I.CX c < 2 ^ w * 2 ^ w) (hcCE : ∀ j < I.K, I.cCE j < 2 ^ w * 2 ^ w)
    (hcCB : ∀ j < I.K, I.cCB j < 2 ^ w * 2 ^ w) (hnB : 3 * I.nE c + 1 < 2 ^ w)
    (hCB : I.CB c < 2 ^ w * 2 ^ w) (hA : COk (I.cA c)) (hB : COk (I.cB c)) (hC : COk (I.cC c)) :
    RHyp I.toA I.toR c :=
  ⟨hw, hKw, hnX, hCX, hcCE, hcCB _ (tgt_lt hK _), hnB, hCB, hA, hB, hC⟩
end IPar
end Headline.Inst
end
section
set_option autoImplicit false
namespace Headline.CircAS
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr Headline.CircC Headline.CircA Headline.CircA1
variable {w : ℕ}
theorem tg_ofNat_self (e : Ent w) : Word.ofNat w (tg e) = e 1 := by
  apply Fin.ext; simp only [tg]; exact val_ofNat (e 1).2
theorem eta3 (e : Ent w) : ![e 0, e 1, e 2] = e := by
  funext c; fin_cases c <;> rfl
section pass
variable (Q T : ℕ)
def go : Ent w → List (Ent w) → List (Ent w)
  | _, [] => []
  | x, y :: ys => fstep Q T x y :: go (fstep Q T x y) ys
def fpass : List (Ent w) → List (Ent w)
  | [] => []
  | x :: l => x :: go Q T x l
def FP (L : List (Ent w)) (y : Ent w) : Ent w :=
  match L.find? (fk (key y)) with
  | some h => if h = y then y else mk Q y (frT T h)
  | none => y
def GF (x : Ent w) (l : List (Ent w)) (y : Ent w) : Ent w :=
  if key y = key x then mk Q y (cx Q T x) else FP Q T l y
theorem FP_some {L : List (Ent w)} {y h : Ent w} (hf : L.find? (fk (key y)) = some h) :
    FP Q T L y = if h = y then y else mk Q y (frT T h) := by
  unfold FP; rw [hf]
variable {Q T}
theorem tg_mk (hQ : 4 * Q ≤ 2 ^ w) {e : Ent w} (b : Bool) (h : tg e < Q) :
    tg (mk Q e b) = tg e + Q + 2 * Q * b.toNat := by
  simp only [tg, mk]
  rw [show (e 1).val % Q = (e 1).val from Nat.mod_eq_of_lt h]
  exact val_ofNat (by cases b <;> simp [tg] at h ⊢ <;> omega)
theorem nb_mk (hQ : 4 * Q ≤ 2 ^ w) {e : Ent w} (b : Bool) (h : tg e < Q) : nb Q (mk Q e b) = true := by
  have hQ0 : 0 < Q := by unfold tg at h; omega
  unfold nb; rw [tg_mk hQ b h]
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, add_zero, decide_eq_true_eq]
  · rw [show tg e + Q = tg e + Q * 1 by ring, Nat.add_mul_div_left _ _ hQ0, Nat.div_eq_of_lt h]
  · rw [show tg e + Q + 2 * Q = tg e + Q * 3 by ring, Nat.add_mul_div_left _ _ hQ0, Nat.div_eq_of_lt h]
theorem cb_mk (hQ : 4 * Q ≤ 2 ^ w) {e : Ent w} (b : Bool) (h : tg e < Q) : cb Q (mk Q e b) = b := by
  have hQ0 : 0 < Q := by unfold tg at h; omega
  unfold cb; rw [tg_mk hQ b h]
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, add_zero, decide_eq_true_eq,
    decide_eq_false_iff_not]
  · rw [show tg e + Q = tg e + Q * 1 by ring, Nat.add_mul_div_left _ _ hQ0, Nat.div_eq_of_lt h]; omega
  · rw [show tg e + Q + 2 * Q = tg e + Q * 3 by ring, Nat.add_mul_div_left _ _ hQ0, Nat.div_eq_of_lt h]
theorem cx_mk (hQ : 4 * Q ≤ 2 ^ w) {e : Ent w} (b : Bool) (h : tg e < Q) : cx Q T (mk Q e b) = b := by
  unfold cx; rw [nb_mk hQ b h, if_pos rfl, cb_mk hQ b h]
theorem nb_small {e : Ent w} (h : tg e < Q) : nb Q e = false := by
  unfold nb; rw [Nat.div_eq_of_lt h]; simp
theorem cx_small {e : Ent w} (h : tg e < Q) : cx Q T e = frT T e := by
  unfold cx; rw [nb_small h]; rfl
theorem mk_ne {e : Ent w} (hQ : 4 * Q ≤ 2 ^ w) (b : Bool) (h : tg e < Q) {z : Ent w} (hz : tg z < Q) :
    mk Q e b ≠ z := by
  intro hh; have := tg_mk hQ b h; rw [hh] at this; omega
theorem find_cons_self (y : Ent w) (l : List (Ent w)) : (y :: l).find? (fk (key y)) = some y := by
  simp [fk]
theorem find_cons_ne {y z : Ent w} (l : List (Ent w)) (h : key z ≠ key y) :
    (y :: l).find? (fk (key z)) = l.find? (fk (key z)) := by
  rw [List.find?_cons]
  have : fk (key z) y = false := by simp only [fk, decide_eq_false_iff_not]; exact fun e => h e.symm
  rw [this]
theorem go_spec (hQ : 4 * Q ≤ 2 ^ w) :
    ∀ (l : List (Ent w)) (x : Ent w), Dict.Sorted (x :: l) → l.Nodup → x ∉ l → (∀ y ∈ l, tg y < Q) →
      go Q T x l = l.map (GF Q T x l)
  | [], _, _, _, _, _ => rfl
  | y :: ys, x, hs, hnd, hxn, hlt => by
    unfold Dict.Sorted at hs
    rw [List.pairwise_cons] at hs
    have hsy := hs.2
    rw [List.pairwise_cons] at hsy
    have hyH : tg y < Q := hlt y List.mem_cons_self
    have hny : y ∉ ys := (List.nodup_cons.1 hnd).1
    set y' := fstep Q T x y with hy'
    have hkey' : key y' = key y := by simp only [hy', fstep]; split_ifs <;> rfl
    have hy'n : y' ∉ ys := by
      simp only [hy', fstep]; split_ifs
      · exact fun hm => mk_ne hQ _ hyH (hlt _ (List.mem_cons_of_mem _ hm)) rfl
      · exact hny
    have hs' : Dict.Sorted (y' :: ys) := by
      unfold Dict.Sorted; rw [List.pairwise_cons]
      exact ⟨fun z hz => by rw [hkey']; exact hsy.1 z hz, hsy.2⟩
    have ih := go_spec hQ ys y' hs' (List.nodup_cons.1 hnd).2 hy'n (fun z hz => hlt z (List.mem_cons_of_mem _ hz))
    show y' :: go Q T y' ys = (y :: ys).map (GF Q T x (y :: ys))
    rw [ih, List.map_cons]
    have hxy : key x ≤ key y := hs.1 y List.mem_cons_self
    congr 1
    · simp only [hy', fstep, GF]
      by_cases hk : key y = key x
      · rw [if_pos hk.symm, if_pos hk]
      · rw [if_neg (fun h : key x = key y => hk h.symm), if_neg hk, FP_some Q T (find_cons_self y ys), if_pos rfl]
    · apply List.map_congr_left
      intro z hz
      have hyz : key y ≤ key z := hsy.1 z hz
      have hzy : y ≠ z := fun h => hny (h ▸ hz)
      unfold GF
      by_cases hk : key y = key x
      · have hc : cx Q T y' = cx Q T x := by
          simp only [hy', fstep, if_pos hk.symm]; exact cx_mk hQ _ hyH
        rw [hkey', hc]
        by_cases hzk : key z = key y
        · rw [if_pos hzk, if_pos (hzk.trans hk)]
        · rw [if_neg hzk, if_neg (fun h => hzk (h.trans hk.symm))]
          unfold FP; rw [find_cons_ne ys hzk]
      · have hy'e : y' = y := by simp only [hy', fstep, if_neg (fun h : key x = key y => hk h.symm)]
        rw [hy'e]
        by_cases hzk : key z = key y
        · rw [if_pos hzk, if_neg (fun h => hk (hzk.symm.trans h))]
          rw [FP_some Q T (show (y :: ys).find? (fk (key z)) = some y by rw [hzk]; exact find_cons_self y ys),
            if_neg hzy, cx_small hyH]
        · rw [if_neg hzk, if_neg (fun h => by omega)]
          unfold FP; rw [find_cons_ne ys hzk]
theorem fpass_spec (hQ : 4 * Q ≤ 2 ^ w) (L : List (Ent w)) (hs : Dict.Sorted L) (hnd : L.Nodup)
    (hlt : ∀ y ∈ L, tg y < Q) : fpass Q T L = L.map (FP Q T L) := by
  rcases L with _ | ⟨x, l⟩
  · rfl
  have hx := hlt x List.mem_cons_self
  show x :: go Q T x l = (x :: l).map (FP Q T (x :: l))
  have hs2 := hs
  unfold Dict.Sorted at hs2
  rw [go_spec hQ l x hs (List.nodup_cons.1 hnd).2 (List.nodup_cons.1 hnd).1
    (fun y hy => hlt y (List.mem_cons_of_mem _ hy)), List.map_cons]
  congr 1
  · rw [FP_some Q T (find_cons_self x l), if_pos rfl]
  · apply List.map_congr_left
    intro y hy
    have hxy : x ≠ y := fun h => (List.nodup_cons.1 hnd).1 (h ▸ hy)
    unfold GF
    by_cases hk : key y = key x
    · rw [if_pos hk, FP_some Q T (show (x :: l).find? (fk (key y)) = some x by rw [hk]; exact find_cons_self x l),
        if_neg hxy, cx_small hx]
    · rw [if_neg hk]; unfold FP; rw [find_cons_ne l hk]
end pass
section sem
variable (Q T : ℕ)
def ldL : ℕ → List (Ent w) → List (Ent w)
  | _, [] => []
  | j, e :: V => ldP T j e :: ldL (j + 1) V
def hdF (V : List (Ent w)) (k : ℕ) : Bool := ((V.find? (fk k)).map fun h => decide (tg h % 4 = 0)) == some true
def stIf (stamp : Ent w → Ent w) (V : List (Ent w)) (e : Ent w) : Ent w :=
  if hdF V (key e) = true then stamp e else e
variable {Q T}
theorem key_ldP_real {j : ℕ} {e : Ent w} (h : realE e = true) : key (ldP T j e) = key e := by
  unfold ldP; rw [if_pos h]; rfl
theorem realE_ldP (j : ℕ) (e : Ent w) : realE (ldP T j e) = realE e := by
  unfold ldP
  split_ifs with h
  · rfl
  · simp only [realE, key, Matrix.cons_val_zero, dumW_val]; simp at h ⊢; exact h
theorem tg_ldP (hT : 0 < T) {j : ℕ} (e : Ent w) (hj : (j + 1) * T ≤ 2 ^ w) :
    tg (ldP T j e) = j * T + (if realE e = true then tg e % T else 0) := by
  have := Nat.mod_lt (tg e) hT
  unfold ldP; split_ifs
  · show (Word.ofNat w _).val = _; rw [val_ofNat (by rw [Nat.succ_mul] at hj; omega)]
  · show (Word.ofNat w _).val = _; rw [val_ofNat (by rw [Nat.succ_mul] at hj; omega)]; simp
theorem mem_ldL : ∀ (j : ℕ) (V : List (Ent w)) (y : Ent w),
    y ∈ ldL T j V ↔ ∃ i, ∃ h : i < V.length, y = ldP T (j + i) V[i]
  | _, [], y => by simp [ldL]
  | j, e :: V, y => by
    simp only [ldL, List.mem_cons, mem_ldL (j + 1) V y, List.length_cons]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨i + 1, by omega, by simp [Nat.add_assoc, Nat.add_comm 1 i]⟩
    · rintro ⟨i, hi, rfl⟩
      rcases i with _ | i
      · left; simp
      · right; exact ⟨i, by omega, by simp [Nat.add_assoc, Nat.add_comm 1 i]⟩
theorem ldL_incr (hT : 0 < T) : ∀ (j : ℕ) (V : List (Ent w)), (j + V.length) * T ≤ 2 ^ w →
    (ldL T j V).Pairwise (fun a b => tg a < tg b)
  | _, [], _ => List.Pairwise.nil
  | j, e :: V, hb => by
    simp only [List.length_cons] at hb
    rw [ldL, List.pairwise_cons]
    refine ⟨fun y hy => ?_, ldL_incr hT (j + 1) V (by rw [Nat.add_assoc, Nat.add_comm 1]; exact hb)⟩
    obtain ⟨i, hi, rfl⟩ := (mem_ldL (j + 1) V y).1 hy
    rw [tg_ldP hT e (by nlinarith), tg_ldP hT _ (by nlinarith)]
    have h1 : (if realE e = true then tg e % T else 0) < T := by split_ifs <;> [exact Nat.mod_lt _ hT; exact hT]
    have h2 : j * T + T ≤ (j + 1 + i) * T := by nlinarith
    omega
theorem ldL_lt (hT : 0 < T) : ∀ (j : ℕ) (V : List (Ent w)), (j + V.length) * T ≤ 2 ^ w →
    ∀ y ∈ ldL T j V, tg y < (j + V.length) * T := by
  intro j V hb y hy
  obtain ⟨i, hi, rfl⟩ := (mem_ldL j V y).1 hy
  rw [tg_ldP hT _ (by nlinarith)]
  have h1 : (if realE V[i] = true then tg V[i] % T else 0) < T := by
    split_ifs <;> [exact Nat.mod_lt _ hT; exact hT]
  have : (j + i + 1) * T ≤ (j + V.length) * T := Nat.mul_le_mul_right _ (by omega)
  nlinarith
theorem find_least {L : List (Ent w)} (hinc : L.Pairwise (fun a b => tg a < tg b)) {k : ℕ} {h : Ent w}
    (hf : L.find? (fk k) = some h) : ∀ z ∈ L, key z = k → tg h ≤ tg z := by
  induction L with
  | nil => simp at hf
  | cons x xs ih =>
    rw [List.pairwise_cons] at hinc
    rw [List.find?_cons] at hf
    intro z hz hzk
    by_cases hx : fk k x = true
    · rw [hx] at hf; cases hf
      rcases List.mem_cons.1 hz with rfl | hz
      · exact le_rfl
      · exact le_of_lt (hinc.1 z hz)
    · rw [Bool.not_eq_true] at hx; rw [hx] at hf
      rcases List.mem_cons.1 hz with rfl | hz
      · simp [fk, hzk] at hx
      · exact ih hinc.2 hf z hz hzk
theorem inj_of_incr {M : List (Ent w)} (hinc : M.Pairwise (fun a b => tg a < tg b)) :
    ∀ a ∈ M, ∀ b ∈ M, tg a = tg b → a = b := by
  induction M with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at hinc
    intro a ha b hb hab
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · rw [h1, h2]
    · subst h1; have := hinc.1 b h2; omega
    · subst h2; have := hinc.1 a h1; omega
    · exact ih hinc.2 a h1 b h2 hab
theorem find_eq_of_least {L M : List (Ent w)} (hp : L.Perm M) (hinj : M.Pairwise (fun a b => tg a < tg b))
    (hL : ∀ k h, L.find? (fk k) = some h → ∀ z ∈ L, key z = k → tg h ≤ tg z) (k : ℕ) :
    L.find? (fk k) = M.find? (fk k) := by
  cases hl : L.find? (fk k) with
  | none =>
    cases hm : M.find? (fk k) with
    | none => rfl
    | some h =>
      have := List.mem_of_find?_eq_some hm
      rw [List.find?_eq_none] at hl
      exact absurd (List.find?_some hm) (hl h (hp.symm.subset this))
  | some h =>
    have hh := List.mem_of_find?_eq_some hl
    have hk : key h = k := key_of_find hl
    obtain ⟨h', hm⟩ := find_isSome_of_mem (hp.subset hh) hk
    rw [hm]
    have hh' := List.mem_of_find?_eq_some hm
    have hk' : key h' = k := key_of_find hm
    have a1 := hL k h hl h' (hp.symm.subset hh') hk'
    have a2 := find_least hinj hm h (hp.subset hh) hk
    have heq : tg h = tg h' := le_antisymm a1 a2
    rw [inj_of_incr hinj h (hp.subset hh) h' hh' heq]
theorem frT_find_ldL (hT4 : 4 ∣ T) (hT : 0 < T) (k : ℕ) (hk : k < 2 ^ w - 1) :
    ∀ (j : ℕ) (V : List (Ent w)), (j + V.length) * T ≤ 2 ^ w →
      ((ldL T j V).find? (fk k)).map (frT T) = (V.find? (fk k)).map fun h => decide (tg h % 4 = 0)
  | _, [], _ => rfl
  | j, e :: V, hb => by
    simp only [List.length_cons] at hb
    have ih := frT_find_ldL hT4 hT k hk (j + 1) V (by rw [Nat.add_assoc, Nat.add_comm 1]; exact hb)
    rw [ldL, List.find?_cons, List.find?_cons]
    by_cases hr : realE e = true
    · have hke : fk k (ldP T j e) = fk k e := by simp only [fk, key_ldP_real hr]
      rw [hke]
      cases hfe : fk k e
      · exact ih
      · simp only [Option.map_some, frT]
        rw [tg_ldP hT e (by nlinarith), if_pos hr]
        congr 1
        apply Bool.eq_iff_iff.2
        simp only [decide_eq_true_eq]
        rw [show j * T + tg e % T = T * j + tg e % T by ring, Nat.mul_add_mod, Nat.mod_mod,
          Nat.mod_mod_of_dvd _ hT4]
    · have h1 : fk k (ldP T j e) = false := by
        unfold ldP; rw [if_neg hr]; simp only [fk, key, Matrix.cons_val_zero, dumW_val, decide_eq_false_iff_not]
        omega
      have h2 : fk k e = false := by
        simp only [fk, decide_eq_false_iff_not]; intro he
        simp only [realE, decide_eq_true_eq] at hr; omega
      rw [h1, h2]; exact ih
def clampT (e : Ent w) : Ent w := ![e 0, Word.ofNat w (tg e % T), e 2]
theorem clampT_self {e : Ent w} (h : tg e < T) : clampT (T := T) e = e := by
  unfold clampT; rw [Nat.mod_eq_of_lt h, tg_ofNat_self]; exact eta3 e
theorem realE_mk (e : Ent w) (b : Bool) : realE (mk Q e b) = realE e := rfl
theorem orig_mk (hQ : 4 * Q ≤ 2 ^ w) {y : Ent w} (b : Bool) (h : tg y < Q) :
    orig Q T (mk Q y b) = orig Q T y := by
  unfold orig
  rw [tg_mk hQ b h, show tg y + Q + 2 * Q * b.toNat = tg y + Q * (1 + 2 * b.toNat) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  rfl
theorem orig_ldP (hT : 0 < T) {j : ℕ} {e : Ent w} (hr : realE e = true) (hj : (j + 1) * T ≤ Q) (hQ : Q ≤ 2 ^ w) :
    orig Q T (ldP T j e) = clampT (T := T) e := by
  have ht := tg_ldP hT e (le_trans hj hQ)
  rw [if_pos hr] at ht
  have h1 : tg (ldP T j e) < Q := by
    have := Nat.mod_lt (tg e) hT; rw [ht]; nlinarith
  unfold orig clampT
  rw [Nat.mod_eq_of_lt h1, ht, show j * T + tg e % T = T * j + tg e % T by ring, Nat.mul_add_mod, Nat.mod_mod]
  unfold ldP; rw [if_pos hr]; rfl
theorem pos_ldP (hT : 0 < T) {j : ℕ} {e : Ent w} (hr : realE e = true) (hj : (j + 1) * T ≤ Q) (hQ : Q ≤ 2 ^ w) :
    tg (ldP T j e) % Q / T = j := by
  have ht := tg_ldP hT e (le_trans hj hQ)
  rw [if_pos hr] at ht
  have h0 := Nat.mod_lt (tg e) hT
  have h1 : tg (ldP T j e) < Q := by rw [ht]; nlinarith
  rw [Nat.mod_eq_of_lt h1, ht, show j * T + tg e % T = tg e % T + T * j by ring, Nat.add_mul_div_left _ _ hT,
    Nat.div_eq_of_lt h0, Nat.zero_add]
theorem fm_FP_real (hQ : 4 * Q ≤ 2 ^ w) (hT : 0 < T) (nL : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w)
    (W0 : List (Ent w)) (j : ℕ) (e : Ent w) (hr : realE e = true) (hj : (j + 1) * T ≤ Q) (h : Ent w)
    (hf : W0.find? (fk (key e)) = some h) :
    fmP Q T nL kp stamp (FP Q T W0 (ldP T j e)) =
      if nL ≤ j ∧ kp (clampT (T := T) e) = true then
        (if h ≠ ldP T j e ∧ frT T h = true then stamp (clampT (T := T) e) else clampT (T := T) e)
      else dumE := by
  have hQw : Q ≤ 2 ^ w := by omega
  have hy : tg (ldP T j e) < Q := by
    have ht := tg_ldP hT e (le_trans hj hQw); rw [if_pos hr] at ht
    have := Nat.mod_lt (tg e) hT; rw [ht]; nlinarith
  have hfy : W0.find? (fk (key (ldP T j e))) = some h := by rw [key_ldP_real hr]; exact hf
  have hry : realE (ldP T j e) = true := by rw [realE_ldP]; exact hr
  rw [FP_some Q T hfy]
  by_cases hh : h = ldP T j e
  · rw [if_pos hh]
    unfold fmP
    rw [nb_small hy, orig_ldP hT hr hj hQw, pos_ldP hT hr hj hQw]
    simp only [hry, true_and, Bool.false_eq_true, false_and, if_false]
    by_cases hc : nL ≤ j ∧ kp (clampT (T := T) e) = true
    · rw [if_pos hc, if_pos hc, if_neg (fun h' => h'.1 hh)]
    · rw [if_neg hc, if_neg hc]
  · rw [if_neg hh]
    unfold fmP
    rw [realE_mk, orig_mk hQ _ hy, nb_mk hQ _ hy, cb_mk hQ _ hy, orig_ldP hT hr hj hQw]
    have hp : tg (mk Q (ldP T j e) (frT T h)) % Q / T = j := by
      rw [tg_mk hQ _ hy, show tg (ldP T j e) + Q + 2 * Q * (frT T h).toNat =
        tg (ldP T j e) + Q * (1 + 2 * (frT T h).toNat) by ring, Nat.add_mul_mod_self_left]
      exact pos_ldP hT hr hj hQw
    rw [hp]
    simp only [hry, true_and]
    by_cases hc : nL ≤ j ∧ kp (clampT (T := T) e) = true
    · rw [if_pos hc, if_pos hc]
      by_cases hb : frT T h = true
      · rw [if_pos hb, if_pos ⟨hh, hb⟩]
      · rw [if_neg hb, if_neg (fun h' => hb h'.2)]
    · rw [if_neg hc, if_neg hc]
theorem fm_FP_nonreal (nL : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w)
    (W0 : List (Ent w)) (j : ℕ) (e : Ent w) (hr : realE e = false) :
    realE (fmP Q T nL kp stamp (FP Q T W0 (ldP T j e))) = false := by
  have hry : realE (ldP T j e) = false := by rw [realE_ldP]; exact hr
  have hFP : realE (FP Q T W0 (ldP T j e)) = false := by
    unfold FP; split
    · split_ifs
      · exact hry
      · rw [realE_mk]; exact hry
    · exact hry
  unfold fmP; rw [if_neg (by rw [hFP]; simp)]; exact realE_dumE
theorem ldL_append : ∀ (j : ℕ) (U U' : List (Ent w)), ldL T j (U ++ U') = ldL T j U ++ ldL T (j + U.length) U'
  | _, [], _ => by simp [ldL]
  | j, e :: U, U' => by
    simp only [List.cons_append, ldL, ldL_append (j + 1) U U', List.length_cons]
    rw [show j + 1 + U.length = j + (U.length + 1) by omega]
theorem filter_map_ldL (F : Ent w → Ent w) (g : Ent w → Bool) (hf : Ent w → Ent w) :
    ∀ (j : ℕ) (U : List (Ent w)),
      (∀ i (hi : i < U.length), realE (F (ldP T (j + i) U[i])) = g U[i] ∧
        (g U[i] = true → F (ldP T (j + i) U[i]) = hf U[i])) →
      ((ldL T j U).map F).filter realE = (U.filter g).map hf
  | _, [], _ => rfl
  | j, e :: U, hp => by
    have ih := filter_map_ldL F g hf (j + 1) U fun i hi => by
      have := hp (i + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
    have h0 := hp 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    rw [ldL, List.map_cons, List.filter_cons, List.filter_cons, ih, h0.1]
    split_ifs with hg
    · rw [h0.2 hg, List.map_cons]
    · rfl
theorem passes_perm (hQ : 4 * Q ≤ 2 ^ w) (hT : 0 < T) (hT4 : 4 ∣ T) (kp : Ent w → Bool)
    (stamp : Ent w → Ent w) (hst : ∀ e, key (stamp e) = key e) (hkp : ∀ e, kp e = true → tg e % 4 ≠ 0)
    (VL VB : List (Ent w)) (n2 : ℕ) (hN : (VL.length + VB.length + n2) * T ≤ Q)
    (hVB : ∀ e ∈ VB, realE e = true → tg e < T)
    (Z : List (Ent w)) (hZs : Dict.Sorted Z) (hZp : Z.Perm (ldL T 0 (VL ++ VB ++ List.replicate n2 dumE))) :
    (((fpass Q T (bpass Z)).map (fmP Q T VL.length kp stamp)).filter realE).Perm
      ((VB.filter fun e => realE e && kp e).map (stIf stamp (VL ++ VB))) := by
  have hQw : Q ≤ 2 ^ w := by omega
  set V' := VL ++ VB ++ List.replicate n2 dumE with hV'
  set W0 := ldL T 0 V' with hW0
  have hlen : V'.length = VL.length + VB.length + n2 := by simp [hV']; omega
  have hb : (0 + V'.length) * T ≤ 2 ^ w := by rw [hlen, Nat.zero_add]; exact le_trans hN hQw
  have hinc := ldL_incr hT 0 V' hb
  have hltW : ∀ y ∈ W0, tg y < Q := fun y hy =>
    lt_of_lt_of_le (ldL_lt hT 0 V' hb y hy) (by rw [hlen, Nat.zero_add]; exact hN)
  have hp := bpass_perm Z
  set L := bpass Z
  have hpW : L.Perm W0 := hp.trans hZp
  have hndW : W0.Nodup := hinc.imp fun {a b} h hab => by rw [hab] at h; exact lt_irrefl _ h
  have hndL : L.Nodup := hpW.nodup_iff.2 hndW
  have hsL : Dict.Sorted L := bpass_sorted Z hZs
  have hltL : ∀ y ∈ L, tg y < Q := fun y hy => hltW y (hpW.subset hy)
  rw [fpass_spec hQ L hsL hndL hltL, List.map_map]
  have hfind : ∀ k, L.find? (fk k) = W0.find? (fk k) :=
    find_eq_of_least hpW hinc fun k h hf z hz hzk => bpass_first Z hZs k h hf z (hp.subset hz) hzk
  have hFP : FP Q T L = FP Q T W0 := by funext y; unfold FP; rw [hfind]
  rw [hFP]
  refine ((hpW.map _).filter realE).trans (List.Perm.of_eq ?_)
  set F := fmP Q T VL.length kp stamp ∘ FP Q T W0
  rw [hW0, hV', ldL_append, ldL_append, List.map_append, List.map_append, List.filter_append,
    List.filter_append]
  have hz1 : ((ldL T 0 VL).map F).filter realE = [] := by
    have := filter_map_ldL F (fun _ => false) id 0 VL fun i hi => by
      refine ⟨?_, fun h => absurd h (by simp)⟩
      by_cases hr : realE VL[i] = true
      · have hm : ldP T (0 + i) VL[i] ∈ W0 := by
          rw [hW0, hV', ldL_append, ldL_append]
          exact List.mem_append_left _ (List.mem_append_left _ ((mem_ldL 0 VL _).2 ⟨i, hi, rfl⟩))
        obtain ⟨h, hf⟩ := find_isSome_of_mem (l := W0) (k := key VL[i]) hm (key_ldP_real hr)
        have hjb : (0 + i + 1) * T ≤ Q := by
          have : 0 + i + 1 ≤ VL.length + VB.length + n2 := by omega
          exact le_trans (Nat.mul_le_mul_right _ this) hN
        show realE (fmP Q T VL.length kp stamp (FP Q T W0 (ldP T (0 + i) VL[i]))) = false
        rw [fm_FP_real hQ hT _ kp stamp W0 _ _ hr hjb h hf, if_neg (by omega)]
        exact realE_dumE
      · exact fm_FP_nonreal _ kp stamp W0 _ _ (by simpa using hr)
    simpa using this
  have hz3 : ((ldL T (0 + (VL ++ VB).length) (List.replicate n2 dumE)).map F).filter realE = [] := by
    have := filter_map_ldL F (fun _ => false) id (0 + (VL ++ VB).length) (List.replicate n2 dumE) fun i hi => by
      refine ⟨?_, fun h => absurd h (by simp)⟩
      rw [List.getElem_replicate]
      exact fm_FP_nonreal _ kp stamp W0 _ _ realE_dumE
    simpa using this
  rw [hz1, hz3, List.nil_append, List.append_nil, Nat.zero_add]
  refine filter_map_ldL F (fun e => realE e && kp e) (stIf stamp (VL ++ VB)) VL.length VB fun i hi => ?_
  set e := VB[i]
  have hmem : e ∈ VB := List.getElem_mem hi
  have hposW : ldP T (VL.length + i) e ∈ W0 := by
    rw [hW0, hV', ldL_append, ldL_append]
    refine List.mem_append_left _ (List.mem_append_right _ ((mem_ldL _ VB _).2 ⟨i, hi, ?_⟩))
    rw [Nat.zero_add]
  by_cases hr : realE e = true
  · have hte := hVB e hmem hr
    have hcl : clampT (T := T) e = e := clampT_self hte
    obtain ⟨h, hf⟩ := find_isSome_of_mem (l := W0) (k := key e) hposW (key_ldP_real hr)
    have hjb : (VL.length + i + 1) * T ≤ Q := by
      have : VL.length + i + 1 ≤ VL.length + VB.length + n2 := by omega
      exact le_trans (Nat.mul_le_mul_right _ this) hN
    have hF : F (ldP T (VL.length + i) e) =
        if VL.length ≤ VL.length + i ∧ kp e = true then
          (if h ≠ ldP T (VL.length + i) e ∧ frT T h = true then stamp e else e) else dumE := by
      show fmP Q T VL.length kp stamp (FP Q T W0 (ldP T (VL.length + i) e)) = _
      rw [fm_FP_real hQ hT _ kp stamp W0 _ _ hr hjb h hf, hcl]
    have hfr : frT T h = hdF (VL ++ VB) (key e) := by
      have h1 := frT_find_ldL hT4 hT (key e) (by simpa [realE] using hr) 0 V' hb
      rw [← hW0, hf] at h1
      have h2 : V'.find? (fk (key e)) = (VL ++ VB).find? (fk (key e)) := by
        rw [hV', List.find?_append]
        obtain ⟨u, hu⟩ := find_isSome_of_mem (l := VL ++ VB) (List.mem_append_right _ hmem) rfl
        rw [hu]; rfl
      rw [h2] at h1
      unfold hdF
      rw [← h1]; simp
    have hkf : kp e = true → frT T (ldP T (VL.length + i) e) = false := by
      intro hk
      have := hkp e hk
      unfold frT
      rw [tg_ldP hT e (le_trans hjb hQw), if_pos hr, show (VL.length + i) * T + tg e % T =
        T * (VL.length + i) + tg e % T by ring, Nat.mul_add_mod, Nat.mod_mod, Nat.mod_mod_of_dvd _ hT4]
      simpa using this
    refine ⟨?_, fun hg => ?_⟩
    · rw [hF]
      by_cases hk : kp e = true
      · rw [if_pos ⟨by omega, hk⟩]
        simp only [hr, hk, Bool.and_self]
        split_ifs
        · simp only [realE, hst]; exact hr
        · exact hr
      · rw [if_neg (fun h' => hk h'.2)]; simp [hk, realE_dumE]
    · have hk : kp e = true := by simpa [hr] using hg
      rw [hF, if_pos ⟨by omega, hk⟩, stIf, ← hfr]
      by_cases hb' : frT T h = true
      · rw [if_pos hb']
        rw [if_pos ⟨fun hh => by rw [hh, hkf hk] at hb'; exact absurd hb' (by simp), hb'⟩]
      · rw [if_neg (fun h' => hb' h'.2), if_neg hb']
  · refine ⟨?_, fun hg => absurd hg (by simp [hr])⟩
    show realE (fmP Q T VL.length kp stamp (FP Q T W0 (ldP T (VL.length + i) e))) = _
    rw [fm_FP_nonreal _ kp stamp W0 _ e (by simpa using hr)]
    simp [hr]
end sem
open OblivCircuit OptCompactLib
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem runD_fxC (Q T d : ℕ) (mem : Mem w) : runD (fxC Q T d) mem = fxG Q T d mem := by
  unfold fxC
  rw [runD_opC]; funext x
  split_ifs with h
  · unfold fxG; rw [entAt_restr d mem 0 (by norm_num), entAt_restr d mem 1 (by norm_num)]
    split_ifs
    · rfl
    · simp only [restrictL]; rw [if_pos h]
  · unfold fxG; rw [if_neg]; rw [mem_six] at h; omega
theorem fxG_out (Q T d : ℕ) (mem : Mem w) (x : ℕ) (hx : x < d + 3 ∨ d + 6 ≤ x) : fxG Q T d mem x = mem x := by
  unfold fxG; rw [if_neg (by omega)]
theorem entAt_fxG1 (Q T d : ℕ) (mem : Mem w) :
    entAt (fxG Q T d mem) (d + 3) 0 = fstep Q T (entAt mem d 0) (entAt mem d 1) := by
  funext c
  simp only [entAt, fxG]
  have hc := c.2
  rw [if_pos (by omega)]
  congr 1; apply Fin.ext; simp
theorem fpC_spec (Q T : ℕ) : ∀ (n d : ℕ) (mem : Mem w),
    (∀ x, x < d ∨ d + 3 * n ≤ x → runD (fpC Q T d n) mem x = mem x) ∧
      arr (runD (fpC Q T d n) mem) d n = fpass Q T (arr mem d n)
  | 0, d, mem => ⟨fun _ _ => rfl, rfl⟩
  | 1, d, mem => ⟨fun _ _ => rfl, by simp [fpC, runD, arr, fpass, go]⟩
  | n + 2, d, mem => by
    set m1 := fxG Q T d mem
    obtain ⟨hf, ha⟩ := fpC_spec Q T (n + 1) (d + 3) m1
    have hrun : runD (fpC Q T d (n + 2)) mem = runD (fpC Q T (d + 3) (n + 1)) m1 := by
      simp only [fpC]; rw [runD_append, runD_fxC]
    rw [hrun]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hf x (by omega)]; exact fxG_out Q T d mem x (by omega)
    · have hx0 : entAt (runD (fpC Q T (d + 3) (n + 1)) m1) d 0 = entAt mem d 0 := by
        funext c; simp only [entAt]; have := c.2
        rw [hf _ (by omega)]; exact fxG_out Q T d mem _ (by omega)
      have hrest : arr m1 (d + 3 + 3) n = arr mem (d + 3 + 3) n := by
        simp only [arr]; apply List.map_congr_left; intro j _; funext c
        simp only [entAt]; exact fxG_out Q T d mem _ (by omega)
      have hy : entAt mem d 1 = entAt mem (d + 3) 0 := by funext c; simp only [entAt]
      rw [arr_succ, hx0, ha, arr_succ m1, entAt_fxG1, hrest, arr_succ mem, arr_succ mem (d + 3), ← hy]
      rfl
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_fpC (Q T : ℕ) : ∀ (n d : ℕ), (fpC (w := w) Q T d n).Deterministic
  | 0, _ => det_nil
  | 1, _ => det_nil
  | n + 2, d => det_append (det_opC _ _ _) (det_fpC Q T (n + 1) (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_fpC (Q T : ℕ) : ∀ (n d : ℕ), (fpC (w := w) Q T d n).MaxArity 6
  | 0, _ => arity_nil 6
  | 1, _ => arity_nil 6
  | n + 2, d => arity_append (arity_opC _ _ _ (by simp [six])) (arity_fpC Q T (n + 1) (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_fpC (Q T : ℕ) : ∀ (n d : ℕ), (fpC (w := w) Q T d n).cost ≤ 6 * n
  | 0, _ => le_of_eq rfl
  | 1, _ => by simp [fpC, cost_nil]
  | n + 2, d => by
    simp only [fpC]; rw [cost_append, fxC, cost_opC]
    have := cost_fpC Q T (n + 1) (d + 3); simp [six]; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_fpC (Q T : ℕ) : ∀ (n d : ℕ), CkPos.PosAr (fpC (w := w) Q T d n)
  | 0, _ => CkPos.pos_nil
  | 1, _ => CkPos.pos_nil
  | n + 2, d => CkPos.pos_append (CkPos.pos_opC _ _ _ (by simp [six])) (pos_fpC Q T (n + 1) (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem addr_fpC (Q T : ℕ) : ∀ (n d : ℕ), ∀ g ∈ fpC (w := w) Q T d n, ∀ i, d ≤ g.addr i ∧ g.addr i < d + 3 * n
  | 0, _ => fun g hg => by simp [fpC] at hg
  | 1, _ => fun g hg => by simp [fpC] at hg
  | n + 2, d => fun g hg i => by
    simp only [fpC, List.mem_append] at hg
    rcases hg with hg | hg
    · simp only [fxC, opC, List.mem_singleton] at hg; subst hg
      have := mem_six.1 (List.get_mem (six d) i)
      simp only [gateOf]; omega
    · have := addr_fpC Q T (n + 1) (d + 3) g hg i; omega
theorem mem_three {d x : ℕ} : x ∈ three d ↔ d ≤ x ∧ x < d + 3 := by
  simp only [three, List.mem_cons, List.mem_nil_iff, or_false]; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem entAt_restr3 (d : ℕ) (mem : Mem w) : entAt (restrictL (three d) mem) d 0 = entAt mem d 0 := by
  funext c
  simp only [entAt, restrictL]
  rw [if_pos (mem_three.2 (by have := c.2; omega))]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem runD_mrC (f : Ent w → Ent w) (d : ℕ) (mem : Mem w) : runD (mrC f d) mem = mrG f d mem := by
  unfold mrC
  rw [runD_opC]; funext x
  split_ifs with h
  · unfold mrG; rw [entAt_restr3 d mem]
    rw [mem_three] at h; rw [if_pos h, if_pos h]
  · unfold mrG; rw [if_neg]; rw [mem_three] at h; exact h
theorem entAt_mrG (f : Ent w → Ent w) (d : ℕ) (mem : Mem w) : entAt (mrG f d mem) d 0 = f (entAt mem d 0) := by
  funext c
  simp only [entAt, mrG]
  have hc := c.2
  rw [if_pos (by omega)]
  congr 1; apply Fin.ext; simp
theorem mpC_spec (f : Ent w → Ent w) : ∀ (n d : ℕ) (mem : Mem w),
    (∀ x, x < d ∨ d + 3 * n ≤ x → runD (mpC f d n) mem x = mem x) ∧
      arr (runD (mpC f d n) mem) d n = (arr mem d n).map f
  | 0, d, mem => ⟨fun _ _ => rfl, rfl⟩
  | n + 1, d, mem => by
    set m1 := mrG f d mem
    obtain ⟨hf, ha⟩ := mpC_spec f n (d + 3) m1
    have hrun : runD (mpC f d (n + 1)) mem = runD (mpC f (d + 3) n) m1 := by
      simp only [mpC]; rw [runD_append, runD_mrC]
    have hout : ∀ x, x < d ∨ d + 3 ≤ x → m1 x = mem x := by
      intro x hx; simp only [m1, mrG]; rw [if_neg (by omega)]
    rw [hrun]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hf x (by omega), hout x (by omega)]
    · have hx0 : entAt (runD (mpC f (d + 3) n) m1) d 0 = f (entAt mem d 0) := by
        rw [← entAt_mrG f d mem]
        funext c; simp only [entAt]; rw [hf _ (by omega)]
      have hrest : arr m1 (d + 3) n = arr mem (d + 3) n := by
        simp only [arr]; apply List.map_congr_left; intro j _; funext c
        simp only [entAt]; exact hout _ (by omega)
      rw [arr_succ, hx0, ha, hrest, arr_succ mem, List.map_cons]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_mpC (f : Ent w → Ent w) : ∀ (n d : ℕ), (mpC f d n).Deterministic
  | 0, _ => det_nil
  | n + 1, d => det_append (det_opC _ _ _) (det_mpC f n (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_mpC (f : Ent w → Ent w) : ∀ (n d : ℕ), (mpC f d n).MaxArity 3
  | 0, _ => arity_nil 3
  | n + 1, d => arity_append (arity_opC _ _ _ (by simp [three])) (arity_mpC f n (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_mpC (f : Ent w → Ent w) : ∀ (n d : ℕ), (mpC f d n).cost ≤ 3 * n
  | 0, _ => le_of_eq rfl
  | n + 1, d => by
    simp only [mpC]; rw [cost_append, mrC, cost_opC]
    have := cost_mpC f n (d + 3); simp [three]; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_mpC (f : Ent w → Ent w) : ∀ (n d : ℕ), CkPos.PosAr (mpC f d n)
  | 0, _ => CkPos.pos_nil
  | n + 1, d => CkPos.pos_append (CkPos.pos_opC _ _ _ (by simp [three])) (pos_mpC f n (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem addr_mpC (f : Ent w → Ent w) : ∀ (n d : ℕ), ∀ g ∈ mpC f d n, ∀ i, d ≤ g.addr i ∧ g.addr i < d + 3 * n
  | 0, _ => fun g hg => by simp [mpC] at hg
  | n + 1, d => fun g hg i => by
    simp only [mpC, List.mem_append] at hg
    rcases hg with hg | hg
    · simp only [mrC, opC, List.mem_singleton] at hg; subst hg
      have := mem_three.1 (List.get_mem (three d) i)
      simp only [gateOf]; omega
    · have := addr_mpC f n (d + 3) g hg i; omega
theorem glG_t (A : List ℕ) (d : ℕ) (T : ℕ) (a : ℕ) : (glG (w := w) A d T a).t = d + a := by
  unfold glG; split_ifs <;> rfl
theorem glG_len (A : List ℕ) (d : ℕ) (T : ℕ) (a : ℕ) : (glG (w := w) A d T a).src.length ≤ 3 := by
  unfold glG; split_ifs <;> simp
theorem glG_src (A : List ℕ) (d : ℕ) (T : ℕ) (a : ℕ) :
    ∀ x ∈ (glG (w := w) A d T a).src, ∃ b ∈ A, b ≤ x ∧ x < b + 3 := by
  intro x hx
  unfold glG at hx
  split_ifs at hx with h1
  · have hb : A.getD (a / 3) 0 ∈ A := by
      rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem _
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    exact ⟨_, hb, by omega, by omega⟩
  · simp at hx
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem glC_spec (A : List ℕ) (d n2 : ℕ) (T : ℕ) (mem : Mem w)
    (hA : ∀ b ∈ A, b + 3 ≤ d ∨ d + 3 * (A.length + n2) ≤ b) :
    (∀ x, x < d ∨ d + 3 * (A.length + n2) ≤ x → runD (glC A d n2 T) mem x = mem x) ∧
      arr (runD (glC A d n2 T) mem) d (A.length + n2) =
        (List.range (A.length + n2)).map fun j => ldP T j ((A.map fun b => entAt mem b 0).getD j dumE) := by
  set gs := (List.range (3 * (A.length + n2))).map (glG (w := w) A d T)
  have hts : gs.map CExt.CG.t = (List.range (3 * (A.length + n2))).map (d + ·) := by
    simp only [gs, List.map_map]; apply List.map_congr_left; intro a _; exact glG_t _ _ _ _
  have hT : (gs.map CExt.CG.t).Nodup := by
    rw [hts]; exact List.nodup_range.map (fun a b h => by simpa using h)
  have hS : ∀ g ∈ gs, ∀ h ∈ gs, g.t ∉ h.src := by
    intro g hg h hh hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hh
    rw [List.mem_range] at ha hb
    rw [glG_t] at hm
    obtain ⟨c, hc, h1, h2⟩ := glG_src A d T b _ hm
    have := hA c hc
    omega
  obtain ⟨hf, hv⟩ := CExt.passC_spec gs hT hS mem
  have hval : ∀ a < 3 * (A.length + n2), runD (CExt.passC gs) mem (d + a) =
      ldP T (a / 3) (if a / 3 < A.length then entAt mem (A.getD (a / 3) 0) 0 else dumE)
        ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩ := by
    intro a ha
    have := hv (glG A d T a) (List.mem_map.2 ⟨a, List.mem_range.2 ha, rfl⟩)
    rw [glG_t] at this; rw [this]
    unfold glG
    split_ifs with h1
    · simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
      congr 2
      funext c; fin_cases c <;> simp [entAt]
    · rfl
  refine ⟨fun x hx => hf x ?_, ?_⟩
  · rw [hts]; intro hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    rw [List.mem_range] at ha; omega
  · show arr (runD (CExt.passC gs) mem) d (A.length + n2) = _
    rw [arr]
    apply List.map_congr_left; intro j hj
    rw [List.mem_range] at hj
    funext c
    simp only [entAt]
    have hc := c.2
    rw [show d + 3 * j + ↑c = d + (3 * j + ↑c) by ring, hval (3 * j + c) (by omega)]
    have e1 : (3 * j + ↑c) / 3 = j := by omega
    have e2 : (⟨(3 * j + ↑c) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = c := Fin.ext (by simp)
    simp only [e1, e2]
    have : (if j < A.length then entAt mem (A.getD j 0) 0 else dumE) =
        (A.map fun b => entAt mem b 0).getD j dumE := by
      split_ifs with h
      · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h),
          List.getElem_map]
      · rw [List.getD_eq_default _ _ (by simp; omega)]
    rw [this]
theorem sortS_arr (n d : ℕ) (m : Mem w) :
    (∀ x, x < d ∨ d + 3 * n ≤ x → runD (PerfORAM.sortS 3 n d (fun x => x.val)) m x = m x) ∧
    ∃ Z : List (Ent w), Dict.Sorted Z ∧ Z.Perm (arr m d n) ∧
      arr (runD (PerfORAM.sortS 3 n d (fun x => x.val)) m) d n = Z := by
  obtain ⟨t'⟩ := tapeNE (PerfORAM.sortS (w := w) 3 n d (fun x => x.val))
  obtain ⟨hs1, hs2⟩ := PerfORAM.sortS_spec 3 n d (by norm_num) (fun x => x.val) m t'
  rw [run_eq_runD _ (PerfORAM.det_sortS _ _ _ _)] at hs1
  rw [hs1]
  set σ := permOf (network n).comparators
    (fun i => (OptCompact.header (by norm_num) (OblivCircuit.readRecs w 3 n d m i)).val)
  refine ⟨fun x hx => ?_, List.ofFn (OblivCircuit.readRecs w 3 n d m ∘ σ), ?_, ?_, ?_⟩
  · simp only [PerfORAM.writeRecs]
    rw [dif_neg (by omega)]
  · unfold Dict.Sorted
    rw [List.pairwise_ofFn]
    intro i j hij
    exact hs2 (le_of_lt hij)
  · refine (Equiv.Perm.ofFn_comp_perm σ _).trans ?_
    rw [ofFn_readRecs]
  · rw [arr_writeRecs]
theorem ldL_eq_range (T : ℕ) : ∀ (j : ℕ) (U : List (Ent w)),
    ldL T j U = (List.range U.length).map fun i => ldP T (j + i) (U.getD i dumE)
  | _, [] => rfl
  | j, e :: U => by
    rw [ldL, ldL_eq_range T (j + 1) U, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left; intro i _
    simp only [Function.comp_apply, List.getD_cons_succ]
    rw [show j + (i + 1) = j + 1 + i by omega]
theorem load_eq (T : ℕ) (U : List (Ent w)) (n2 : ℕ) :
    ((List.range (U.length + n2)).map fun j => ldP T j (U.getD j dumE)) =
      ldL T 0 (U ++ List.replicate n2 dumE) := by
  rw [ldL_eq_range]
  simp only [List.length_append, List.length_replicate, Nat.zero_add]
  apply List.map_congr_left; intro i hi
  rw [List.mem_range] at hi
  congr 1
  by_cases h : i < U.length
  · rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left h]
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_right (by omega), List.getElem_replicate]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_cA2s (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) :
    (cA2s A nL d2 n2 Q T kp stamp).Deterministic :=
  det_append (CExt.det_passC _) (det_append (PerfORAM.det_sortS _ _ _ _) (det_append (det_bpC _ _)
    (det_append (det_fpC _ _ _ _) (det_append (det_mpC _ _ _) (PerfORAM.det_sortS _ _ _ _)))))
section run
variable (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) (mem : Mem w)
  (hA : ∀ b ∈ A, b + 3 ≤ d2 ∨ d2 + 3 * (A.length + n2) ≤ b)
  (tp : Circuit.Tape (cA2s A nL d2 n2 Q T kp stamp))
include hA in
theorem cA2s_run :
    (∀ x, x < d2 ∨ d2 + 3 * (A.length + n2) ≤ x →
      Circuit.run (cA2s A nL d2 n2 Q T kp stamp) tp mem x = mem x) ∧
    ∃ Z Y : List (Ent w), Dict.Sorted Z ∧
      Z.Perm (ldL T 0 ((A.map fun b => entAt mem b 0) ++ List.replicate n2 dumE)) ∧ Dict.Sorted Y ∧
      Y.Perm ((fpass Q T (bpass Z)).map (fmP Q T nL kp stamp)) ∧
      arr (Circuit.run (cA2s A nL d2 n2 Q T kp stamp) tp mem) d2 (A.length + n2) = Y := by
  rw [run_eq_runD _ (det_cA2s A nL d2 n2 Q T kp stamp), cA2s, runD_append, runD_append, runD_append,
    runD_append, runD_append]
  set N := A.length + n2
  obtain ⟨hf1, ha1⟩ := glC_spec A d2 n2 T mem hA
  set m1 := runD (glC A d2 n2 T) mem
  obtain ⟨hf2, Z, hZs, hZp, ha2⟩ := sortS_arr N d2 m1
  set m2 := runD (PerfORAM.sortS 3 N d2 (fun x => x.val)) m1
  obtain ⟨hf3, ha3⟩ := bpC_spec N d2 m2
  set m3 := runD (bpC d2 N) m2
  obtain ⟨hf4, ha4⟩ := fpC_spec Q T N d2 m3
  set m4 := runD (fpC Q T d2 N) m3
  obtain ⟨hf5, ha5⟩ := mpC_spec (fmP Q T nL kp stamp) N d2 m4
  set m5 := runD (mpC (fmP Q T nL kp stamp) d2 N) m4
  obtain ⟨hf6, Y, hYs, hYp, ha6⟩ := sortS_arr N d2 m5
  have hl : (A.map fun b => entAt mem b 0).length = A.length := List.length_map _
  refine ⟨fun x hx => ?_, Z, Y, hZs, hZp.trans (List.Perm.of_eq ?_), hYs, hYp.trans (List.Perm.of_eq ?_), ha6⟩
  · rw [hf6 x hx, hf5 x hx, hf4 x hx, hf3 x hx, hf2 x hx, hf1 x hx]
  · rw [ha1, ← load_eq, hl]
  · rw [ha5, ha4, ha3, ha2]
include hA in
theorem cA2s_perm (AL AB : List ℕ) (hAe : A = AL ++ AB) (hnL : nL = AL.length)
    (hQ : 4 * Q ≤ 2 ^ w) (hT : 0 < T) (hT4 : 4 ∣ T) (hN : (A.length + n2) * T ≤ Q)
    (hst : ∀ e, key (stamp e) = key e) (hkp : ∀ e, kp e = true → tg e % 4 ≠ 0)
    (hVB : ∀ e ∈ AB.map (fun b => entAt mem b 0), realE e = true → tg e < T)
    (hc : (AB.map fun b => entAt mem b 0).countP (fun e => realE e && kp e) ≤ n2) :
    ((arr (Circuit.run (cA2s A nL d2 n2 Q T kp stamp) tp mem) d2 n2).filter realE).Perm
      (((AB.map fun b => entAt mem b 0).filter fun e => realE e && kp e).map
        (stIf stamp (A.map fun b => entAt mem b 0))) := by
  obtain ⟨_, Z, Y, hZs, hZp, hYs, hYp, hO⟩ := cA2s_run A nL d2 n2 Q T kp stamp mem hA tp
  have hV : (A.map fun b => entAt mem b 0) = (AL.map fun b => entAt mem b 0) ++ (AB.map fun b => entAt mem b 0) := by
    rw [hAe, List.map_append]
  rw [hV] at hZp ⊢
  have hN' : ((AL.map fun b => entAt mem b 0).length + (AB.map fun b => entAt mem b 0).length + n2) * T ≤ Q := by
    simp only [List.length_map]; rw [hAe, List.length_append] at hN; exact hN
  have hP := passes_perm hQ hT hT4 kp stamp hst hkp _ _ n2 hN' hVB Z hZs hZp
  rw [List.length_map, ← hnL] at hP
  have hYf := (hYp.filter realE).trans hP
  have hcY : Y.countP realE ≤ n2 := by
    rw [List.countP_eq_length_filter, hYf.length_eq, List.length_map, ← List.countP_eq_length_filter]; exact hc
  rw [← arr_take _ d2 n2 (A.length + n2) (by omega), hO, filter_take_real n2 Y hYs hcY]
  exact hYf
end run
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_cA2s (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) :
    (cA2s A nL d2 n2 Q T kp stamp).MaxArity 8 :=
  arity_append (CExt.arity_passC _ fun g hg => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; have := glG_len (w := w) A d2 T a; omega)
    (arity_append (PerfORAM.arity_sortS _ _ _ _) (arity_append
      (fun g hg => (arity_bpC _ _ g hg).trans (by norm_num))
      (arity_append (fun g hg => (arity_fpC _ _ _ _ g hg).trans (by norm_num))
        (arity_append (fun g hg => (arity_mpC _ _ _ g hg).trans (by norm_num))
          (PerfORAM.arity_sortS _ _ _ _)))))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_cA2s (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) :
    CkPos.PosAr (cA2s A nL d2 n2 Q T kp stamp) :=
  CkPos.pos_append (CkPos.pos_passC _) (CkPos.pos_append (CkPos.pos_shiftC _ _ (CkPos.pos_netC _ _ _))
    (CkPos.pos_append (pos_bpC _ _) (CkPos.pos_append (pos_fpC _ _ _ _) (CkPos.pos_append (pos_mpC _ _ _)
      (CkPos.pos_shiftC _ _ (CkPos.pos_netC _ _ _))))))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_cA2s (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) :
    (cA2s A nL d2 n2 Q T kp stamp).cost ≤
      27 * (A.length + n2) + 2 * (10 ^ 65 * 3 * (A.length + n2) * Nat.clog 2 (A.length + n2)) := by
  rw [cA2s, cost_append, cost_append, cost_append, cost_append, cost_append]
  have h1 := CExt.cost_passC ((List.range (3 * (A.length + n2))).map (glG (w := w) A d2 T))
    (B := 4) fun g hg => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; have := glG_len (w := w) A d2 T a; omega
  simp only [List.length_map, List.length_range] at h1
  have h2 := PerfORAM.cost_sortS (w := w) 3 (A.length + n2) d2 (fun x => x.val)
  have h3 := cost_bpC (w := w) (A.length + n2) d2
  have h4 := cost_fpC (w := w) Q T (A.length + n2) d2
  have h5 := cost_mpC (w := w) (fmP Q T nL kp stamp) (A.length + n2) d2
  unfold glC; omega
theorem addr_cA2s (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) :
    ∀ g ∈ cA2s A nL d2 n2 Q T kp stamp, ∀ i,
      (d2 ≤ g.addr i ∧ g.addr i < d2 + 3 * (A.length + n2)) ∨ ∃ b ∈ A, b ≤ g.addr i ∧ g.addr i < b + 3 := by
  intro g hg i
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨cg, hcg, hm⟩ := addr_passC hg i
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hcg
    rw [List.mem_range] at ha
    rcases List.mem_cons.1 hm with h | h
    · left; rw [h, glG_t]; omega
    · right; exact glG_src A d2 T a _ h
  rcases List.mem_append.1 hg with hg | hg
  · left; exact PerfORAM.addr_sortS 3 _ d2 _ (by norm_num) g hg i
  rcases List.mem_append.1 hg with hg | hg
  · left; exact addr_bpC _ _ g hg i
  rcases List.mem_append.1 hg with hg | hg
  · left; exact addr_fpC _ _ _ _ g hg i
  rcases List.mem_append.1 hg with hg | hg
  · left; exact addr_mpC _ _ _ g hg i
  · left; exact PerfORAM.addr_sortS 3 _ d2 _ (by norm_num) g hg i
theorem stIf_stampE (V : List (Ent w)) : stIf stampE V = mkSt V := by
  funext e; rfl
theorem realE_kpS (p : Rebuild.RPar w) (c : ℕ) : (fun e => realE e && kpS p c e) = kpS p c := by
  funext e; simp only [kpS]; cases realE e <;> rfl
theorem arr_base (m : Mem w) (xo xB n : ℕ) :
    (((List.range n).map (fun j => xB + 3 * j)).map (xo + ·)).map (fun b => entAt m b 0) = arr m (xo + xB) n := by
  rw [arr_eq_map, List.map_map, List.map_map, List.map_map]
  apply List.map_congr_left; intro j _; simp only [Function.comp, Nat.add_assoc]
theorem vA_split (p : Rebuild.RPar w) (lvD xB : ℕ) (cD nEo : ℕ → ℕ) (c : ℕ) :
    vA p lvD xB cD nEo c = (vAdL lvD 0 (cD c)).map (p.xout + ·) ++
      ((List.range (nEo c)).map (fun j => xB + 3 * j)).map (p.xout + ·) := by
  simp only [vA, vAd, List.map_append]
theorem rcon_cA_D2s (p : Rebuild.RPar w) (L lvD xB d2 Q T : ℕ) (cD nEo n2 : ℕ → ℕ) (hx0 : p.xa0 = 0)
    (X : ℕ → PerfORAM.EmbedR.Circ w)
    (hA : ∀ c, p.cA c = cA2s (vA p lvD xB cD nEo c) (vAdL lvD 0 (cD c)).length d2 (n2 c) Q T (kpS p c) stampE ++ X c)
    (hfr : ∀ c, ∀ b ∈ vA p lvD xB cD nEo c, b + 3 ≤ d2 ∨ d2 + 3 * ((vA p lvD xB cD nEo c).length + n2 c) ≤ b)
    (hX : ∀ c, ∀ g ∈ X c, ∀ i, ¬ (d2 ≤ g.addr i ∧ g.addr i < d2 + 3 * n2 c))
    (hQ : 4 * Q ≤ 2 ^ w) (hT : 0 < T) (hT4 : 4 ∣ T) (hLT : 8 * L ≤ T)
    (hN : ∀ c, ((vA p lvD xB cD nEo c).length + n2 c) * T ≤ Q) :
    ∀ c (t : Circuit.Tape (p.cA c)) (m : Mem w),
      (arr m (p.xout + xB) (nEo c)).countP (kpS p c) ≤ n2 c →
      (∀ e ∈ arr m (p.xout + xB) (nEo c), realE e = true → (e 1).val < 8 * L) →
      ((arr (Circuit.run (p.cA c) t m) d2 (n2 c)).filter realE).Perm
        (((arr m (p.xout + xB) (nEo c)).filter (kpS p c)).map
          (mkSt (dview (fun b => m (p.xout + b - p.xa0)) lvD (cD c) (p.xa0 + xB) (nEo c)))) := by
  intro c t m hc htg
  set A := vA p lvD xB cD nEo c with hAd
  set C2 := cA2s A (vAdL lvD 0 (cD c)).length d2 (n2 c) Q T (kpS p c) stampE
  have key : ∀ (cc : Circuit (OblivRAM.Word w)) (he : cc = C2 ++ X c) (t : Circuit.Tape cc),
      arr (Circuit.run cc t m) d2 (n2 c) =
        arr (Circuit.run C2 ((OptShuffleAux.tapeAppend _ _ (he ▸ t)).1) m) d2 (n2 c) := by
    intro cc he t; subst he
    rw [OptShuffleAux.run_append]
    apply Dict.arr_congr
    intro x hx1 hx2
    exact (PRun.run_frame (fun a => d2 ≤ a ∧ a < d2 + 3 * n2 c) (X c) (hX c) _ _ _ (fun _ _ => rfl)).2 x ⟨hx1, hx2⟩
  rw [key (p.cA c) (hA c) t]
  have hAB := arr_base m p.xout xB (nEo c)
  have hP := cA2s_perm A (vAdL lvD 0 (cD c)).length d2 (n2 c) Q T (kpS p c) stampE m (hfr c)
    ((OptShuffleAux.tapeAppend _ _ (hA c ▸ t)).1) ((vAdL lvD 0 (cD c)).map (p.xout + ·))
    (((List.range (nEo c)).map (fun j => xB + 3 * j)).map (p.xout + ·)) (vA_split p lvD xB cD nEo c)
    (List.length_map _).symm hQ hT hT4 (hN c) key_stampE
    (fun e h => by simp only [kpS, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2)
    (fun e he hr => by rw [hAB] at he; exact lt_of_lt_of_le (htg e he hr) hLT)
    (by rw [hAB, realE_kpS]; exact hc)
  rw [hAB, realE_kpS, stIf_stampE] at hP
  have hV : (A.map fun b => entAt m b 0) =
      dview (fun b => m (p.xout + b - p.xa0)) lvD (cD c) (p.xa0 + xB) (nEo c) := by
    rw [hx0, Nat.zero_add, dview_img]; rfl
  rw [hV] at hP
  exact hP
theorem rcon_cA_D1s (p : Rebuild.RPar w) (lvD xB d2 W d1 Q T : ℕ) (cD nEo n2 : ℕ → ℕ)
    (kp : ℕ → Ent w → Bool) (hx0 : p.xa0 = 0)
    (hA : ∀ c, p.cA c = cA2s (vA p lvD xB cD nEo c) (vAdL lvD 0 (cD c)).length d2 (n2 c) Q T (kp c) stampE ++
      cA1c (vA p lvD xB cD nEo c) W d1 (drpS p c))
    (hL : ∀ c, A1Lay (vA p lvD xB cD nEo c) W d1)
    (hfr : ∀ c, ∀ b ∈ vA p lvD xB cD nEo c, b + 3 ≤ d2 ∨ d2 + 3 * ((vA p lvD xB cD nEo c).length + n2 c) ≤ b)
    (hw : 1 ≤ w) (hn : ∀ c, 2 * (vA p lvD xB cD nEo c).length + 1 < 2 ^ w) :
    ∀ c (t : Circuit.Tape (p.cA c)) (m : Mem w),
      DistinctKeys (readArrAt d1 (vA p lvD xB cD nEo c).length (Circuit.run (p.cA c) t m)) ∧
      ∀ k : OblivRAM.Word w, k.val < 2 ^ w - 1 →
        findKey (readArrAt d1 (vA p lvD xB cD nEo c).length (Circuit.run (p.cA c) t m)) k =
          ((dview (fun b => m (p.xout + b - p.xa0)) lvD (cD c) (p.xa0 + xB) (nEo c)).find? (fk k.val)).bind
            fun e => if drpS p c e = true then none else some (e 2) := by
  intro c t m
  obtain ⟨t₁, t₂, e⟩ := run_split (hA c) t m
  rw [e]
  set m' := Circuit.run (cA2s (vA p lvD xB cD nEo c) (vAdL lvD 0 (cD c)).length d2 (n2 c) Q T (kp c) stampE) t₁ m
  have hf := (cA2s_run (vA p lvD xB cD nEo c) (vAdL lvD 0 (cD c)).length d2 (n2 c) Q T (kp c) stampE m (hfr c) t₁).1
  have hV : (vA p lvD xB cD nEo c).map (fun b => entAt m' b 0) = (vA p lvD xB cD nEo c).map (fun b => entAt m b 0) := by
    apply List.map_congr_left; intro b hb; funext i
    simp only [entAt]
    have := hfr c b hb; have := i.2
    exact hf _ (by omega)
  obtain ⟨h1, h2⟩ := cA1c_D1 (vA p lvD xB cD nEo c) W d1 (drpS p c) (hL c) m' t₂ hw (hn c)
  refine ⟨h1, fun k hk => ?_⟩
  rw [h2 k hk, hV, vA, ← dview_img, hx0, Nat.zero_add]
end Headline.CircAS
end
section
set_option autoImplicit false
namespace Headline.RInst
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr Headline.Access Headline.Rebuild Headline.GRun Headline.HSched Headline.Inst
variable {w : ℕ}
theorem vAdL_bound : ∀ (n i c : ℕ), ∀ b ∈ CircA1.vAdL n i c, b + 3 ≤ lA (i + n)
  | 0, i, c, b, hb => by simp [CircA1.vAdL] at hb
  | n + 1, i, c, b, hb => by
    simp only [CircA1.vAdL, List.mem_append] at hb
    rcases hb with hb | hb
    · split_ifs at hb
      · simp only [List.mem_map, List.mem_range] at hb
        obtain ⟨j, hj, rfl⟩ := hb
        have h1 := lA_succ i
        have h2 := lA_mono (show i + 1 ≤ i + (n + 1) by omega)
        rw [sA_eq] at h1
        omega
      · simp at hb
    · have := vAdL_bound n (i + 1) (c / 2) b hb
      rw [show i + 1 + n = i + (n + 1) by omega] at this
      exact this
theorem vA_bound (p : RPar w) (lv xB : ℕ) (cD nEo : ℕ → ℕ) (c : ℕ) (h : lA lv ≤ xB) :
    ∀ b ∈ CircA1.vA p lv xB cD nEo c, p.xout ≤ b ∧ b + 3 ≤ p.xout + xB + 3 * nEo c := by
  intro b hb
  simp only [CircA1.vA, CircA1.vAd, List.mem_map, List.mem_append, List.mem_range] at hb
  obtain ⟨v, hv, rfl⟩ := hb
  rcases hv with hv | ⟨j, hj, rfl⟩
  · have := vAdL_bound lv 0 (cD c) v hv
    rw [Nat.zero_add] at this
    omega
  · omega
section mk
variable (I : IPar w) (nT : ℕ → ℕ) (n2 m₁ m₂ : ℕ)
variable (hC : AccC)
theorem lA_bB : lA I.lv ≤ I.bB := lA_mono (Nat.le_succ _)
theorem vAI_bound (c : ℕ) : ∀ b ∈ vAI I nT n2 m₁ m₂ c, I.zb ≤ b ∧ b + 3 ≤ I.zb + I.bB + 3 * (n2 + m₁ + m₂) := by
  intro b hb
  have h := vA_bound _ I.lv I.bB (cD I) (nEo I n2 m₁ m₂) c (lA_bB I) b hb
  have := nEo_le I n2 m₁ m₂ c
  exact ⟨h.1, by have := h.2; change b + 3 ≤ I.zb + I.bB + 3 * nEo I n2 m₁ m₂ c at this; omega⟩
theorem cOff_eq : ∀ i, (mkI I nT n2 m₁ m₂ hC).cOff i = (mkZ I nT n2 m₁ m₂).cOff i
  | 0 => rfl
  | i + 1 => by simp only [IPar.cOff]; rw [cOff_eq i]; rfl
theorem cbase_eq : (mkI I nT n2 m₁ m₂ hC).toA.cbase = (mkZ I nT n2 m₁ m₂).toA.cbase := by
  funext i; show (mkI I nT n2 m₁ m₂ hC).cOff i + 990 = (mkZ I nT n2 m₁ m₂).cOff i + 990
  rw [cOff_eq]
theorem cB_eq (c : ℕ) : (mkI I nT n2 m₁ m₂ hC).toR.cB c =
    CircBS.cBs hC.orp hC.multi hC.cmp hC.rd
      (CircBS.blk (n1 I nT n2 m₁ m₂ c) nT (CircBS.xsF (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR c))
      (CircBS.blk (aD1 I n2 m₁ m₂) (mkI I nT n2 m₁ m₂ hC).toA.cbase
        (CircBS.xsF (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR c))
      (CircBS.blk (3 * nV I (n2 + m₁ + m₂)) I.cSp (CircBS.xsF (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR c))
      (aWb I n2 m₁ m₂) (aQb I nT n2 m₁ m₂)
      ((mkI I nT n2 m₁ m₂ hC).toA.cbase ((mkI I nT n2 m₁ m₂ hC).toR.tj c))
      ((mkI I nT n2 m₁ m₂ hC).toA.cSp ((mkI I nT n2 m₁ m₂ hC).toR.tj c)) (nT ((mkI I nT n2 m₁ m₂ hC).toR.tj c)) := by
  rw [cbase_eq]; rfl
theorem cC_eq (c : ℕ) : (mkI I nT n2 m₁ m₂ hC).toR.cC c =
    CircC.cCc (aD2 I n2 m₁ m₂) n2 ((mkI I nT n2 m₁ m₂ hC).toA.cbase ((mkI I nT n2 m₁ m₂ hC).toR.tj c) +
      3 * nT ((mkI I nT n2 m₁ m₂ hC).toR.tj c)) ((mkI I nT n2 m₁ m₂ hC).toR.tj c) m₁ m₂
      (mkI I nT n2 m₁ m₂ hC).toR.src := by
  rw [cbase_eq]; rfl
variable {I nT n2 m₁ m₂}
theorem hdA (h : RHy I nT n2 m₁ m₂) (c : ℕ) :
    (mkI I nT n2 m₁ m₂ hC).toR.xout + I.bB + 3 * nEo I n2 m₁ m₂ c ≤ aD2 I n2 m₁ m₂ ∨
      aD2 I n2 m₁ m₂ + 3 * (nEo I n2 m₁ m₂ c + n2) ≤ (mkI I nT n2 m₁ m₂ hC).toR.xout + I.bB := by
  left
  have := nEo_le I n2 m₁ m₂ c; have := h.hxn
  show I.zb + I.bB + 3 * nEo I n2 m₁ m₂ c ≤ I.zb + I.nX + 3 * (n2 + m₁ + m₂)
  omega
theorem a1lay (h : RHy I nT n2 m₁ m₂) (c : ℕ) :
    CircA1.A1Lay (vAI I nT n2 m₁ m₂ c) (aW1 I n2 m₁ m₂) (aD1 I n2 m₁ m₂) := by
  have hx := h.hxn
  have hn := n1_le I nT n2 m₁ m₂ c
  unfold n1 at hn
  refine ⟨fun b hb => Or.inl ?_, fun b hb => Or.inl ?_, Or.inl ?_⟩
  · have := (vAI_bound I nT n2 m₁ m₂ c b hb).2; unfold aW1 aD2; omega
  · have := (vAI_bound I nT n2 m₁ m₂ c b hb).2; unfold aD1 aW1 aD2; omega
  · unfold aD1; omega
theorem clay (c : ℕ) :
    CircC.CLay (aD2 I n2 m₁ m₂) n2 ((mkI I nT n2 m₁ m₂ hC).toA.cbase ((mkI I nT n2 m₁ m₂ hC).toR.tj c) +
      3 * nT ((mkI I nT n2 m₁ m₂ hC).toR.tj c)) m₁ m₂ (mkI I nT n2 m₁ m₂ hC).toR.src := by
  have hq := cbase_ge I nT n2 m₁ m₂ hC ((mkI I nT n2 m₁ m₂ hC).toR.tj c)
  have e : (mkI I nT n2 m₁ m₂ hC).toR.src = I.zb + I.nX := rfl
  rw [e]
  refine ⟨Or.inr ?_, Or.inr ?_⟩
  · unfold aD2; omega
  · unfold aQb aWb aD1 aW1 aD2 at hq; omega
noncomputable def rcon (h : RHy I nT n2 m₁ m₂) : Contr.RCon (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR m₁ m₂ where
  nT := nT
  lvD := I.lv
  cD := cD I
  xB := I.bB
  nEo := nEo I n2 m₁ m₂
  nE := fun _ => n2 + m₁ + m₂
  hnB := fun _ => rfl
  d1 := aD1 I n2 m₁ m₂
  n1 := n1 I nT n2 m₁ m₂
  d2 := aD2 I n2 m₁ m₂
  n2 := fun _ => n2
  hn2 := fun _ => h.hn2
  cA_D2 := CircAS.rcon_cA_D2s (mkI I nT n2 m₁ m₂ hC).toR I.K I.lv I.bB (aD2 I n2 m₁ m₂) (qQ I n2 m₁ m₂) (tT I)
    (cD I) (nEo I n2 m₁ m₂) (fun _ => n2) rfl
    (fun c => CircA1.cA1c (vAI I nT n2 m₁ m₂ c) (aW1 I n2 m₁ m₂) (aD1 I n2 m₁ m₂)
      (drpS (mkZ I nT n2 m₁ m₂).toR c)) (fun _ => rfl) (fun c b hb => Or.inl (by
      have := (vAI_bound I nT n2 m₁ m₂ c b hb).2; have := h.hxn; unfold aD2; omega)) (by
      intro c g hg i hi
      have hx := h.hxn
      have hn := n1_le I nT n2 m₁ m₂ c
      unfold n1 at hn
      rcases CircA1.addr_cA1c _ _ _ _ g hg i with h1 | h1 | ⟨b, hb, h1⟩
      · unfold aW1 at h1; omega
      · unfold aD1 aW1 at h1; omega
      · have := (vAI_bound I nT n2 m₁ m₂ c b hb).2; unfold aD2 at hi; omega)
    (h.hQ) (by unfold tT; omega) (⟨2 * (I.K + 1), by unfold tT; ring⟩) (by unfold tT; omega) (fun c => by
      have := n1_le I nT n2 m₁ m₂ c
      have e : (CircA1.vA (mkI I nT n2 m₁ m₂ hC).toR I.lv I.bB (cD I) (nEo I n2 m₁ m₂) c).length =
        n1 I nT n2 m₁ m₂ c := rfl
      rw [e]; unfold qQ; exact Nat.mul_le_mul_right _ (by omega))
  cA_D1 := CircAS.rcon_cA_D1s (mkI I nT n2 m₁ m₂ hC).toR I.lv I.bB (aD2 I n2 m₁ m₂) (aW1 I n2 m₁ m₂)
    (aD1 I n2 m₁ m₂) (qQ I n2 m₁ m₂) (tT I) (cD I) (nEo I n2 m₁ m₂) (fun _ => n2)
    (fun c => kpS (mkZ I nT n2 m₁ m₂).toR c) rfl (fun _ => rfl)
    (a1lay (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) h)
    (fun c b hb => Or.inl (by
      have := (vAI_bound I nT n2 m₁ m₂ c b hb).2; have := h.hxn; unfold aD2; omega))
    h.hw (fun c => by
      have := n1_le I nT n2 m₁ m₂ c; have := h.hnV
      have e : (CircA1.vA (mkI I nT n2 m₁ m₂ hC).toR I.lv I.bB (cD I) (nEo I n2 m₁ m₂) c).length =
        n1 I nT n2 m₁ m₂ c := rfl
      omega)
  cB_load := CircBS.rcon_cBs_load hC.orp hC.multi hC.cmp hC.rd (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR
    nT (aD1 I n2 m₁ m₂) (n1 I nT n2 m₁ m₂) (fun c => CircBS.blk (3 * nV I (n2 + m₁ + m₂)) I.cSp (xsI I nT n2 m₁ m₂ hC c))
    (aWb I n2 m₁ m₂) (aQb I nT n2 m₁ m₂) (cB_eq I nT n2 m₁ m₂ hC) h.hT (bsl hC h)
  cC_B := CircC.rcon_cC_B (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR nT (fun _ => n2)
    (fun _ => n2 + m₁ + m₂) (aD2 I n2 m₁ m₂) (cC_eq I nT n2 m₁ m₂ hC) (fun _ => rfl) (clay hC)
  cC_perm := CircC.rcon_cC_perm (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR nT (fun _ => n2)
    (fun _ => n2 + m₁ + m₂) (aD2 I n2 m₁ m₂) (cC_eq I nT n2 m₁ m₂ hC) (fun _ => rfl) (clay hC)
theorem cA_addr (c : ℕ) : ∀ g ∈ (mkI I nT n2 m₁ m₂ hC).toR.cA c, ∀ i, I.zb ≤ g.addr i := by
  intro g hg i
  rcases List.mem_append.1 hg with hg | hg
  · rcases CircAS.addr_cA2s _ _ _ _ _ _ _ _ g hg i with h1 | ⟨b, hb, h1⟩
    · unfold aD2 at h1; omega
    · have := (vAI_bound I nT n2 m₁ m₂ c b hb).1; omega
  · rcases CircA1.addr_cA1c _ _ _ _ g hg i with h1 | h1 | ⟨b, hb, h1⟩
    · unfold aW1 aD2 at h1; omega
    · unfold aD1 aW1 aD2 at h1; omega
    · have := vAI_bound I nT n2 m₁ m₂ c b hb; omega
theorem cB_addr (h : RHy I nT n2 m₁ m₂) (c : ℕ) :
    ∀ g ∈ (mkI I nT n2 m₁ m₂ hC).toR.cB c, ∀ i, aD1 I n2 m₁ m₂ ≤ g.addr i := by
  rw [cB_eq]
  intro g hg i
  have hL := bsl hC h c
  have hcb : ∀ i, aQb I nT n2 m₁ m₂ + qS I nT (n2 + m₁ + m₂) ≤ (mkI I nT n2 m₁ m₂ hC).toA.cbase i :=
    cbase_ge I nT n2 m₁ m₂ hC
  have hW : aWb I n2 m₁ m₂ = aD1 I n2 m₁ m₂ + 3 * nV I (n2 + m₁ + m₂) := rfl
  have hQ : aQb I nT n2 m₁ m₂ = aWb I n2 m₁ m₂ + 3 * nBA I nT (n2 + m₁ + m₂) := rfl
  rcases CircBS.addr_cBs _ _ _ _ _ _ _ _ _ _ _ _ hL.hS hL.hnT hL.hrz hL.hTs g hg i with ⟨j, h1, -⟩ | h1 | h1 | h1
  · revert h1
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [CircBS.blk_zero]; intro h1; exact h1
    · simp only [CircBS.blk_succ]; intro h1
      have hle : aD1 I n2 m₁ m₂ ≤ aQb I nT n2 m₁ m₂ + qS I nT (n2 + m₁ + m₂) := by omega
      exact hle.trans ((hcb _).trans h1)
  · omega
  · omega
  · have := hcb ((mkI I nT n2 m₁ m₂ hC).toR.tj c); omega
theorem cC_addr (c : ℕ) : ∀ g ∈ (mkI I nT n2 m₁ m₂ hC).toR.cC c, ∀ i, I.zb ≤ g.addr i := by
  rw [cC_eq]
  intro g hg i
  have hq := cbase_ge I nT n2 m₁ m₂ hC ((mkI I nT n2 m₁ m₂ hC).toR.tj c)
  have e : (mkI I nT n2 m₁ m₂ hC).toR.src = I.zb + I.nX := rfl
  rw [e] at hg
  rcases CircC.addr_cCc _ _ _ _ _ _ _ g hg i with h1 | h1 | h1
  · omega
  · unfold aD2 at h1; omega
  · unfold aQb aWb aD1 aW1 aD2 at hq; omega
theorem cok_ofK {cc : PerfORAM.EmbedR.Circ w} (hk : CircBS.OkC cc) (hw : 18 < 2 ^ w)
    (hc : cc.cost < 2 ^ w * 2 ^ w) : COk cc :=
  ⟨lt_of_le_of_lt (CkPos.length_le_cost _ hk.2.2) hc, fun g hg => (hk.1 g hg).trans (by norm_num),
    hk.2.1, fun g hg => by have := hk.1 g hg; omega⟩
theorem cok_of {cc : PerfORAM.EmbedR.Circ w} (hd : cc.Deterministic) (ha : cc.MaxArity 8)
    (hp : CkPos.PosAr cc) (hw : 18 < 2 ^ w) (hc : cc.cost < 2 ^ w * 2 ^ w) : COk cc :=
  ⟨lt_of_le_of_lt (CkPos.length_le_cost _ hp) hc, fun g hg => (ha g hg).trans (by norm_num),
    fun g hg => by rw [hd g hg]; exact Nat.one_le_two_pow, fun g hg => by have := ha g hg; omega⟩
theorem sortCost_mono {a b : ℕ} (h : a ≤ b) :
    12 * a + 10 ^ 65 * 3 * a * Nat.clog 2 a ≤ 12 * b + 10 ^ 65 * 3 * b * Nat.clog 2 b := by
  have h1 := Nat.clog_mono_right 2 h
  have h2 : 10 ^ 65 * 3 * a * Nat.clog 2 a ≤ 10 ^ 65 * 3 * b * Nat.clog 2 b :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h1
  omega
variable (I nT n2 m₁ m₂) in
def fA : ℕ :=
  (27 * (nV I (n2 + m₁ + m₂) + n2) +
    2 * (10 ^ 65 * 3 * (nV I (n2 + m₁ + m₂) + n2) * Nat.clog 2 (nV I (n2 + m₁ + m₂) + n2))) +
    (12 * nV I (n2 + m₁ + m₂) + 10 ^ 65 * 3 * nV I (n2 + m₁ + m₂) * Nat.clog 2 (nV I (n2 + m₁ + m₂)) +
      21 * nV I (n2 + m₁ + m₂))
variable (I nT n2 m₁ m₂) in
def fB : ℕ := 4 * qS I nT (n2 + m₁ + m₂) + 15 * nBA I nT (n2 + m₁ + m₂) + 2 * ∑ i ∈ Finset.range I.K, I.cSp i +
  12 * ∑ i ∈ Finset.range I.K, nT i + 3 * nV I (n2 + m₁ + m₂)
variable (I nT n2 m₁ m₂) in
def fC : ℕ := 9 * (n2 + m₁ + m₂) + 10 ^ 65 * 3 * (n2 + m₁ + m₂) * Nat.clog 2 (n2 + m₁ + m₂) + 6 * (n2 + m₁ + m₂)
variable (I nT n2 m₁ m₂) in
theorem cA_props (c : ℕ) : ((mkI I nT n2 m₁ m₂ hC).toR.cA c).Deterministic ∧
    ((mkI I nT n2 m₁ m₂ hC).toR.cA c).MaxArity 8 ∧ CkPos.PosAr ((mkI I nT n2 m₁ m₂ hC).toR.cA c) ∧
    ((mkI I nT n2 m₁ m₂ hC).toR.cA c).cost ≤ fA I n2 m₁ m₂ := by
  refine ⟨OptCompactLib.det_append (CircAS.det_cA2s _ _ _ _ _ _ _ _) (CircA1.det_cA1c _ _ _ _),
    OptCompactLib.arity_append (CircAS.arity_cA2s _ _ _ _ _ _ _ _) (CircA1.arity_cA1c _ _ _ _),
    CkPos.pos_append (CircAS.pos_cA2s _ _ _ _ _ _ _ _) (CircA1.pos_cA1c _ _ _ _), ?_⟩
  show OblivCircuit.Circuit.cost (_ ++ _) ≤ _
  rw [OptCompactLib.cost_append]
  have h1 := CircAS.cost_cA2s (w := w) (vAI I nT n2 m₁ m₂ c) (CircA1.vAdL I.lv 0 (cD I c)).length (aD2 I n2 m₁ m₂) n2
    (qQ I n2 m₁ m₂) (tT I) (kpS (mkZ I nT n2 m₁ m₂).toR c) stampE
  have h2 := CircA1.cost_cA1c (w := w) (vAI I nT n2 m₁ m₂ c) (aW1 I n2 m₁ m₂) (aD1 I n2 m₁ m₂)
    (drpS (mkZ I nT n2 m₁ m₂).toR c)
  have hn := n1_le I nT n2 m₁ m₂ c
  unfold n1 at hn
  have hle : (vAI I nT n2 m₁ m₂ c).length + n2 ≤ nV I (n2 + m₁ + m₂) + n2 := by omega
  have h3 : 10 ^ 65 * 3 * ((vAI I nT n2 m₁ m₂ c).length + n2) * Nat.clog 2 ((vAI I nT n2 m₁ m₂ c).length + n2) ≤
      10 ^ 65 * 3 * (nV I (n2 + m₁ + m₂) + n2) * Nat.clog 2 (nV I (n2 + m₁ + m₂) + n2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hle) (Nat.clog_mono_right 2 hle)
  have h4 := sortCost_mono (show (vAI I nT n2 m₁ m₂ c).length ≤ nV I (n2 + m₁ + m₂) by omega)
  unfold fA; omega
variable (I nT n2 m₁ m₂) in
theorem cB_props (h : RHy I nT n2 m₁ m₂) (c : ℕ) : CircBS.OkC ((mkI I nT n2 m₁ m₂ hC).toR.cB c) ∧
    ((mkI I nT n2 m₁ m₂ hC).toR.cB c).cost ≤ fB I nT n2 m₁ m₂ := by
  rw [cB_eq]
  have hL := bsl hC h c
  obtain ⟨hok, hc⟩ := CircBS.cBs_props hC.orp hC.multi hC.cmp hC.rd _ _ _ _ _ _ _ _ hL.hS hL.hnT
  refine ⟨hok, hc.trans ?_⟩
  have ht := tj_lt hC h c
  have h1 : (mkI I nT n2 m₁ m₂ hC).toA.cSp ((mkI I nT n2 m₁ m₂ hC).toR.tj c) ≤ ∑ i ∈ Finset.range I.K, I.cSp i :=
    Finset.single_le_sum (f := I.cSp) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 ht)
  have h2 : nT ((mkI I nT n2 m₁ m₂ hC).toR.tj c) ≤ ∑ i ∈ Finset.range I.K, nT i :=
    Finset.single_le_sum (f := nT) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 ht)
  have hz := sz_le hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) c
  have hq := bq_le hC h c
  have hr : ∑ i, CircBS.blk (3 * nV I (n2 + m₁ + m₂)) I.cSp (xsI I nT n2 m₁ m₂ hC c) i ≤
      3 * nV I (n2 + m₁ + m₂) + ∑ i ∈ Finset.range I.K, I.cSp i := by
    rw [CircBS.sum_blk]; have := xs_sum hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) I.cSp c; omega
  unfold CircBS.costS fB
  unfold CircBS.Bq at hq ⊢
  simp only [xsI] at hr hz hq ⊢
  omega
variable (I nT n2 m₁ m₂) in
theorem cC_props (c : ℕ) : ((mkI I nT n2 m₁ m₂ hC).toR.cC c).Deterministic ∧
    ((mkI I nT n2 m₁ m₂ hC).toR.cC c).MaxArity 8 ∧ CkPos.PosAr ((mkI I nT n2 m₁ m₂ hC).toR.cC c) ∧
    ((mkI I nT n2 m₁ m₂ hC).toR.cC c).cost ≤ fC n2 m₁ m₂ := by
  rw [cC_eq]
  exact ⟨CircC.det_cCc _ _ _ _ _ _ _, CircC.arity_cCc _ _ _ _ _ _ _, CircC.pos_cCc _ _ _ _ _ _ _,
    CircC.cost_cCc _ _ _ _ _ _ _⟩
theorem cok_all (h : RHy I nT n2 m₁ m₂) (hw : 18 < 2 ^ w) (hA : fA I n2 m₁ m₂ < 2 ^ w * 2 ^ w)
    (hB : fB I nT n2 m₁ m₂ < 2 ^ w * 2 ^ w) (hCc : fC n2 m₁ m₂ < 2 ^ w * 2 ^ w) (c : ℕ) :
    COk ((mkI I nT n2 m₁ m₂ hC).cA c) ∧ COk ((mkI I nT n2 m₁ m₂ hC).cB c) ∧
      COk ((mkI I nT n2 m₁ m₂ hC).cC c) := by
  show COk ((mkI I nT n2 m₁ m₂ hC).toR.cA c) ∧ COk ((mkI I nT n2 m₁ m₂ hC).toR.cB c) ∧
    COk ((mkI I nT n2 m₁ m₂ hC).toR.cC c)
  obtain ⟨a1, a2, a3, a4⟩ := cA_props I nT n2 m₁ m₂ hC c
  obtain ⟨b1, b4⟩ := cB_props I nT n2 m₁ m₂ hC h c
  obtain ⟨c1, c2, c3, c4⟩ := cC_props I nT n2 m₁ m₂ hC c
  exact ⟨cok_of a1 a2 a3 hw (by omega), cok_ofK b1 hw (by omega), cok_of c1 c2 c3 hw (by omega)⟩
end mk
end Headline.RInst
end
section
set_option autoImplicit false
namespace Headline.HInst
open OblivRAM OblivRAMLib Headline.Dict Headline.Inst Headline.RInst
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
  (CP CX CB cCL cCE cCB : ℕ → ℕ)
include h in
theorem K_le_N : 8 * KK N lam ≤ 2 ^ w := by
  have h1 := two_mul_le_pow (LL N - 1)
  have h2 := N_gt h; have h3 := L_ge h; have := h.hNw
  have : KK N lam ≤ LL N := by unfold KK; omega
  omega
end inst
end Headline.HInst
end
section
set_option autoImplicit false
namespace Headline.HBud
open OblivRAM OblivRAMLib Headline.Dict Headline.Inst Headline.RInst Headline.HInst Headline.Rebuild Headline.GRun Headline.HSched
section len
variable {w : ℕ}
theorem length_probes (base len : ℕ) : ∀ b, (probes (w := w) base len b).length = b
  | 0 => rfl
  | b + 1 => by simp [probes, length_probes base len b]
theorem length_srch (base len nb : ℕ) : (srch (w := w) base len nb).length = nb + 4 := by
  simp [srch, fetch, length_probes]
theorem length_lookL : ∀ (n i c : ℕ), (lookL (w := w) n i c).length = lkc n i + n
  | 0, _, _ => rfl
  | n + 1, i, c => by
    simp only [lookL, List.length_append, length_srch, length_lookL n (i + 1) (c / 2), lkc]; ring
theorem length_lookupP (lv c bB nB nbB : ℕ) :
    (lookupP (w := w) lv c bB nB nbB).length = lkc lv 0 + lv + nbB + 5 := by
  simp only [lookupP, List.length_cons, List.length_append, length_lookL, length_srch]; ring
theorem length_mSteps (a la b lb d : ℕ) : ∀ t, (mSteps (w := w) a la b lb d t).length = 7 * t
  | 0 => rfl
  | t + 1 => by simp only [mSteps, List.length_append, length_mSteps a la b lb d t, mStep]; simp; ring
theorem length_mergeP (a la b lb d : ℕ) : (mergeP (w := w) a la b lb d).length = 7 + 7 * (la + lb) := by
  simp only [mergeP, List.length_append, length_mSteps, mInit]; simp
theorem length_insP : ∀ (n i c : ℕ), (insP (w := w) n i c).length + 14 * 2 ^ i ≤ 7 * n + 14 * 2 ^ (i + n)
  | 0, i, c => by simp [insP]
  | n + 1, i, c => by
    have ih := length_insP n (i + 1) (c / 2)
    have e : 2 ^ (i + 1 + n) = 2 ^ (i + (n + 1)) := by ring_nf
    have hp : 2 ^ i ≤ 2 ^ (i + n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ (i + (n + 1)) = 2 * 2 ^ (i + n) := by rw [← Nat.add_assoc, pow_succ]; ring
    have e3 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
    simp only [insP]
    split_ifs
    · rw [List.length_append, length_mergeP]; rw [e] at ih; omega
    · rw [copyP, length_mergeP]; omega
theorem length_insertP (lv c : ℕ) : (insertP (w := w) lv c).length ≤ 3 + 7 * lv + 14 * 2 ^ lv := by
  have := length_insP (w := w) lv 0 c
  simp only [insertP, List.length_append, Nat.zero_add] at *
  simp; omega
end len
section bud
variable (w N lam : ℕ)
theorem budP_lt (c : ℕ) : budP w N lam c < 2 ^ w * 2 ^ w := by
  have : 0 < 2 ^ w * 2 ^ w := Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w)
  exact lt_of_le_of_lt (min_le_left _ _) (by omega)
theorem cCB_ge (i : ℕ) :
    (2 ^ 1140 * (nTv N lam i : ℝ) * (1 + (Nat.clog 2 (nTv N lam i) : ℝ) / (ell lam : ℝ) ^ 2)) ≤
      (cCBv N lam i : ℝ) := Nat.le_ceil _
theorem cCB_le (i : ℕ) (hl : 1 ≤ ell lam) :
    cCBv N lam i ≤ 2 ^ 1140 * nTv N lam i * (1 + Nat.clog 2 (nTv N lam i)) + 1 := by
  unfold cCBv
  have h1 : (1 : ℝ) ≤ (ell lam : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (ell lam : ℝ) := by exact_mod_cast hl
    nlinarith
  have h2 : (Nat.clog 2 (nTv N lam i) : ℝ) / (ell lam : ℝ) ^ 2 ≤ (Nat.clog 2 (nTv N lam i) : ℝ) :=
    div_le_self (Nat.cast_nonneg _) h1
  have h3 : (2 ^ 1140 * (nTv N lam i : ℝ) * (1 + (Nat.clog 2 (nTv N lam i) : ℝ) / (ell lam : ℝ) ^ 2)) ≤
      ((2 ^ 1140 * nTv N lam i * (1 + Nat.clog 2 (nTv N lam i)) : ℕ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 := Nat.ceil_le.2 h3
  omega
end bud
section num
variable {w N lam : ℕ} (h : Hard w N lam)
include h
theorem w_big : 2 ^ 1200 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by have := w_ge h; omega)
omit h in
theorem clog_le_w {n : ℕ} (hn : n ≤ 2 ^ w) : Nat.clog 2 n ≤ w := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]; exact hn
omit h in
theorem nT_leN (i : ℕ) : nTv N lam i ≤ N := min_le_right _ _
theorem ell_pos : 1 ≤ ell lam := by
  unfold ell
  have := h.hlam
  have : Nat.log 2 (2 ^ 16) ≤ Nat.log 2 lam := Nat.log_mono_right this
  rw [Nat.log_pow (by norm_num)] at this; omega
theorem w_small : 2 ^ 1200 * (w + 2) ≤ 2 ^ w := by
  have hw := w_ge h
  have h1 : w + 2 ≤ 2 ^ (w - 1200) := by
    have h2 : 2 * (w - 1200) ≤ 2 ^ (w - 1200) := two_mul_le_pow _
    omega
  have e : 2 ^ w = 2 ^ 1200 * 2 ^ (w - 1200) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [e]; exact Nat.mul_le_mul_left _ h1
theorem cCB_lt (i : ℕ) : cCBv N lam i < 2 ^ w * 2 ^ w := by
  have h1 := cCB_le N lam i (ell_pos h)
  have hn := nT_leN (N := N) (lam := lam) i
  have hN := h.hNw
  have hc : Nat.clog 2 (nTv N lam i) ≤ w := clog_le_w (by omega)
  have hs := w_small h
  have : 2 ^ 1140 * nTv N lam i * (1 + Nat.clog 2 (nTv N lam i)) + 1 < 2 ^ w * 2 ^ w := by
    have e : 2 ^ 1140 * nTv N lam i * (1 + Nat.clog 2 (nTv N lam i)) =
        nTv N lam i * (2 ^ 1140 * (1 + Nat.clog 2 (nTv N lam i))) := by ring
    have h2 : 2 ^ 1140 * (1 + Nat.clog 2 (nTv N lam i)) ≤ 2 ^ 1200 * (w + 2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (by omega)
    have h3 : nTv N lam i * (2 ^ 1140 * (1 + Nat.clog 2 (nTv N lam i))) ≤ (2 ^ w / 32) * 2 ^ w :=
      Nat.mul_le_mul (by omega) (h2.trans hs)
    have h4 : (2 ^ w / 32) * 2 ^ w + 1 < 2 ^ w * 2 ^ w := by
      have hp : 2 ^ 1200 ≤ 2 ^ w := w_big h
      generalize 2 ^ w = X at hp ⊢
      have h5 : 32 ≤ X := le_trans (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 5 ≤ 1200 by norm_num)) hp
      have : X / 32 + 1 ≤ X := by omega
      have h6 := Nat.mul_le_mul_right X this
      rw [Nat.add_mul, Nat.one_mul] at h6
      omega
    omega
  omega
theorem cCL_lt (i : ℕ) : cCLv i < 2 ^ w * 2 ^ w := by
  have := w_big h
  have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  unfold cCLv
  have : 2 ^ 1140 ≤ 2 ^ 1200 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have : 2 ≤ 2 ^ w := Nat.le_self_pow (by have := w_ge h; omega) 2
  generalize 2 ^ 1140 = a at *
  generalize 2 ^ 1200 = b at *
  generalize 2 ^ w = X at *
  nlinarith
end num
section circ
variable {w N lam : ℕ} (h : Hard w N lam)
include h
theorem sortC_le {n : ℕ} (hn : n ≤ 2 ^ w) :
    45 * n + 10 ^ 65 * 3 * n * Nat.clog 2 n ≤ n * 2 ^ w := by
  have hc := clog_le_w (w := w) hn
  have hs := w_small h
  have h1 : 10 ^ 65 * 3 ≤ 2 ^ 1200 := by
    calc 10 ^ 65 * 3 ≤ 2 ^ 220 := by norm_num
      _ ≤ 2 ^ 1200 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h45 : 45 ≤ 2 ^ 1200 := le_trans (by norm_num) h1
  generalize 2 ^ 1200 = B at *
  generalize 2 ^ w = X at *
  generalize Nat.clog 2 n = k at *
  have : 10 ^ 65 * 3 * n * k ≤ B * n * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  have : B * n * k ≤ B * n * w := Nat.mul_le_mul_left _ hc
  have : 45 * n ≤ B * n := Nat.mul_le_mul_right _ h45
  have e : n * (B * (w + 2)) = B * n * w + 2 * (B * n) := by ring
  have : 45 * n + B * n * k ≤ n * (B * (w + 2)) := by omega
  have : n * (B * (w + 2)) ≤ n * X := Nat.mul_le_mul_left _ hs
  omega
end circ
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
include h
theorem nV_le : nV (bI hX hC h) (EE N lam) ≤ 2 * 2 ^ (LL N - 1) := by
  have h1 := pl0_lt h; have h2 := E_small h
  show 2 ^ (l0 lam + 1) + EE N lam ≤ _
  rw [pow_succ]; omega
theorem nBA_le : nBA (bI hX hC h) (nTv N lam) (EE N lam) ≤ 5 * N := by
  have h1 := nV_le hX hC h; have h2 := sum_nT h; have h3 := N_gt h
  show nV (bI hX hC h) (EE N lam) + ∑ i ∈ Finset.range (KK N lam), nTv N lam i ≤ _
  omega
theorem n2_le : n2v N lam + mS lam + mS lam ≤ 2 ^ (LL N - 1) := by
  have := E_small h; unfold EE at this; omega
theorem fA_lt : fA (bI hX hC h) (n2v N lam) (mS lam) (mS lam) < 2 ^ w * 2 ^ w := by
  have h1 := nV_le hX hC h; have h2 := n2_le h; have h3 := N_gt h; have h4 := h.hNw
  have hv : nV (bI hX hC h) (n2v N lam + mS lam + mS lam) ≤ 2 ^ w := by
    show nV (bI hX hC h) (EE N lam) ≤ _; omega
  have he : nV (bI hX hC h) (n2v N lam + mS lam + mS lam) + n2v N lam ≤ 2 ^ w := by
    show nV (bI hX hC h) (EE N lam) + _ ≤ _; omega
  have s1 := sortC_le h hv
  have s2 := sortC_le h he
  have hsum : 2 * (nV (bI hX hC h) (n2v N lam + mS lam + mS lam) + n2v N lam) +
      nV (bI hX hC h) (n2v N lam + mS lam + mS lam) < 2 ^ w := by
    show 2 * (nV (bI hX hC h) (EE N lam) + _) + nV (bI hX hC h) (EE N lam) < _; omega
  unfold fA
  generalize nV (bI hX hC h) (n2v N lam + mS lam + mS lam) = v at *
  generalize v + n2v N lam = e at *
  generalize 2 ^ w = X at *
  have : (2 * e + v) * X < X * X := Nat.mul_lt_mul_of_pos_right hsum (by omega)
  nlinarith
theorem fC_lt : fC (n2v N lam) (mS lam) (mS lam) < 2 ^ w * 2 ^ w := by
  have h2 := n2_le h; have h3 := N_gt h; have h4 := h.hNw
  have he : n2v N lam + mS lam + mS lam ≤ 2 ^ w := by omega
  have s := sortC_le h he
  have hl : n2v N lam + mS lam + mS lam < 2 ^ w := by omega
  unfold fC
  generalize n2v N lam + mS lam + mS lam = e at *
  generalize 2 ^ w = X at *
  have : e * X < X * X := Nat.mul_lt_mul_of_pos_right hl (by omega)
  nlinarith
theorem sum_cSp : ∑ i ∈ Finset.range (KK N lam), cSpv N lam i ≤ 2 ^ 1142 * N := by
  have h1 := sum_nT h
  have h2 := E_small h; have h3 := N_gt h
  have e : ∑ i ∈ Finset.range (KK N lam), cSpv N lam i =
      (2 ^ 1140 + 3) * ∑ i ∈ Finset.range (KK N lam), nTv N lam i + KK N lam * (3 * (mS lam + mS lam)) := by
    unfold cSpv; rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
      Finset.card_range, smul_eq_mul, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro i _; ring
  have hK : KK N lam * (3 * (mS lam + mS lam)) ≤ EE N lam * 3 := by
    unfold EE n2v; nlinarith
  rw [e]
  have h5 : (2 ^ 1140 + 3) * ∑ i ∈ Finset.range (KK N lam), nTv N lam i ≤ (2 ^ 1140 + 3) * (3 * N) :=
    Nat.mul_le_mul_left _ h1
  have h6 : (2 ^ 1140 + 3) * (3 * N) + 3 * N ≤ 2 ^ 1142 * N := by
    have e4 : 2 ^ 1142 = 2 ^ 1140 * 4 := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    have hq : 12 ≤ 2 ^ 1140 := le_trans (by norm_num) (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 4 ≤ 1140 by norm_num))
    rw [e4]
    generalize 2 ^ 1140 = q at *
    have h7 := Nat.mul_le_mul_right N hq
    have e5 : (q + 3) * (3 * N) + 3 * N = 3 * (q * N) + 12 * N := by ring
    have e6 : q * 4 * N = 4 * (q * N) := by ring
    omega
  omega
omit hX hC in
theorem K_le_w : KK N lam ≤ w := by
  have := h.hNw
  have hL : LL N ≤ w := by unfold LL; exact clog_le_w (by omega)
  unfold KK; omega
omit hX hC in
theorem sumW_le : ∑ i ∈ Finset.range (KK N lam), (KK N lam - i) * nTv N lam i ≤ w * (3 * N) := by
  calc ∑ i ∈ Finset.range (KK N lam), (KK N lam - i) * nTv N lam i
      ≤ ∑ i ∈ Finset.range (KK N lam), w * nTv N lam i :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by have := K_le_w h; omega)
    _ = w * ∑ i ∈ Finset.range (KK N lam), nTv N lam i := by rw [Finset.mul_sum]
    _ ≤ w * (3 * N) := Nat.mul_le_mul_left _ (sum_nT h)
theorem qS_le : qS (bI hX hC h) (nTv N lam) (n2v N lam + mS lam + mS lam) ≤ 2 ^ 1008 * (N * (w + 2)) := by
  have h1 := nBA_le hX hC h; have hv0 := nV_le hX hC h; have h3 := N_gt h; have h4 := h.hNw
  have hK := K_le_w h; have hW := sumW_le h
  have hv : nV (bI hX hC h) (n2v N lam + mS lam + mS lam) ≤ 2 * N := by
    show nV (bI hX hC h) (EE N lam) ≤ _; omega
  have hcl : Nat.clog 2 (nV (bI hX hC h) (n2v N lam + mS lam + mS lam)) ≤ w := clog_le_w (by omega)
  have hA : nBA (bI hX hC h) (nTv N lam) (n2v N lam + mS lam + mS lam) ≤ 5 * N := h1
  unfold qS
  have eK : (bI hX hC h).K = KK N lam := rfl
  rw [eK]
  generalize nV (bI hX hC h) (n2v N lam + mS lam + mS lam) = v at *
  generalize nBA (bI hX hC h) (nTv N lam) (n2v N lam + mS lam + mS lam) = A at *
  generalize Nat.clog 2 v = l at *
  generalize ∑ i ∈ Finset.range (KK N lam), (KK N lam - i) * nTv N lam i = S at *
  generalize KK N lam = K at *
  have t1 : v * (l + 1) ≤ 2 * N * (w + 1) := Nat.mul_le_mul hv (by omega)
  have t2 : (K + 1) * v ≤ (w + 1) * (2 * N) := Nat.mul_le_mul (by omega) hv
  have e1 : 2 ^ 1003 * 3 * v * (l + 1) = 2 ^ 1003 * 3 * (v * (l + 1)) := by ring
  have e8 : (2 : ℕ) ^ 1008 = 2 ^ 1003 * 32 := by rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]
  have e2 : (2 : ℕ) ^ 1003 = 2 ^ 1000 * 8 := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
  have e3 : (2 : ℕ) ^ 1002 = 2 ^ 1000 * 4 := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
  rw [e1, e8, e3, e2]
  generalize (2 : ℕ) ^ 1000 = q at *
  have u1 := Nat.mul_le_mul_left (q * 8 * 3) t1
  have u2 := Nat.mul_le_mul_left (q * 8 * 3) (Nat.add_le_add t2 hW)
  have u3 := Nat.mul_le_mul_left (q * 3) hA
  have u4 := Nat.mul_le_mul_left (q * 4 * 3) hA
  have kq : q * N * (168 * w + 171) ≤ q * N * (256 * w + 512) := Nat.mul_le_mul_left _ (by omega)
  have key : q * 8 * 3 * (2 * N * (w + 1)) + q * 8 * 3 * ((w + 1) * (2 * N) + w * (3 * N)) + q * 3 * (5 * N) +
      q * 4 * 3 * (5 * N) ≤ q * 8 * 32 * (N * (w + 2)) := by
    have : q * 8 * 3 * (2 * N * (w + 1)) + q * 8 * 3 * ((w + 1) * (2 * N) + w * (3 * N)) + q * 3 * (5 * N) +
      q * 4 * 3 * (5 * N) = q * N * (168 * w + 171) := by ring
    have : q * 8 * 32 * (N * (w + 2)) = q * N * (256 * w + 512) := by ring
    omega
  omega
theorem fB_lt : fB (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) < 2 ^ w * 2 ^ w := by
  have h1 := nBA_le hX hC h; have h2 := sum_cSp h; have h3 := sum_nT h; have h4 := h.hNw
  have hq := qS_le hX hC h; have hws := w_small h; have hv0 := nV_le hX hC h; have h5 := N_gt h
  have hv : nV (bI hX hC h) (n2v N lam + mS lam + mS lam) ≤ 2 * N := by
    show nV (bI hX hC h) (EE N lam) ≤ _; omega
  unfold fB
  show 4 * qS (bI hX hC h) (nTv N lam) (n2v N lam + mS lam + mS lam) +
    15 * nBA (bI hX hC h) (nTv N lam) (EE N lam) + 2 * ∑ i ∈ Finset.range (KK N lam), cSpv N lam i +
    12 * ∑ i ∈ Finset.range (KK N lam), nTv N lam i + 3 * nV (bI hX hC h) (n2v N lam + mS lam + mS lam) < _
  have e1 : (2 : ℕ) ^ 1200 = 2 ^ 1008 * 2 ^ 192 := by rw [← pow_add]
  have e2 : (2 : ℕ) ^ 1142 ≤ 2 ^ 1008 * 2 ^ 192 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have e3 : (100 : ℕ) ≤ 2 ^ 192 := le_trans (by norm_num : (100 : ℕ) ≤ 2 ^ 7) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  generalize qS (bI hX hC h) (nTv N lam) (n2v N lam + mS lam + mS lam) = Qs at *
  generalize nBA (bI hX hC h) (nTv N lam) (EE N lam) = A at *
  generalize ∑ i ∈ Finset.range (KK N lam), cSpv N lam i = S at *
  generalize ∑ i ∈ Finset.range (KK N lam), nTv N lam i = T at *
  generalize nV (bI hX hC h) (n2v N lam + mS lam + mS lam) = v at *
  rw [e1] at hws
  have ha : 1 ≤ (2 : ℕ) ^ 1008 := Nat.one_le_two_pow
  have hw2 := w_ge h
  generalize (2 : ℕ) ^ 1142 = d at *
  generalize (2 : ℕ) ^ 1008 = a at *
  generalize (2 : ℕ) ^ 192 = b at *
  generalize 2 ^ w = X at *
  have hN1 : 1 ≤ N := h.hN
  have f1 : Qs ≤ a * N * w + 2 * (a * N) := by
    have : a * (N * (w + 2)) = a * N * w + 2 * (a * N) := by ring
    omega
  have f2 : S ≤ a * b * N := le_trans h2 (Nat.mul_le_mul_right _ e2)
  have f3 : 100 * (a * N * w) ≤ a * b * N * w := by
    have := Nat.mul_le_mul_left (a * N * w) e3
    have e : a * b * N * w = a * N * w * b := by ring
    rw [e]; rw [Nat.mul_comm] at this; exact this
  have f4 : N ≤ a * N := Nat.le_mul_of_pos_left _ ha
  have f5 : 2 * (a * N) ≤ a * N * w := by
    have := Nat.mul_le_mul_left (a * N) (show 2 ≤ w by omega); rw [Nat.mul_comm] at this; exact this
  have k2 : 4 * Qs + 15 * A + 2 * S + 12 * T + 3 * v ≤ a * b * (N * (w + 2)) := by
    have e : a * b * (N * (w + 2)) = a * b * N * w + 2 * (a * b * N) := by ring
    omega
  have k3 : a * b * (N * (w + 2)) = a * b * (w + 2) * N := by ring
  have k4 : a * b * (w + 2) * N ≤ X * N := Nat.mul_le_mul_right _ hws
  have k5 : X * N < X * X := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega
end inst
section hyp
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
include h
theorem w990 : 990 < 2 ^ w := lt_of_lt_of_le (by norm_num) (le_trans
  (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 10 ≤ 1200 by norm_num)) (w_big h))
theorem l0_small : l0 lam + 1 ≤ 2 ^ 20 := by
  have := h.hx; unfold l0 xx ell at *; omega
theorem E_lt : EE N lam < 2 ^ w := by
  have h1 := E_small h; have h2 := N_gt h; have h3 := h.hNw; omega
theorem nbB_le : nbBv N lam ≤ w := by
  have h1 := E_lt h
  have : Nat.log 2 (EE N lam) < w := Nat.log_lt_of_lt_pow (by have := E_pos (N := N) (lam := lam); omega) h1
  unfold nbBv; omega
theorem lv_pow : 2 * 2 ^ (l0 lam + 1) ≤ 2 ^ w / 8 := by
  have h1 := pl0_lt h; have h2 := N_gt h; have h3 := h.hNw
  rw [pow_succ]; omega
theorem lenL_lt (c bB nB : ℕ) :
    (lookupP (w := w) (l0 lam + 1) c bB nB (nbBv N lam)).length < 2 ^ w := by
  rw [length_lookupP]
  have h1 := lkc_le (l0 lam + 1) 0
  have h2 := l0_small h
  have h3 := nbB_le h
  have h4 : (l0 lam + 1) * (0 + (l0 lam + 1) + 4) ≤ 2 ^ 20 * (2 ^ 20 + 4) :=
    Nat.mul_le_mul h2 (by omega)
  have h5 := w_small h
  have h6 : 2 ^ 20 * (2 ^ 20 + 4) + 2 ^ 20 + 5 ≤ 2 ^ 1200 :=
    le_trans (by norm_num : 2 ^ 20 * (2 ^ 20 + 4) + 2 ^ 20 + 5 ≤ 2 ^ 41) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  generalize 2 ^ 1200 = B at *
  generalize 2 ^ w = X at *
  nlinarith
theorem lenI_lt (c : ℕ) : (insertP (w := w) (l0 lam + 1) c).length < 2 ^ w := by
  have h1 := length_insertP (w := w) (l0 lam + 1) c
  have h2 := l0_small h
  have h3 := lv_pow h
  have h4 := w_big h
  have h5 : 2 ^ 30 ≤ 2 ^ 1200 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  generalize 2 ^ (l0 lam + 1) = a at *
  generalize 2 ^ 1200 = B at *
  generalize 2 ^ w = X at *
  omega
theorem ahyp_all (c : ℕ) (hc : c + 1 < 2 ^ w * 2 ^ w) : AHyp (hJ hX hC h).toA c := by
  have hK := K_le_N h
  have hp := Nat.two_pow_pos w
  refine IPar.ahyp (hJ hX hC h) c (w990 h) (by show KK N lam < 2 ^ w; omega)
    (fun j _ => cCL_lt h j) hc (budP_lt w N lam c) ?_ ?_ ?_ ?_
  · show 2 ^ (l0 lam + 1) ≤ 2 ^ w - 1
    have := lv_pow h; omega
  · intro _; show EE N lam ≤ 2 ^ w - 1; have := E_lt h; omega
  · exact lenL_lt h _ _ _
  · exact lenI_lt h _
theorem rhyp_all (c : ℕ) : RHyp (hJ hX hC h).toA (hJ hX hC h).toR c := by
  have hK := K_le_N h
  have hp := Nat.two_pow_pos w
  have hok := cok_all (I := bI hX hC h) (nT := nTv N lam) (n2 := n2v N lam) (m₁ := mS lam) (m₂ := mS lam) hC
    (rhy hX hC h (budP w N lam) (budP w N lam) (budP w N lam) cCLv (cCBv N lam) (cCBv N lam))
    (lt_of_lt_of_le (by norm_num) (w990 h).le) (fA_lt hX hC h) (fB_lt hX hC h) (fC_lt h) c
  refine IPar.rhyp (hJ hX hC h) c (w990 h) (by show KK N lam < 2 ^ w; omega) (K_pos h) (NP_lt h)
    (budP_lt w N lam c) (fun j _ => cCB_lt h j) (fun j _ => cCB_lt h j) ?_ (budP_lt w N lam c)
    hok.1 hok.2.1 hok.2.2
  show 3 * EE N lam + 1 < 2 ^ w
  have h1 := E_small h; have h2 := N_gt h; have h3 := h.hNw; omega
end hyp
section cap
theorem card_due_le (P0 c : ℕ) (hP : 0 < P0) :
    ((Finset.range (c + 1)).filter fun c' => due P0 c' = true).card ≤ c / P0 := by
  calc ((Finset.range (c + 1)).filter fun c' => due P0 c' = true).card
      ≤ (Finset.Icc 1 (c / P0)).card := by
        refine Finset.card_le_card_of_injOn (fun c' => c' / P0) ?_ ?_
        · intro c' hc'
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, due, decide_eq_true_eq] at hc'
          simp only [Finset.coe_Icc, Set.mem_Icc]
          obtain ⟨h1, h2, h3⟩ := hc'
          refine ⟨?_, Nat.div_le_div_right (by omega)⟩
          obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h3
          rw [Nat.mul_div_cancel_left q hP]
          rcases Nat.eq_zero_or_pos q with hq | hq
          · subst hq; simp at h2
          · exact hq
        · intro a ha b hb hab
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, due, decide_eq_true_eq] at ha hb
          simp only at hab
          rw [← Nat.div_add_mod a P0, ← Nat.div_add_mod b P0, ha.2.2, hb.2.2, hab]
    _ = c / P0 := by simp
variable {w N lam : ℕ} (h : Hard w N lam)
include h
theorem xx_ge : 4 ≤ xx lam := by
  have h1 := ell_pos h
  have : 16 ≤ ell lam := by
    unfold ell
    have : Nat.log 2 (2 ^ 16) ≤ Nat.log 2 lam := Nat.log_mono_right h.hlam
    rwa [Nat.log_pow (by norm_num)] at this
  unfold xx
  have : Nat.log 2 (2 ^ 4) ≤ Nat.log 2 (ell lam) := Nat.log_mono_right (by norm_num; omega)
  rwa [Nat.log_pow (by norm_num)] at this
omit h in
theorem sp_le (i : ℕ) : 2 ^ 1140 * nTv N lam i ≤ cSpv N lam i := by unfold cSpv; omega
end cap
end Headline.HBud
end
section
set_option autoImplicit false
namespace Headline.HCost
open OblivRAM Headline.Dict Headline.Inst Headline.RInst Headline.HInst Headline.HBud Headline.HSched
section triv
variable {w N lam : ℕ} (h : Hard w N lam) (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam)
include h ht
theorem L_triv : 4 * (LL N - 1) < (xx lam + 1) * ell lam := by
  have h1 := N_gt h
  have h2 : (2 ^ (LL N - 1)) ^ 4 < (N + 1) ^ 4 := Nat.pow_lt_pow_left (by omega) (by norm_num)
  have h3 : ell lam ^ ell lam ≤ (2 ^ (xx lam + 1)) ^ ell lam := Nat.pow_le_pow_left (ell_lt (lam := lam)).le _
  rw [← pow_mul] at h2 h3
  have ht' : (N + 1) ^ 4 < ell lam ^ ell lam := ht
  have h4 : 2 ^ ((LL N - 1) * 4) < 2 ^ ((xx lam + 1) * ell lam) := lt_of_lt_of_le (h2.trans ht') h3
  rw [Nat.pow_lt_pow_iff_right (by norm_num)] at h4
  omega
theorem E6 : 6 * EE N lam ≤ 2 ^ l0 lam := by
  have hL := L_triv h ht
  have hl := ell_lt (lam := lam)
  have hx4 := xx_ge h
  set y := 2 ^ (xx lam + 1) with hy
  have hy32 : 32 ≤ y := by
    rw [hy]; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 5 ≤ xx lam + 1 by omega))
  have hxy : xx lam + 1 ≤ y := (Nat.lt_two_pow_self).le
  have hK : KK N lam + 1 ≤ LL N := by
    have := l0_le h; have : 1 ≤ l0 lam := by unfold l0; omega
    unfold KK; omega
  have hE : 6 * EE N lam = 12 * (4 * (KK N lam + 1)) * (ell lam + 1) := by unfold EE n2v mS; ring
  have h1 : 4 * (KK N lam + 1) ≤ y * y + 4 := by
    have : (xx lam + 1) * ell lam ≤ y * y := Nat.mul_le_mul hxy hl.le
    omega
  have h2 : 12 * (4 * (KK N lam + 1)) * (ell lam + 1) ≤ 12 * (y * y + 4) * y :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (by omega)
  have h3 : 12 * (y * y + 4) * y ≤ y ^ 4 := by
    have e : y ^ 4 = y * y * y * y := by ring
    have : 4 * y ≤ y * y := Nat.mul_le_mul_right _ (by omega)
    have : 12 * (y * y + 4) * y ≤ 13 * (y * y) * y := by nlinarith
    nlinarith
  have h4 : y ^ 4 ≤ 2 ^ l0 lam := by
    rw [hy, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by unfold l0; omega)
  omega
theorem rqR_le' : rqR N lam ≤ 25 * 2 ^ l0 lam := by
  have hE := E6 h ht
  have hb : bBv lam + 6 = 24 * 2 ^ l0 lam := by
    unfold bBv lA
    rw [show l0 lam + 1 + 1 = l0 lam + 2 by ring, pow_add]
    have := Nat.two_pow_pos (l0 lam)
    omega
  unfold rqR NPv; omega
theorem NP_le' : NPv N lam ≤ 2 ^ (l0 lam + 5) := by
  have hE := E6 h ht
  have hb : bBv lam ≤ 24 * 2 ^ l0 lam := by
    unfold bBv lA; rw [show l0 lam + 1 + 1 = l0 lam + 2 by ring, pow_add]; omega
  rw [pow_add]; unfold NPv; omega
theorem clogNP_le : Nat.clog 2 (NPv N lam) ≤ l0 lam + 5 := Nat.clog_le_of_le_pow (NP_le' h ht)
theorem nbB_le' : nbBv N lam ≤ l0 lam := by
  have hE := E6 h ht
  have h1 : EE N lam < 2 ^ l0 lam := by have := E_pos (N := N) (lam := lam); omega
  have : Nat.log 2 (EE N lam) < l0 lam :=
    Nat.log_lt_of_lt_pow (by have := E_pos (N := N) (lam := lam); omega) h1
  unfold nbBv
  omega
end triv
theorem sum_icnt_mod (n P : ℕ) (hP : 0 < P) :
    ∀ C, ∑ c ∈ Finset.range C, icnt n 0 (c % P) ≤ 30 * n * C := by
  intro C
  induction C using Nat.strong_induction_on with
  | _ C ih =>
    by_cases hC : C ≤ P
    · rw [Finset.sum_congr rfl (fun c hc => by
          rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.1 hc) hC)])]
      exact Headline.Dict.sum_icnt_le n C
    · obtain ⟨C', rfl⟩ : ∃ C', C = P + C' := ⟨C - P, by omega⟩
      rw [Finset.sum_range_add]
      have h1 : ∑ c ∈ Finset.range P, icnt n 0 (c % P) ≤ 30 * n * P := by
        rw [Finset.sum_congr rfl (fun c hc => by rw [Nat.mod_eq_of_lt (Finset.mem_range.1 hc)])]
        exact Headline.Dict.sum_icnt_le n P
      have h2 := ih C' (by omega)
      have e : ∑ x ∈ Finset.range C', icnt n 0 ((P + x) % P) = ∑ x ∈ Finset.range C', icnt n 0 (x % P) :=
        Finset.sum_congr rfl (fun x _ => by rw [Nat.add_mod_left])
      rw [e, Nat.mul_add]
      exact Nat.add_le_add h1 h2
def Bq (N lam : ℕ) : ℕ := lkc (l0 lam + 1) 0 + nbBv N lam + 6 + 30 * (l0 lam + 1) + 25
section rq
variable {w N lam : ℕ} (h : Hard w N lam) (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam)
include h ht
theorem RqP_le' (c : ℕ) : RqP N lam c ≤ (c + 1) * Bq N lam := by
  have hP := Nat.two_pow_pos (l0 lam)
  have hR := rqR_le' h ht
  have hpt : ∀ c', rqC N lam c' ≤ (lkc (l0 lam + 1) 0 + nbBv N lam + 6) + icnt (l0 lam + 1) 0 (c' % 2 ^ l0 lam) +
      (if due (2 ^ l0 lam) c' then rqR N lam else 0) := by
    intro c'; unfold rqC; rw [cDs_eq hP c']; omega
  unfold RqP
  refine (Finset.sum_le_sum fun c' _ => hpt c').trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h1 := sum_icnt_mod (l0 lam + 1) (2 ^ l0 lam) hP (c + 1)
  have h2 : ∑ c' ∈ Finset.range (c + 1), (if due (2 ^ l0 lam) c' then rqR N lam else 0) ≤ 25 * c := by
    rw [Finset.sum_ite, Finset.sum_const_zero, Nat.add_zero, Finset.sum_const, smul_eq_mul]
    calc ((Finset.range (c + 1)).filter fun c' => due (2 ^ l0 lam) c' = true).card * rqR N lam
        ≤ (c / 2 ^ l0 lam) * (25 * 2 ^ l0 lam) := Nat.mul_le_mul (card_due_le _ c hP) hR
      _ = 25 * (c / 2 ^ l0 lam * 2 ^ l0 lam) := by ring
      _ ≤ 25 * c := Nat.mul_le_mul_left _ (Nat.div_mul_le_self c _)
  unfold Bq
  have e : (c + 1) * (lkc (l0 lam + 1) 0 + nbBv N lam + 6 + 30 * (l0 lam + 1) + 25) =
      (c + 1) * (lkc (l0 lam + 1) 0 + nbBv N lam + 6) + 30 * (l0 lam + 1) * (c + 1) + 25 * (c + 1) := by
    ring
  rw [e]
  omega
theorem Bq_le : Bq N lam ≤ 2 ^ 9 * xx lam ^ 2 := by
  have hx := xx_ge h
  have hn := nbB_le' h ht
  have hk := lkc_le (l0 lam + 1) 0
  have h1 : l0 lam + 1 ≤ 14 * xx lam := by unfold l0; omega
  have h2 : 0 + (l0 lam + 1) + 4 ≤ 15 * xx lam := by unfold l0; omega
  have h3 : (l0 lam + 1) * (0 + (l0 lam + 1) + 4) ≤ 14 * xx lam * (15 * xx lam) := Nat.mul_le_mul h1 h2
  have h4 : 4 * xx lam ≤ xx lam * xx lam := Nat.mul_le_mul_right _ hx
  unfold Bq
  have e : 2 ^ 9 * xx lam ^ 2 = 512 * (xx lam * xx lam) := by ring
  have e2 : 14 * xx lam * (15 * xx lam) = 210 * (xx lam * xx lam) := by ring
  rw [e]; rw [e2] at h3
  have : l0 lam ≤ 14 * xx lam := by omega
  omega
theorem P_le (c : ℕ) :
    2 ^ 1100 * (Nat.clog 2 (NPv N lam) + 1) ^ 3 * RqP N lam c ≤ 2 ^ 1121 * xx lam ^ 9 * (c + 1) := by
  have hx := xx_ge h
  have hc := clogNP_le h ht
  have h1 : Nat.clog 2 (NPv N lam) + 1 ≤ 16 * xx lam := by unfold l0 at hc; omega
  have h2 : (Nat.clog 2 (NPv N lam) + 1) ^ 3 ≤ (16 * xx lam) ^ 3 := Nat.pow_le_pow_left h1 3
  have h3 := RqP_le' h ht c
  have h4 := Bq_le h ht
  have h5 : xx lam ^ 5 ≤ xx lam ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 2 ^ 1100 * (Nat.clog 2 (NPv N lam) + 1) ^ 3 * RqP N lam c
      ≤ 2 ^ 1100 * (16 * xx lam) ^ 3 * ((c + 1) * (2 ^ 9 * xx lam ^ 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) (h3.trans (Nat.mul_le_mul_left _ h4))
    _ = 2 ^ 1121 * xx lam ^ 5 * (c + 1) := by
        rw [show (2 : ℕ) ^ 1121 = 2 ^ 1100 * 2 ^ 21 by rw [← pow_add]]
        generalize (2 : ℕ) ^ 1100 = B
        ring
    _ ≤ 2 ^ 1121 * xx lam ^ 9 * (c + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h5)
end rq
end Headline.HCost
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PGuard
open OblivRAM OblivRAMLib
variable {w K N : ℕ}
theorem take_supp (M : Machine w K) (f : ℕ) (O : Oracle w) (A : Adversary w N) :
    ∀ (T : ℕ) (r : Regs w K) (m : Mem w) (h h' : Hist w),
      some h' ∈ (realRun M f O A T r m h).support →
      ∀ k ≤ T, some (h'.take (h.length + k)) ∈ (realRun M f O A k r m h).support := by
  intro T
  induction T with
  | zero =>
    intro r m h h' hh k hk
    obtain rfl : k = 0 := by omega
    rw [mem_support_realRun_zero] at hh
    cases hh
    simp [realRun]
  | succ T ih =>
    intro r m h h' hh k hk
    rcases k with _ | k
    · have hp := (prefix_of_mem_support_realRun M f O A _ r m h h' hh).1
      rw [mem_support_realRun_zero, Nat.add_zero, ← List.prefix_iff_eq_take.mp hp]
    · obtain ⟨r', m', tr, hrun, hh'⟩ := (mem_support_realRun_succ _ _ _ _ _ _ _ _ _).mp hh
      have := ih r' m' _ h' hh' k (by omega)
      rw [List.length_append, List.length_singleton] at this
      rw [mem_support_realRun_succ]
      exact ⟨r', m', tr, hrun, by rw [show h.length + (k + 1) = h.length + 1 + k by omega]; exact this⟩
theorem gok_of_sum (Sp C : ℕ) : ∀ (g : ℕ) (hs : Hist w), (∀ x ∈ hs, ∀ e ∈ x.2, e.2 < Sp) →
    g + (hs.map fun x => x.2.length).sum ≤ C → DOpP.gok Sp C g hs = true := by
  intro g hs
  induction hs generalizing g with
  | nil => intro _ _; rfl
  | cons x hs ih =>
    intro ha hc
    simp only [List.map_cons, List.sum_cons] at hc
    simp only [DOpP.gok, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨fun e he => ha x List.mem_cons_self e he, by omega⟩, ih _ ?_ (by omega)⟩
    exact fun y hy => ha y (List.mem_cons_of_mem _ hy)
theorem gok_of_cost {M : Machine w K} {f : ℕ} {Cf : ℕ → ℝ} {S : ℕ} (hc : CostBound N M f Cf S)
    (O : Oracle w) (A : Adversary w N) (T : ℕ) (hs : Hist w)
    (hh : some hs ∈ (realRun M f O A T (fun _ => Word.zero w) (fun _ => Word.zero w) []).support)
    (pre seg : Hist w) (hp : pre ++ seg <+: hs) (C : ℕ) (hC : Cf (pre ++ seg).length ≤ C) :
    DOpP.gok S C ((pre.map fun x => x.2.length).sum) seg = true := by
  have hT := (prefix_of_mem_support_realRun M f O A T _ _ [] hs hh).2
  have hk : (pre ++ seg).length ≤ T := by
    have := hp.length_le; simp only [List.length_nil, Nat.zero_add] at hT; omega
  have h1 := take_supp M f O A T _ _ [] hs hh _ hk
  rw [List.length_nil, Nat.zero_add, ← List.prefix_iff_eq_take.mp hp] at h1
  obtain ⟨hsum, hadr⟩ := hc O A _ _ h1
  refine gok_of_sum S C _ seg (fun x hx => hadr x (List.mem_append_right _ hx)) ?_
  have e : ((pre ++ seg).map fun x => x.2.length).sum =
      (pre.map fun x => x.2.length).sum + (seg.map fun x => x.2.length).sum := by
    rw [List.map_append, List.sum_append]
  have : ((((pre ++ seg).map fun x => x.2.length).sum : ℕ) : ℝ) ≤ (C : ℝ) := by
    rw [Nat.cast_list_sum, List.map_map]; exact hsum.trans hC
  rw [← e]; exact_mod_cast this
theorem ideal_supp {M : Machine w K} {f : ℕ} {Sim : ℕ → PMF (List Trace)} {A : Adversary w N} {T : ℕ}
    (hS : Close (realExp M f A T) (idealExp Sim A T) 0) (x : Option (Hist w))
    (hx : x ∈ (idealExp Sim A T).support) :
    ∃ O, x ∈ (realRun M f O A T (fun _ => Word.zero w) (fun _ => Word.zero w) []).support := by
  rw [← close_zero_eq hS, mem_support_realExp] at hx
  exact hx
theorem gok_ideal {M : Machine w K} {f : ℕ} {Cf : ℕ → ℝ} {S : ℕ} (hc : CostBound N M f Cf S)
    {Sim : ℕ → PMF (List Trace)} {A : Adversary w N} {T : ℕ}
    (hS : Close (realExp M f A T) (idealExp Sim A T) 0) (hs : Hist w)
    (hh : some hs ∈ (idealExp Sim A T).support)
    (pre seg : Hist w) (hp : pre ++ seg <+: hs) (C : ℕ) (hC : Cf (pre ++ seg).length ≤ C) :
    DOpP.gok S C ((pre.map fun x => x.2.length).sum) seg = true := by
  obtain ⟨O, hO⟩ := ideal_supp hS _ hh
  exact gok_of_cost hc O A T hs hO pre seg hp C hC
end Headline.PGuard
namespace Headline.PGuard
open OblivRAM OblivRAMLib Headline.HInst Headline.HBud
section inst
variable {w N lam : ℕ} (hC : RInst.AccC) (h : Hard w N lam)
include hC h in
theorem cost_P : CostBound (NPv N lam) (MPv hC h) (fPv hC h)
    (fun T => 2 ^ 1100 * (T : ℝ) * ((Nat.clog 2 (NPv N lam) : ℝ) + 1) ^ 3)
    (2 ^ 1100 * (NPv N lam + 1)) :=
  (Classical.choose_spec (Classical.choose_spec (pex (N := N) (lam := lam) hC h))).1
end inst
section last
variable {w N lam : ℕ} (hC : RInst.AccC) (h : Hard w N lam)
  (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam)
include h ht in
theorem budP_eq' (c : ℕ) (hc : c ≤ 2 ^ w) :
    budP w N lam c = 2 ^ 1100 * (Nat.clog 2 (NPv N lam) + 1) ^ 3 * RqP N lam c := by
  unfold budP
  refine min_eq_right ?_
  have h1 := HCost.P_le h ht c
  have hw0 : (10 * (xx lam + 1)) ^ 4 ≤ w := h.hw
  have hw1 : 10000 * (xx lam + 1) ≤ (10 * (xx lam + 1)) ^ 4 := by
    rw [mul_pow]
    exact Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by norm_num) _)
  generalize xx lam = x at h1 hw0 hw1
  have hx1 : x ^ 9 < 2 ^ (9 * x) := by
    rw [pow_mul']; exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
  have hY : 2 ^ 1121 * 2 ^ (9 * x) * 2 ≤ 2 ^ w := by
    rw [← pow_add, ← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB0 : 0 < 2 ^ w := Nat.two_pow_pos w
  have hA : 0 < (2 : ℕ) ^ 1121 := Nat.two_pow_pos _
  generalize 2 ^ w = B at hc hY hB0 ⊢
  generalize (2 : ℕ) ^ 1121 = A at h1 hY hA ⊢
  have hc2 : c + 1 ≤ 2 * B := by omega
  have k1 : A * x ^ 9 * (c + 1) ≤ A * x ^ 9 * (2 * B) := Nat.mul_le_mul_left _ hc2
  have k2 : A * x ^ 9 < A * 2 ^ (9 * x) := Nat.mul_lt_mul_of_pos_left hx1 hA
  have k3 : A * x ^ 9 * (2 * B) < A * 2 ^ (9 * x) * (2 * B) :=
    Nat.mul_lt_mul_of_pos_right k2 (by omega)
  have k4 : A * 2 ^ (9 * x) * (2 * B) = A * 2 ^ (9 * x) * 2 * B := by ring
  have k5 : A * 2 ^ (9 * x) * 2 * B ≤ B * B := Nat.mul_le_mul_right _ hY
  generalize 2 ^ 1100 * (Nat.clog 2 (NPv N lam) + 1) ^ 3 * RqP N lam c = U at h1 ⊢
  generalize A * x ^ 9 * (c + 1) = V1 at h1 k1
  generalize A * x ^ 9 * (2 * B) = V2 at k1 k3
  generalize A * 2 ^ (9 * x) * (2 * B) = V3 at k3 k4
  generalize A * 2 ^ (9 * x) * 2 * B = V4 at k4 k5
  generalize B * B = V5 at k5 ⊢
  omega
include h ht in
theorem P_cost_le' (c t : ℕ) (hc : c ≤ 2 ^ w) (hq : t ≤ RqP N lam c) :
    (2 ^ 1100 * (t : ℝ) * ((Nat.clog 2 (NPv N lam) : ℝ) + 1) ^ 3) ≤ (budP w N lam c : ℝ) := by
  rw [budP_eq' h ht c hc]
  have : 2 ^ 1100 * t * (Nat.clog 2 (NPv N lam) + 1) ^ 3 ≤
      2 ^ 1100 * (Nat.clog 2 (NPv N lam) + 1) ^ 3 * RqP N lam c := by
    rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_left _ hq
  exact_mod_cast this
include ht in
theorem P_gok_ideal' {Sim : ℕ → PMF (List Trace)} {A : Adversary w (NPv N lam)} {T : ℕ}
    (hS : Close (realExp (MPv hC h) (fPv hC h) A T) (idealExp Sim A T) 0) (hs : Hist w)
    (hh : some hs ∈ (idealExp Sim A T).support)
    (pre seg : Hist w) (hp : pre ++ seg <+: hs) (c : ℕ) (hc : c ≤ 2 ^ w)
    (hq : (pre ++ seg).length ≤ RqP N lam c) :
    DOpP.gok (2 ^ 1100 * (NPv N lam + 1)) (budP w N lam c)
      ((pre.map fun x => x.2.length).sum) seg = true :=
  gok_ideal (cost_P hC h) hS hs hh pre seg hp _ (P_cost_le' h ht c _ hc hq)
end last
end Headline.PGuard
end
section
set_option autoImplicit false
namespace Headline.WSched
open OblivRAM OblivRAMLib Headline.WOram Headline.WHyb Headline.HSched
section alive
variable (K : ℕ)
theorem alive_iff (b r : ℕ) :
    aliveB K b r = true ↔ fullR K r (tgt K b) = true ∧ bt K r (tgt K b) = b := by
  simp [aliveB]
theorem alive_le {b r : ℕ} (h : aliveB K b r = true) : 1 ≤ b ∧ b ≤ r := by
  rw [alive_iff] at h
  obtain ⟨h1, -, h3⟩ := fullR_bt K r _ h.1
  rw [h.2] at h1 h3; exact ⟨h1, h3⟩
theorem fullR_succ_ne {r i : ℕ} (h : tgt K (r + 1) ≠ i) :
    fullR K (r + 1) i = (fullR K r i && decide (tgt K (r + 1) < i)) := by
  simp only [fullR]
  have : decide (i = tgt K (r + 1)) = false := by simp; omega
  rw [this, Bool.or_false]
end alive
end Headline.WSched
end
section
set_option autoImplicit false
namespace Headline.HCap
open Headline.HSched Headline.HInst
theorem two_adic (r : ℕ) : ∃ q, r + 1 = 2 ^ padicValNat 2 (r + 1) * (2 * q + 1) := by
  have hd : 2 ^ padicValNat 2 (r + 1) ∣ r + 1 := pow_padicValNat_dvd
  have hnd : ¬ 2 ^ (padicValNat 2 (r + 1) + 1) ∣ r + 1 := pow_succ_padicValNat_not_dvd (by omega)
  generalize padicValNat 2 (r + 1) = v at *
  obtain ⟨m, hm⟩ := hd
  have hodd : m % 2 = 1 := by
    by_contra hc
    apply hnd
    obtain ⟨k, rfl⟩ : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    exact ⟨k, by rw [hm, pow_succ]; ring⟩
  exact ⟨m / 2, by rw [hm]; congr 1; omega⟩
theorem bit_succ (r t q i : ℕ) (h : r + 1 = 2 ^ t * (2 * q + 1)) :
    ((r + 1) / 2 ^ i % 2 = 1 ↔ (i = t ∨ (t < i ∧ r / 2 ^ i % 2 = 1))) := by
  have hp : 0 < 2 ^ t := Nat.two_pow_pos t
  rcases lt_trichotomy i t with hi | hi | hi
  ·
    have hdv : 2 ^ (i + 1) ∣ r + 1 := by
      rw [h]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _
    obtain ⟨k, hk⟩ := hdv
    have : (r + 1) / 2 ^ i = 2 * k := by
      rw [hk, pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
    rw [this]; constructor
    · intro h'; omega
    · rintro (h' | ⟨h', _⟩) <;> omega
  · subst hi
    have : (r + 1) / 2 ^ i = 2 * q + 1 := by rw [h, Nat.mul_div_cancel_left _ hp]
    rw [this]; simp
  ·
    obtain ⟨d, rfl⟩ : ∃ d, i = t + 1 + d := ⟨i - t - 1, by omega⟩
    have e1 : r + 1 = 2 ^ (t + 1) * q + 2 ^ t := by rw [h, pow_succ]; ring
    have e2 : r = 2 ^ (t + 1) * q + (2 ^ t - 1) := by omega
    have hlt : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have d1 : (r + 1) / 2 ^ (t + 1) = q := by
      rw [e1, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.add_zero]
    have d2 : r / 2 ^ (t + 1) = q := by
      rw [e2, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have e3 : ∀ x, x / 2 ^ (t + 1 + d) = x / 2 ^ (t + 1) / 2 ^ d := fun x => by
      rw [pow_add, Nat.div_div_eq_div_mul]
    rw [e3, e3, d1, d2]
    constructor
    · intro h'; exact Or.inr ⟨by omega, h'⟩
    · rintro (h' | ⟨_, h'⟩)
      · omega
      · exact h'
theorem fullR_iff (K : ℕ) : ∀ (r i : ℕ), i + 1 < K → (fullR K r i = true ↔ r / 2 ^ i % 2 = 1)
  | 0, i, _ => by simp [fullR]
  | r + 1, i, hi => by
    obtain ⟨q, hq⟩ := two_adic r
    have ih := fullR_iff K r i hi
    have hb := bit_succ r _ q i hq
    by_cases hK : padicValNat 2 (r + 1) ≤ K - 1
    · have htg : tgt K (r + 1) = padicValNat 2 (r + 1) := by unfold tgt; rw [min_eq_left hK]
      simp only [fullR, htg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rw [hb, ih]
      constructor
      · rintro (⟨h1, h2⟩ | h1)
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl h1
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inr h1
        · exact Or.inl ⟨h2, h1⟩
    · have htg : tgt K (r + 1) = K - 1 := by unfold tgt; rw [min_eq_right (by omega)]
      simp only [fullR, htg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rw [hb, ih]
      constructor
      · rintro (⟨_, h2⟩ | h1) <;> omega
      · rintro (h1 | ⟨h1, _⟩) <;> omega
theorem srcs_of_tgt (K r : ℕ) (hr : 0 < r) (ht : tgt K r + 1 < K) :
    (∀ i < tgt K r, fullR K (r - 1) i = true) ∧ fullR K (r - 1) (tgt K r) = false := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  obtain ⟨q, hq⟩ := two_adic r'
  have htv : tgt K (r' + 1) = padicValNat 2 (r' + 1) := by
    unfold tgt; rw [min_eq_left]; unfold tgt at ht
    by_contra hc; rw [min_eq_right (by omega)] at ht; omega
  rw [htv] at ht ⊢
  set t := padicValNat 2 (r' + 1)
  clear_value t
  have e2 : r' = 2 ^ (t + 1) * q + (2 ^ t - 1) := by
    have h1 : 2 ^ (t + 1) * q + 2 ^ t = r' + 1 := by rw [hq, pow_succ]; ring
    have hp := Nat.two_pow_pos t
    omega
  refine ⟨fun i hi => (fullR_iff K r' i (by omega)).2 ?_, ?_⟩
  ·
    have hlt : 2 ^ i < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) hi
    obtain ⟨d, rfl⟩ : ∃ d, t = i + 1 + d := ⟨t - i - 1, by omega⟩
    have e : 2 ^ (i + 1 + d) - 1 = 2 ^ i * (2 * 2 ^ d - 1) + (2 ^ i - 1) := by
      have h1 : 2 ^ (i + 1 + d) = 2 ^ i * (2 * 2 ^ d) := by rw [pow_add, pow_add, pow_one]; ring
      have h2 : 1 ≤ 2 * 2 ^ d := by have := Nat.two_pow_pos d; omega
      have h3 := Nat.two_pow_pos i
      rw [h1, Nat.mul_sub, Nat.mul_one]
      have : 2 ^ i ≤ 2 ^ i * (2 * 2 ^ d) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have e3 : 2 ^ (i + 1 + d + 1) * q = 2 ^ i * (2 * 2 ^ (d + 1) * q) := by
      rw [show i + 1 + d + 1 = i + (d + 1 + 1) by ring, pow_add, pow_succ]; ring
    rw [e2, e, e3, ← Nat.add_assoc, ← Nat.mul_add, Nat.mul_add_div (Nat.two_pow_pos i),
      Nat.div_eq_of_lt (by have := Nat.two_pow_pos i; omega), Nat.add_zero]
    have : 2 * 2 ^ d - 1 = 2 * (2 ^ d - 1) + 1 := by have := Nat.two_pow_pos d; omega
    rw [this, Nat.mul_assoc]
    generalize 2 ^ (d + 1) * q = A
    generalize 2 ^ d - 1 = B
    omega
  ·
    rcases hb : fullR K r' t with _ | _
    · rfl
    · exfalso
      have h1 := (fullR_iff K r' t (by omega)).1 hb
      have hlt : 2 ^ t - 1 < 2 ^ t := by have := Nat.two_pow_pos t; omega
      have e3 : 2 ^ (t + 1) * q = 2 ^ t * (2 * q) := by rw [pow_succ]; ring
      rw [e2, e3, Nat.mul_add_div (Nat.two_pow_pos t), Nat.div_eq_of_lt hlt, Nat.add_zero] at h1
      omega
end Headline.HCap
end
section
set_option autoImplicit false
namespace Headline.WNoOv
open Headline.HSched Headline.WSched
variable (K : ℕ)
theorem no_overwrite {r : ℕ} (ht : tgt K (r + 1) + 1 < K) : fullR K r (tgt K (r + 1)) = false := by
  have := (HCap.srcs_of_tgt K (r + 1) (by omega) ht).2
  simpa using this
theorem alive_xl (hK : 0 < K) {b r : ℕ} (hb : aliveB K b r = true) :
    aliveB K b (r + 1) = false ↔ xlR K (r + 1) (tgt K b) = true := by
  have hle := alive_le K hb
  rw [alive_iff] at hb
  obtain ⟨hf, hbt⟩ := hb
  have htl := tgt_lt hK (r + 1)
  simp only [xlR, hf, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
  rcases lt_trichotomy (tgt K b) (tgt K (r + 1)) with hl | hl | hl
  · have hne : tgt K (r + 1) ≠ tgt K b := by omega
    have : aliveB K b (r + 1) = false := by
      rcases hA : aliveB K b (r + 1) with _ | _
      · rfl
      · rw [alive_iff, fullR_succ_ne K hne] at hA
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
        omega
    simp only [this, true_iff]; exact Or.inl hl
  · have hA : aliveB K b (r + 1) = false := by
      rcases hA : aliveB K b (r + 1) with _ | _
      · rfl
      · rw [alive_iff, hl, bt_tgt K (by omega)] at hA
        omega
    simp only [hA, true_iff]
    right
    refine ⟨hl, ?_⟩
    by_contra hc
    have := no_overwrite K (r := r) (by omega)
    rw [← hl, hf] at this
    exact absurd this (by simp)
  · have hne : tgt K (r + 1) ≠ tgt K b := by omega
    have hA : aliveB K b (r + 1) = true := by
      rw [alive_iff, bt_succ K r _ hne, fullR_succ_ne K hne, hf, hbt]
      simp only [Bool.true_and, decide_eq_true_eq, and_true]; exact hl
    simp only [hA, Bool.true_eq_false, false_iff, not_or, not_lt, not_and]
    exact ⟨by omega, fun h => by omega⟩
theorem dead_iff_xl (hK : 0 < K) {r i : ℕ} (hf : fullR K r i = true) :
    aliveB K (bt K r i) (r + 1) = false ↔ xlR K (r + 1) i = true := by
  obtain ⟨-, ht, -⟩ := fullR_bt K r i hf
  have ha : aliveB K (bt K r i) r = true := by rw [alive_iff, ht]; exact ⟨hf, rfl⟩
  have := alive_xl K hK ha
  rwa [ht] at this
end Headline.WNoOv
end
section
set_option autoImplicit false
namespace Headline.WRel
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched
section guard
open Headline.DOpP Headline.GCall Headline.DOp Headline.Dict Headline.PExec Headline.Regmap
variable {w : ℕ}
theorem gok_eq_gokT (Sp C : ℕ) : ∀ (g : ℕ) (hs : Hist w), gok Sp C g hs = gokT Sp C g (hs.map Prod.snd)
  | _, [] => rfl
  | g, x :: hs => by simp only [gok, gokT, List.map_cons, gok_eq_gokT Sp C _ hs]
end guard
end Headline.WRel
end
section
set_option autoImplicit false
namespace Headline.WRelF
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.Access Headline.Dict Headline.DView Headline.Contr Headline.WMark Headline.GCall Headline.WIdeal Headline.PRun CombX.Call Headline.WDoom Headline.CCall Headline.DOpP Headline.DOp Headline.Regmap Headline.PForm Headline.PExec Headline.WSeg Headline.Frame CombX.Wrap Headline.PProc Headline.WSim Headline.Rebuild
variable {w : ℕ}
theorem sp_of_outC (a : APar w) (h : ∀ i < 990, OutC a (a.sbP + i)) :
    ∀ j < a.L, ∀ y, a.sbP ≤ y → y < a.sbP + 990 →
      ¬ (a.csb j ≤ y ∧ y < a.csb j + 990) ∧ ¬ (a.cbase j ≤ y ∧ y < a.cbase j + a.cSp j) := by
  intro j hj y h1 h2
  have h3 := h (y - a.sbP) (by omega) j hj
  rw [Nat.add_sub_cancel' h1] at h3
  omega
theorem inst_sp (I : Inst.IPar w) :
    ∀ j < I.toA.L, ∀ y, I.toA.sbP ≤ y → y < I.toA.sbP + 990 →
      ¬ (I.toA.csb j ≤ y ∧ y < I.toA.csb j + 990) ∧
        ¬ (I.toA.cbase j ≤ y ∧ y < I.toA.cbase j + I.toA.cSp j) :=
  sp_of_outC _ I.hdS
theorem inst_sp' (I : Inst.IPar w) (p : RPar w) :
    ∀ j < (Rebuild.withR I.toA p).L, ∀ y, (Rebuild.withR I.toA p).sbP ≤ y →
      y < (Rebuild.withR I.toA p).sbP + 990 →
      ¬ ((Rebuild.withR I.toA p).csb j ≤ y ∧ y < (Rebuild.withR I.toA p).csb j + 990) ∧
        ¬ ((Rebuild.withR I.toA p).cbase j ≤ y ∧
          y < (Rebuild.withR I.toA p).cbase j + (Rebuild.withR I.toA p).cSp j) :=
  inst_sp I
theorem inst_layL (I : Inst.IPar w) : LayL I.toA := by
  refine ⟨fun j => le_refl (I.cOff j + 990), fun i j hij y h1 h2 => ?_⟩
  have := I.lev_disj hij y ⟨h1, by show y < I.cOff i + 990 + I.cSp i; exact h2⟩
  show y < I.cOff j ∨ I.cOff j + 990 + I.cSp j ≤ y
  exact this
theorem inst_layL' (I : Inst.IPar w) (p : RPar w) : LayL (Rebuild.withR I.toA p) := inst_layL I
section guardl
theorem bt_inj {K r i j : ℕ} (hi : fullR K r i = true) (hj : fullR K r j = true) (h : bt K r i = bt K r j) :
    i = j := by
  rw [← (fullR_bt K r i hi).2.1, ← (fullR_bt K r j hj).2.1, h]
end guardl
end Headline.WRelF
end
section
set_option autoImplicit false
namespace Headline.WRelI
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.GRun Headline.Dict
section small
variable {w : ℕ}
theorem htcost_sp {n m₁ m₂ K : ℕ} {M : Machine w K} {f : ℕ} {Cb Cl Ce : ℝ} {S S' : ℕ}
    (h : OblivHT2.HTCostX n m₁ m₂ M f Cb Cl Ce S) (hS : S ≤ S') :
    OblivHT2.HTCostX n m₁ m₂ M f Cb Cl Ce S' := fun O a T π x hx => by
  obtain ⟨h1, h2, h3, h4⟩ := h O a T π x hx
  exact ⟨h1, h2, h3, fun e he => lt_of_lt_of_le (h4 e he) hS⟩
theorem ahyp_withR {a : APar w} (p : RPar w) {c : ℕ} (H : AHyp a c) : AHyp (withR a p) c :=
  ⟨H.hw, H.hLw, H.hcC, H.hc, H.hCP, H.hlL, H.hlI, H.hIL, H.hII⟩
theorem nEs_le (d : ℕ → Bool) (E : ℕ) : ∀ c, nEs d (fun _ => E) c ≤ E
  | 0 => Nat.zero_le _
  | c + 1 => by
    simp only [nEs]; split_ifs
    · exact le_rfl
    · exact nEs_le d E c
end small
section gen
variable {w : ℕ} (I : Inst.IPar w)
theorem PbG_srcs (Q : WOL.Pub w) (srcs : ℕ → List ℕ) : (PbG I Q srcs).srcs = srcs := rfl
def GkA (a : APar w) (b : BP) (c : ℕ) : Prop :=
  gokT a.SpP (a.CP c) (sumLen b.L (b.ipF c))
    ((List.range (Dict.cnt (a.pL c))).map fun k => b.L.getD (b.ipF c + k) []) = true
def GkC (a : APar w) (b : BP) (c : ℕ) : Prop :=
  gokT a.SpP (a.CP c) (sumLen b.L (b.ipF c + Dict.cnt (a.pL c)))
    ((List.range (Dict.cnt (a.pI c))).map fun k => b.L.getD (b.ipF c + Dict.cnt (a.pL c) + k) []) = true
def GkL (a : APar w) (b : BP) (T : ℕ) : Prop := ∀ c < T, GkA a b c ∧ GkC a b c
variable (p : RPar w) (Q : WOL.Pub w) (srcs : ℕ → List ℕ) (T : ℕ) (L : List Trace) (ip : ℕ → ℕ)
theorem hypA_gen (c : ℕ) {NL : ℕ} (hA : AHyp I.toA c) (hK8 : 8 * I.K ≤ 2 ^ w) (hNL : NL < 2 ^ w)
    (hnb : nEs (due I.P0) I.nE c < 2 ^ I.nbB) (hNP : I.bB + 3 * max (nEs (due I.P0) I.nE c) 1 ≤ I.NP)
    (hg : GkA I.toA (bpG I T L ip) c) :
    HypA (withR I.toA p) (PbG I Q srcs) (bpG I T L ip) (NL := NL) c I.nbB where
  ah := ahyp_withR p hA
  hL8 := hK8
  hNL := hNL
  pL := rfl
  nb := hnb
  lv := lA_mono (Nat.le_succ _)
  NPb := hNP
  baseP := rfl
  sbP := rfl
  nL := rfl
  gk := hg
  sp := inst_sp' I p
end gen
section data
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem P0_eq : (hJ hX hC h).P0 = 2 ^ l0 lam := rfl
theorem nE_eq : (hJ hX hC h).nE = fun _ => EE N lam := rfl
theorem lv_eq : (hJ hX hC h).lv = l0 lam + 1 := rfl
theorem NP_eq : (hJ hX hC h).NP = (hJ hX hC h).bB + 3 * EE N lam := rfl
theorem nbB_eq : (hJ hX hC h).nbB = Nat.log 2 (EE N lam) + 1 := rfl
theorem srcsI_due (c : ℕ) (hd : due (2 ^ l0 lam) (c + 1) = true) :
    srcsI hX hC h c = (WInst.xsW hX hC h ((c + 1) / 2 ^ l0 lam)).map
      (bt (KK N lam) ((c + 1) / 2 ^ l0 lam - 1)) := by
  rw [srcsI, if_pos hd]
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp [WInst.srcW]
theorem srcsI_ndue (c : ℕ) (hd : due (2 ^ l0 lam) (c + 1) = false) : srcsI hX hC h c = [] := by
  rw [srcsI, if_neg (by rw [hd]; exact Bool.false_ne_true)]
end data
section lay
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem hdisJ : (aJ hX hC h).baseP + (aJ hX hC h).SpP ≤ (aJ hX hC h).sbP ∨
    (aJ hX hC h).sbP + 990 ≤ (aJ hX hC h).baseP := (hJ hX hC h).hdis
theorem hlayJ : ∀ j < (aJ hX hC h).L, ∀ x, (((aJ hX hC h).csb j ≤ x ∧ x < (aJ hX hC h).csb j + 990) ∨
    ((aJ hX hC h).cbase j ≤ x ∧ x < (aJ hX hC h).cbase j + (aJ hX hC h).cSp j)) →
    (x < (aJ hX hC h).baseP ∨ (aJ hX hC h).baseP + (aJ hX hC h).SpP ≤ x) ∧
      (x < (aJ hX hC h).sbP ∨ (aJ hX hC h).sbP + 960 ≤ x) := (hJ hX hC h).hlay
theorem gates_mkI {I : Inst.IPar w} {nT : ℕ → ℕ} {n2 m₁ m₂ : ℕ} (hR : RHy I nT n2 m₁ m₂) (c : ℕ) :
    ∀ cc ∈ [(mkI I nT n2 m₁ m₂ hC).cA c, (mkI I nT n2 m₁ m₂ hC).cB c, (mkI I nT n2 m₁ m₂ hC).cC c],
      ∀ g ∈ cc, ∀ i, (mkI I nT n2 m₁ m₂ hC).zb ≤ g.addr i := by
  intro cc hcc g hg i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcc
  rcases hcc with rfl | rfl | rfl
  · exact cA_addr hC c g hg i
  · have := cB_addr hC hR c g hg i; unfold aD1 aW1 aD2 at this
    show I.zb ≤ _; omega
  · exact cC_addr hC c g hg i
theorem HLJ : ∀ c, (aJ hX hC h).due c = true → RLay (aJ hX hC h) (pJ hX hC h) c := fun c _ =>
  (hJ hX hC h).rlay c (K_pos h)
    (gates_mkI hC (rhy hX hC h (budP w N lam) (budP w N lam) (budP w N lam) cCLv (cCBv N lam) (cCBv N lam)) c)
end lay
section hyp
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
include h in
theorem c_lt (T c : ℕ) (hT : T ≤ 2 ^ w) (hcT : c < T) : c + 1 < 2 ^ w * 2 ^ w := by
  have : 2 ≤ 2 ^ w := le_trans (by norm_num) (w990 h).le
  nlinarith
theorem nEf_le (c : ℕ) : nEs (due (hJ hX hC h).P0) (hJ hX hC h).nE c ≤ EE N lam := by
  rw [nE_eq]; exact nEs_le _ _ c
theorem NPb (c : ℕ) :
    (hJ hX hC h).bB + 3 * max (nEs (due (hJ hX hC h).P0) (hJ hX hC h).nE c) 1 ≤ (hJ hX hC h).NP := by
  have hE1 := E_pos (N := N) (lam := lam)
  have h1 := nEf_le hX hC h c
  rw [NP_eq]
  have : max (nEs (due (hJ hX hC h).P0) (hJ hX hC h).nE c) 1 ≤ EE N lam := max_le h1 hE1
  omega
theorem due_eq : (hJ hX hC h).toA.due = due (2 ^ l0 lam) := rfl
end hyp
section guardI
open Headline.Dict
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem idealRun_snd {N' : ℕ} (B : Adversary w N') (S : ℕ → Trace) :
    ∀ (T : ℕ) (D : Fin N' → Word w) (hs : Hist w),
      (idealRun B S T D hs).map Prod.snd = hs.map Prod.snd ++ (List.range' hs.length T).map S
  | 0, _, hs => by simp [idealRun]
  | T + 1, D, hs => by
    simp only [idealRun]
    rw [idealRun_snd B S T]
    simp [List.range'_succ]
theorem cntA (c : ℕ) : cnt ((aJ hX hC h).pL c) + cnt ((aJ hX hC h).pI c) =
    lkc (l0 lam + 1) 0 + (nbBv N lam + 3) + (3 + icnt (l0 lam + 1) 0 (cDs (due (2 ^ l0 lam)) c)) := by
  rw [show (aJ hX hC h).pL c = lookupP (l0 lam + 1) (cDs (due (2 ^ l0 lam)) c) (hJ hX hC h).bB
      (nEs (due (2 ^ l0 lam)) (hJ hX hC h).nE c) (nbBv N lam) from rfl,
    show (aJ hX hC h).pI c = insertP (l0 lam + 1) (cDs (due (2 ^ l0 lam)) c) from rfl,
    cnt_lookupP, cnt_insertP]
theorem cnt_qB (b j : ℕ) : cnt (XLoop.qB (w := w) b j) ≤ 1 := by
  cases j <;> simp [XLoop.qB, cnt]
theorem nRb_le (c : ℕ) : nRb (pJ hX hC h) c ≤ rqR N lam := by
  unfold nRb
  have e1 : ∀ j, cnt (XLoop.qX (w := w) (pJ hX hC h).xa0 j) = 1 := fun _ => rfl
  have e2 : (pJ hX hC h).nX = NPv N lam := rfl
  have e3 : (pJ hX hC h).nB c = 3 * EE N lam := rfl
  simp only [e1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, e2, e3]
  have : ∑ j ∈ Finset.range (3 * EE N lam + 1), cnt (XLoop.qB (w := w) (pJ hX hC h).bB j) ≤
      ∑ _j ∈ Finset.range (3 * EE N lam + 1), 1 := Finset.sum_le_sum fun j _ => cnt_qB _ _
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at this
  unfold rqR; omega
theorem nR_le_gen (a : APar w) (p : RPar w) (i : ℕ) : nR a p i ≤ cnt (a.pL i) + cnt (a.pI i) +
    (if a.due (i + 1) = true then nRb p (i + 1) else 0) := by
  unfold nR
  split_ifs <;> omega
theorem nR_le (i : ℕ) : nR (aJ hX hC h) (pJ hX hC h) i ≤ cnt ((aJ hX hC h).pL i) + cnt ((aJ hX hC h).pI i) +
    (if due (2 ^ l0 lam) (i + 1) = true then rqR N lam else 0) := by
  have h1 := nR_le_gen (aJ hX hC h) (pJ hX hC h) i
  rw [due_eq] at h1
  have h2 := nRb_le hX hC h (i + 1)
  split_ifs at h1 ⊢ <;> omega
theorem ip_le_RqP : ∀ c, ipI hX hC h c + cnt ((aJ hX hC h).pL c) + cnt ((aJ hX hC h).pI c) ≤ RqP N lam c
  | 0 => by
    have h0 := cntA hX hC h 0
    have e0 : ipI hX hC h 0 = 0 := by simp [ipI]
    have e1 : RqP N lam 0 = rqC N lam 0 := by simp [RqP]
    rw [e0, e1, rqC]
    omega
  | c + 1 => by
    have ih := ip_le_RqP c
    have h1 := nR_le hX hC h c
    have h2 := cntA hX hC h c
    have h3 := cntA hX hC h (c + 1)
    rw [ipI, Finset.sum_range_succ, ← ipI, RqP, Finset.sum_range_succ, ← RqP]
    have e : rqC N lam (c + 1) = lkc (l0 lam + 1) 0 + (nbBv N lam + 3) +
        (3 + icnt (l0 lam + 1) 0 (cDs (due (2 ^ l0 lam)) (c + 1))) +
        (if due (2 ^ l0 lam) (c + 1) = true then rqR N lam else 0) := by
      unfold rqC; split_ifs <;> simp_all
    omega
theorem ip_le_T (T : ℕ) (hT : T ≤ 2 ^ w) (c : ℕ) (hcT : c < T) :
    ipI hX hC h c + cnt ((aJ hX hC h).pL c) + cnt ((aJ hX hC h).pI c) ≤ ipI hX hC h T := by
  have hA := ahyp_all hX hC h c (c_lt h T c hT hcT)
  have h1 : cnt ((aJ hX hC h).pL c) + cnt ((aJ hX hC h).pI c) ≤ nR (aJ hX hC h) (pJ hX hC h) c := by
    unfold nR
    rw [if_pos ⟨hA, fun hd => rhyp_all hX hC h (c + 1)⟩]
    omega
  have h2 : ipI hX hC h (c + 1) ≤ ipI hX hC h T :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hcT)
  rw [ipI, Finset.sum_range_succ, ← ipI] at h2
  omega
variable (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam)
include ht in
theorem gokT_blk {Sim : ℕ → PMF (List Trace)} (B : Adversary w (NPv N lam)) (T' : ℕ)
    (hS : Close (realExp (MPv hC h) (fPv hC h) B T') (idealExp Sim B T') 0) (L : List Trace)
    (hL : L ∈ (Sim T').support) (i n c : ℕ) (hin : i + n ≤ T') (hc : c ≤ 2 ^ w) (hq : i + n ≤ RqP N lam c) :
    gokT (2 ^ 1100 * (NPv N lam + 1)) (budP w N lam c) (sumLen L i)
      ((List.range n).map fun k => L.getD (i + k) []) = true := by
  set S : ℕ → Trace := fun k => L.getD k [] with hSdef
  set hs := idealRun B S T' (fun _ => Word.zero w) [] with hhs
  have hh : some hs ∈ (idealExp Sim B T').support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨L, hL, rfl⟩
  have hsnd : hs.map Prod.snd = (List.range' 0 T').map S := by
    rw [hhs, idealRun_snd]; simp
  have hlen : hs.length = T' := by
    have := congrArg List.length hsnd; simpa using this
  have hget : ∀ k (hk : k < hs.length), (hs[k]).2 = S k := by
    intro k hk
    have := congrArg (fun l => l[k]?) hsnd
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some] at this
    rw [List.getElem?_eq_getElem (by simp; omega)] at this
    simpa using this
  have hp : hs.take i ++ (hs.drop i).take n <+: hs := by
    rw [← List.take_add]; exact List.take_prefix _ _
  have hq' : (hs.take i ++ (hs.drop i).take n).length ≤ RqP N lam c := by
    rw [← List.take_add, List.length_take]; omega
  have hg := Headline.PGuard.P_gok_ideal' hC h ht hS hs hh (hs.take i) ((hs.drop i).take n) hp c hc hq'
  rw [gok_eq_gokT] at hg
  have e1 : ((hs.take i).map fun x => x.2.length).sum = sumLen L i := by
    unfold sumLen
    congr 1
    apply List.ext_getElem
    · simp [hlen]; omega
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_take, List.getElem_range]
      rw [hget k (by simp at hk1; omega)]
  have e2 : ((hs.drop i).take n).map Prod.snd = (List.range n).map fun k => L.getD (i + k) [] := by
    apply List.ext_getElem
    · simp [hlen]; omega
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
      rw [hget (i + k) (by simp at hk1; omega)]
  rw [e1, e2] at hg
  exact hg
include ht in
theorem gkL_of_supp {Sim : ℕ → PMF (List Trace)} (B : Adversary w (NPv N lam)) (T : ℕ) (hT : T ≤ 2 ^ w)
    (hS : Close (realExp (MPv hC h) (fPv hC h) B (ipI hX hC h T)) (idealExp Sim B (ipI hX hC h T)) 0)
    (L : List Trace) (hL : L ∈ (Sim (ipI hX hC h T)).support) :
    GkL (aJ hX hC h) (bpI hX hC h T L) T := by
  intro c hcT
  have h1 := ip_le_T hX hC h T hT c hcT
  have h2 := ip_le_RqP hX hC h c
  have hc : c ≤ 2 ^ w := by omega
  refine ⟨?_, ?_⟩
  · exact gokT_blk hC h ht B _ hS L hL (ipI hX hC h c) (cnt ((aJ hX hC h).pL c)) c (by omega) hc (by omega)
  · exact gokT_blk hC h ht B _ hS L hL (ipI hX hC h c + cnt ((aJ hX hC h).pL c)) (cnt ((aJ hX hC h).pI c)) c
      (by omega) hc (by omega)
end guardI
end Headline.WRelI
end
section
set_option autoImplicit false
namespace Headline.WRelR
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.WRelI Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.GRun Headline.Dict
section early
variable {P0 K : ℕ}
theorem ext_early_iff (hP : 0 < P0) (hK : 0 < K) {c j : ℕ} (hd : due P0 (c + 1) = true)
    (hf : fullR K (c / P0) j = true) :
    aliveB K (bt K (c / P0) j) ((c + 1) / P0) = false ↔ xlR K ((c + 1) / P0) j = true := by
  rw [div_due hP hd]
  exact Headline.WNoOv.dead_iff_xl K hK hf
end early
section srcs
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem bt_mem_srcsI (c j : ℕ) (hj : j < KK N lam) (hf : fullR (KK N lam) (c / 2 ^ l0 lam) j = true) :
    bt (KK N lam) (c / 2 ^ l0 lam) j ∈ srcsI hX hC h c ↔
      due (2 ^ l0 lam) (c + 1) = true ∧ xlR (KK N lam) ((c + 1) / 2 ^ l0 lam) j = true := by
  have hP : 0 < 2 ^ l0 lam := Nat.two_pow_pos _
  by_cases hd : due (2 ^ l0 lam) (c + 1) = true
  · rw [srcsI_due hX hC h c hd, WInst.xsW_eq, div_due hP hd, Nat.add_sub_cancel]
    simp only [List.mem_map, hd, true_and, Headline.WNoOv.xs_mem]
    constructor
    · rintro ⟨i, ⟨hiK, hxi⟩, he⟩
      have hfi : fullR (KK N lam) (c / 2 ^ l0 lam) i = true := by
        have := xlR_full _ _ _ hxi; simpa using this
      rwa [bt_inj hfi hf he] at hxi
    · intro hx; exact ⟨j, ⟨hj, hx⟩, rfl⟩
  · have hd' : due (2 ^ l0 lam) (c + 1) = false := by simpa using hd
    rw [srcsI_ndue hX hC h c hd']
    simp [hd']
end srcs
section counts
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem nRb_eq (c : ℕ) : nRb (pJ hX hC h) c = NPv N lam + 3 * EE N lam := by
  unfold nRb
  have e1 : ∀ j, cnt (XLoop.qX (w := w) (pJ hX hC h).xa0 j) = 1 := fun _ => rfl
  have e2 : (pJ hX hC h).nX = NPv N lam := rfl
  have e3 : (pJ hX hC h).nB c = 3 * EE N lam := rfl
  have e4 : ∀ j, cnt (XLoop.qB (w := w) (pJ hX hC h).bB (j + 1)) = 1 := fun _ => rfl
  simp only [e1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, e2, e3]
  rw [Finset.sum_range_succ']
  simp only [e4, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rfl
theorem ipI_succ_due (c : ℕ) (hA : AHyp (aJ hX hC h) c) (hd : due (2 ^ l0 lam) (c + 1) = true) :
    ipI hX hC h (c + 1) = ipI hX hC h c + cnt ((aJ hX hC h).pL c) + cnt ((aJ hX hC h).pI c) +
      nAI (N := N) (lam := lam) c + nBI (N := N) (lam := lam) c := by
  have hdd : (aJ hX hC h).due (c + 1) = true := by rw [due_eq]; exact hd
  rw [ipI, Finset.sum_range_succ, ← ipI, nR, if_pos ⟨hA, fun _ => rhyp_all hX hC h (c + 1)⟩, if_pos hdd,
    nRb_eq, nAI, nBI]
  omega
end counts
end Headline.WRelR
end
section
set_option autoImplicit false
namespace Headline.WRelQ
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.WRelI Headline.WRelR Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.GRun Headline.Dict Headline.CCall CombX.Call
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
noncomputable abbrev PbQ : WOL.Pub w := PbI hX hC h (QI hX hC h)
theorem PbQ_trA : (PbQ hX hC h).trA = trAg (aJ hX hC h) (pJ hX hC h) := rfl
theorem PbQ_bpost (X : ℕ) : (PbQ hX hC h).bpost X = svTr ((aJ hX hC h).csb (tgt (hJ hX hC h).K X)) 990 := by
  simp only [PbQ, PbI, PbG, QI]
end inst
end Headline.WRelQ
end
section
set_option autoImplicit false
namespace Headline.WRelR2
open OblivRAM OblivRAMLib Headline.Access Headline.Rebuild Headline.PRun Headline.PForm
section world
open Headline.WOram Headline.WSched Headline.HSched Headline.WRelR
variable {Lab : Type} {P0 K : ℕ} (G : Glue Lab) (T : ℕ)
theorem extIf_due (hP : 0 < P0) (hK : 0 < K) {c j : ℕ} (hd : due P0 (c + 1) = true)
    (hf : fullR K (c / P0) j = true) :
    extIf (Lab := Lab) P0 K T c (bt K (c / P0) j) =
      if c + 1 = T ∨ xlR K ((c + 1) / P0) j = true then [Ev.ext (bt K (c / P0) j)] else [] := by
  have e := ext_early_iff hP hK hd hf
  unfold extIf
  by_cases h1 : c + 1 = T
  · simp [h1]
  · by_cases h2 : xlR K ((c + 1) / P0) j = true
    · rw [if_pos (Or.inr (e.2 h2)), if_pos (Or.inr h2)]
    · have h3 : aliveB K (bt K (c / P0) j) ((c + 1) / P0) = true := by
        by_contra h3; exact h2 (e.1 (by simpa using h3))
      rw [if_neg (by rw [h3]; simp [h1]), if_neg (by simp [h1, h2])]
end world
end Headline.WRelR2
end
section
set_option autoImplicit false
namespace Headline.WRelR4
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.Access Headline.Dict Headline.DView Headline.Contr Headline.WMark Headline.GCall Headline.WIdeal Headline.PRun CombX.Call Headline.WDoom Headline.CCall Headline.DOpP Headline.DOp Headline.Regmap Headline.PForm Headline.PExec Headline.WSeg Headline.Frame CombX.Wrap Headline.PProc Headline.WSim Headline.Rebuild
variable {w : ℕ}
section gen
open Headline.WRelI Headline.WRelR3 Headline.GRun
variable (I : Inst.IPar w) (p : RPar w) (Q : WOL.Pub w) (srcs : ℕ → List ℕ) (T : ℕ) (L : List Trace)
  (ip : ℕ → ℕ)
theorem hypF0_gen (c j : ℕ) (hj : j < I.K) (hf : I.toA.full c j = true) (hK8 : 8 * I.K ≤ 2 ^ w)
    (hw : 990 < 2 ^ w) (hP : 0 < I.P0) (hK : 0 < I.K) (hcT : c < T) :
    HypF0 (withR I.toA p) (PbG I Q srcs) (bpG I T L ip) c j where
  hj := hj
  hjK := hj
  hf := hf
  full := fun _ => rfl
  hL8 := hK8
  hw := hw
  hP := hP
  hK := hK
  hcT := hcT
  lay := inst_layL' I p
  lvl := (fullR_bt I.K _ j hf).2.1
  csb := rfl
  cbase := rfl
theorem hypCR_gen (c : ℕ) (hA : AHyp I.toA c) (hP : 0 < I.P0) (hlv : I.P0 < 2 ^ I.lv)
    (hNP : I.bB + 3 * max (nEs (due I.P0) I.nE c) 1 ≤ I.NP) (hd : due I.P0 (c + 1) = true)
    (hg : GkC I.toA (bpG I T L ip) c) :
    HypCR (withR I.toA p) (PbG I Q srcs) (bpG I T L ip) c where
  ah := ahyp_withR p hA
  pI := rfl
  cD := by
    show cDs (due I.P0) c + 1 < 2 ^ I.lv
    rw [cDs_eq hP]
    have := Nat.mod_lt c hP; omega
  bB := le_rfl
  NPb := hNP
  due := hd
  Pdue := hd
  baseP := rfl
  sbP := rfl
  nI := rfl
  gk := hg
end gen
section inst
open Headline.WRelI Headline.WRelR Headline.WRelR3 Headline.HInst Headline.HBud Headline.RInst Headline.GRun
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem hcostI (T c j : ℕ) (hT : T ≤ 2 ^ w) (hcT : c < T) (hf : (aJ hX hC h).full c j = true) :
    ∃ Cb Ce : ℝ, OblivHT2.HTCostX (WInst.nW N lam (bt (KK N lam) (c / 2 ^ l0 lam) j)) (mS lam) (mS lam)
      (WInst.MW hX h (bt (KK N lam) (c / 2 ^ l0 lam) j)) (WInst.fW hX h (bt (KK N lam) (c / 2 ^ l0 lam) j))
      Cb ((aJ hX hC h).cC j) Ce ((aJ hX hC h).cSp j) := by
  have hfR : fullR (KK N lam) (c / 2 ^ l0 lam) j = true := hf
  obtain ⟨hb1, hbt, hbr⟩ := fullR_bt (KK N lam) _ j hfR
  have hXw := bt_lt T c j hT hcT hfR
  have hspec := ((Classical.choose_spec (Classical.choose_spec
    (hX w (nTv N lam j) lam h.hlam (nT_ge h j) (nT_le h j) h.hw))) _ hXw).2.1
  refine ⟨2 ^ 1140 * (nTv N lam j : ℝ) * (1 + (Nat.clog 2 (nTv N lam j) : ℝ) / (Nat.log 2 lam : ℝ) ^ 2),
    2 ^ 1140 * (nTv N lam j : ℝ) * (1 + (Nat.clog 2 (nTv N lam j) : ℝ) / (Nat.log 2 lam : ℝ) ^ 2), ?_⟩
  show OblivHT2.HTCostX (nTv N lam (tgt (KK N lam) (bt (KK N lam) (c / 2 ^ l0 lam) j))) (mS lam) (mS lam)
    (if bt (KK N lam) (c / 2 ^ l0 lam) j < 2 ^ w then
      Mlv hX h (tgt (KK N lam) (bt (KK N lam) (c / 2 ^ l0 lam) j)) (bt (KK N lam) (c / 2 ^ l0 lam) j)
      else Headline.WHyb.haltM)
    (fCv hX h (tgt (KK N lam) (bt (KK N lam) (c / 2 ^ l0 lam) j)))
    (2 ^ 1140 * (nTv N lam j : ℝ) * (1 + (Nat.clog 2 (nTv N lam j) : ℝ) / (Nat.log 2 lam : ℝ) ^ 2))
    ((cCLv j : ℕ) : ℝ)
    (2 ^ 1140 * (nTv N lam j : ℝ) * (1 + (Nat.clog 2 (nTv N lam j) : ℝ) / (Nat.log 2 lam : ℝ) ^ 2)) (cSpv N lam j)
  rw [if_pos hXw, hbt]
  have e : ((cCLv j : ℕ) : ℝ) = (2 : ℝ) ^ 1140 := by rw [cCLv, Nat.cast_pow, Nat.cast_ofNat]
  rw [e]
  exact htcost_sp hspec (sp_le j)
theorem levRI (Q : WOL.Pub w) (T : ℕ) (L : List Trace) (hT : T ≤ 2 ^ w) (c : ℕ) (hcT : c < T)
    (hd : due (2 ^ l0 lam) (c + 1) = true) (j : ℕ) (hj : j < (aJ hX hC h).L) :
    LevR (m₁ := mS lam) (m₂ := mS lam) (withR (aJ hX hC h) (pJ hX hC h)) (PbI hX hC h Q) (bpI hX hC h T L)
      (WInst.nW N lam) (WInst.MW hX h) (WInst.fW hX h) c j (xlR (KK N lam) ((c + 1) / 2 ^ l0 lam)) where
  emp := fun hf => hf
  F0 := fun hf => hypF0_gen (hJ hX hC h) (pJ hX hC h) Q (srcsI hX hC h) T L (ipI hX hC h) c j hj hf (K_le_N h)
    (w990 h) (by rw [P0_eq]; exact P0_pos) (K_pos h) hcT
  ext := fun hf => by
    have hfR : fullR (KK N lam) (c / 2 ^ l0 lam) j = true := hf
    exact Headline.WRelR2.extIf_due (Lab := WOL.WLab) (P0 := 2 ^ l0 lam) (K := KK N lam) T P0_pos (K_pos h) hd hfR
  src := fun hf hx => by
    have hfR : fullR (KK N lam) (c / 2 ^ l0 lam) j = true := hf
    show bt (KK N lam) (c / 2 ^ l0 lam) j ∈ (PbG (hJ hX hC h) Q (srcsI hX hC h)).srcs c
    rw [PbG_srcs]
    exact (bt_mem_srcsI hX hC h c j hj hfR).2 ⟨hd, hx⟩
  nsrc := fun hf hx hm => by
    have hfR : fullR (KK N lam) (c / 2 ^ l0 lam) j = true := hf
    change bt (KK N lam) (c / 2 ^ l0 lam) j ∈ (PbG (hJ hX hC h) Q (srcsI hX hC h)).srcs c at hm
    rw [PbG_srcs] at hm
    have := ((bt_mem_srcsI hX hC h c j hj hfR).1 hm).2
    rw [hx] at this; exact Bool.false_ne_true this
  cost := fun hf => hcostI hX hC h T c j hT hcT hf
end inst
end Headline.WRelR4
end
section
set_option autoImplicit false
namespace Headline.WRelR6
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.PRun Headline.WIdeal Headline.WRel Headline.Access Headline.Rebuild Headline.WRelR5
variable {w : ℕ}
section frame
theorem mrgN_out (a : APar w) (p : RPar w) (c' : ℕ) (m0 : Mem w) (mem3 : ℕ → Mem w) (y : ℕ) :
    ∀ k, (∀ j < k, p.xl c' j = true → y < a.cbase j ∨ a.cbase j + a.cSp j ≤ y) → mrgN a p c' m0 mem3 k y = m0 y
  | 0, _ => rfl
  | k + 1, h => by
    have ih := mrgN_out a p c' m0 mem3 y k (fun j hj hx => h j (by omega) hx)
    simp only [mrgN]
    split_ifs with hx
    · simp only [merge]
      rw [if_neg (by have := h k (by omega) hx; omega)]; exact ih
    · exact ih
end frame
end Headline.WRelR6
end
section
set_option autoImplicit false
namespace Headline.WRelR7
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.PRun Headline.WIdeal Headline.WRel Headline.Access Headline.Rebuild Headline.WRelF Headline.WOram Headline.WSched Headline.HSched Headline.DView Headline.Contr Headline.WMark Headline.WDoom Headline.WSeg Headline.WSim Headline.WRelR3 Headline.WRelGM Headline.WRelR5
variable {w : ℕ}
section bld
theorem arr_congr (m m' : Mem w) (base len : ℕ) (h : ∀ y, base ≤ y → y < base + 3 * len → m' y = m y) :
    arr m' base len = arr m base len := by
  unfold arr
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  funext k
  simp only [entAt]
  exact h _ (by omega) (by have := k.isLt; omega)
end bld
end Headline.WRelR7
end
section
set_option autoImplicit false
namespace Headline.WRelR10
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.WRelI Headline.WRelR Headline.WRelQ Headline.Access Headline.Rebuild Headline.HInst Headline.HBud Headline.RInst Headline.GRun
theorem trAg_withR {w : ℕ} (a : APar w) (p : RPar w) : trAg (withR a p) p = trAg a p := by
  funext c; unfold trAg trXL trXC xlv; rfl
section img
open Headline.Dict Headline.Contr Headline.CCall
variable {w m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (R : Contr.RCon a p m₁ m₂)
theorem img_gen (c' lv cD bB nE : ℕ) (hlv : R.lvD = lv) (hcD : R.cD c' = cD) (hxB : R.xB = bB)
    (hnE : R.nEo c' = nE) (hxa : p.xa0 = 0) (hsb : a.sbP + 990 ≤ p.xout) (hfit : bB + 3 * nE ≤ p.nX)
    (hlA : lA lv ≤ bB) (mL : Mem w) (V : List (Ent w)) (rr : Regs w 1021) (m : Mem w)
    (hR : Rep mL lv cD bB nE (V ++ arr mL bB nE)) :
    arr (svMem a.sbP rr (WRelR5.wrX m mL p.xa0 p.xout 0 p.nX) 990) (p.xout + R.xB) (R.nEo c') = arr mL bB nE ∧
      ∀ k, (vImg a p R c' (svMem a.sbP rr (WRelR5.wrX m mL p.xa0 p.xout 0 p.nX) 990)).find? (fk k) =
        (V ++ arr mL bB nE).find? (fk k) := by
  have hcell : ∀ b, b < p.nX → svMem a.sbP rr (WRelR5.wrX m mL p.xa0 p.xout 0 p.nX) 990 (p.xout + b) = mL b := by
    intro b hb
    unfold svMem WRelR5.wrX
    rw [if_neg (by omega), if_pos (by omega), hxa]
    congr 1; omega
  refine ⟨?_, fun k => ?_⟩
  · rw [hxB, hnE]
    unfold arr
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range] at hj
    funext q
    unfold entAt
    have := hcell (bB + 3 * j + q) (by have := q.isLt; omega)
    rw [← this]; congr 1; omega
  · have hcell' := hcell
    rw [hxa] at hcell'
    rw [← hR.2 k]
    unfold vImg dview
    rw [hlv, hcD, hxB, hnE, hxa, Nat.zero_add]
    congr 2
    · refine viewL_congr _ _ _ fun j _ hj x h1 h2 => ?_
      have h3 : sA j ≤ lA lv := sA_le_lA (by omega)
      show svMem a.sbP rr (WRelR5.wrX m mL 0 p.xout 0 p.nX) 990 (p.xout + x - 0) = mL x
      rw [Nat.sub_zero]; exact hcell' x (by omega)
    · refine WRelR7.arr_congr _ _ _ _ fun y h1 h2 => ?_
      show svMem a.sbP rr (WRelR5.wrX m mL 0 p.xout 0 p.nX) 990 (p.xout + y - 0) = mL y
      rw [Nat.sub_zero]; exact hcell' y (by omega)
end img
section rwg
variable {w : ℕ} (I : Inst.IPar w) (nT : ℕ → ℕ) (n2 m₁ m₂ : ℕ) (hC : AccC)
noncomputable def RWg (hR : RHy I nT n2 m₁ m₂) :
    Contr.RCon (withR (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR) (mkI I nT n2 m₁ m₂ hC).toR m₁ m₂ :=
  { rcon hC hR with }
end rwg
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem P0pos : 0 < (hJ hX hC h).P0 := by rw [P0_eq]; exact P0_pos
theorem hbtI (T : ℕ) (L : List Trace) (c : ℕ) :
    ∀ j j', j < (withR (aJ hX hC h) (pJ hX hC h)).L → j' < (withR (aJ hX hC h) (pJ hX hC h)).L →
      (withR (aJ hX hC h) (pJ hX hC h)).full c j = true → (withR (aJ hX hC h) (pJ hX hC h)).full c j' = true →
      bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) j = bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) j' →
      j = j' :=
  fun _ _ _ _ hf hf' he => bt_inj hf hf' he
theorem hneI (T : ℕ) (L : List Trace) {c : ℕ} (hd : due (2 ^ l0 lam) (c + 1) = true) :
    ∀ j < (withR (aJ hX hC h) (pJ hX hC h)).L, (withR (aJ hX hC h) (pJ hX hC h)).full c j = true →
      bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) j ≠ (c + 1) / (bpI hX hC h T L).P0 := by
  intro j _ hf
  have hfR : fullR (KK N lam) (c / 2 ^ l0 lam) j = true := hf
  have h1 := (fullR_bt (KK N lam) _ j hfR).2.2
  show bt (KK N lam) (c / 2 ^ l0 lam) j ≠ (c + 1) / 2 ^ l0 lam
  rw [divJ hd]; omega
theorem hsrcI (Q : WOL.Pub w) {c : ℕ} (hd : due (2 ^ l0 lam) (c + 1) = true) (T : ℕ) (L : List Trace) :
    (PbI hX hC h Q).srcs c = (xlv (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) (c + 1)).map
      fun j => bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) j := by
  rw [PbG_srcs, srcsI_due hX hC h c hd, WInst.xsW_eq]
  show List.map (bt (KK N lam) ((c + 1) / 2 ^ l0 lam - 1)) (WNoOv.xs (KK N lam) ((c + 1) / 2 ^ l0 lam)) =
    List.map (fun j => bt (KK N lam) (c / 2 ^ l0 lam) j)
      ((List.range (KK N lam)).filter fun j => xlR (KK N lam) ((c + 1) / 2 ^ l0 lam) j)
  rw [divJ hd, Nat.add_sub_cancel]
  rfl
noncomputable abbrev RJ : Contr.RCon (aJ hX hC h) (pJ hX hC h) (mS lam) (mS lam) :=
  rcon hC (rhy hX hC h (budP w N lam) (budP w N lam) (budP w N lam) cCLv (cCBv N lam) (cCBv N lam))
noncomputable def RW : Contr.RCon (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) (mS lam) (mS lam) :=
  RWg (HBud.bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC
    (rhy hX hC h (budP w N lam) (budP w N lam) (budP w N lam) cCLv (cCBv N lam) (cCBv N lam))
theorem l0_pos : 2 ≤ 2 ^ l0 lam := by
  have : 1 ≤ l0 lam := by unfold l0; omega
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ l0 lam := Nat.pow_le_pow_right (by norm_num) this
theorem X_lt (T : ℕ) (hT : T ≤ 2 ^ w) {c : ℕ} (hcT : c < T) : (c + 1) / 2 ^ l0 lam < 2 ^ w := by
  have h2 := l0_pos (lam := lam)
  have : (c + 1) / 2 ^ l0 lam < c + 1 := Nat.div_lt_self (by omega) (by omega)
  omega
theorem X_pos {c : ℕ} (hd : due (2 ^ l0 lam) (c + 1) = true) : 0 < (c + 1) / 2 ^ l0 lam := by
  rw [divJ hd]; exact Nat.succ_pos _
theorem hMB (T : ℕ) (hT : T ≤ 2 ^ w) {c : ℕ} (hcT : c < T) (hd : due (2 ^ l0 lam) (c + 1) = true) :
    WInst.MW hX h ((c + 1) / 2 ^ l0 lam) = (cBld (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) (c + 1)).M := by
  have hXw := X_lt (lam := lam) T hT hcT
  have hb := bt_build (P0 := 2 ^ l0 lam) (K := KK N lam) P0_pos hd
  show (if (c + 1) / 2 ^ l0 lam < 2 ^ w then
      Mlv hX h (tgt (KK N lam) ((c + 1) / 2 ^ l0 lam)) ((c + 1) / 2 ^ l0 lam) else Headline.WHyb.haltM) =
    Mlv hX h (tj (2 ^ l0 lam) (KK N lam) (c + 1))
      (bt (KK N lam) ((c + 1) / 2 ^ l0 lam) (tj (2 ^ l0 lam) (KK N lam) (c + 1)))
  rw [if_pos hXw, hb]
  rfl
theorem hfuB {c : ℕ} :
    WInst.fW hX h ((c + 1) / 2 ^ l0 lam) = fBv hX h ((pJ hX hC h).tj (c + 1)) := by
  have hK := K_pos h
  show fCv hX h (tgt (KK N lam) ((c + 1) / 2 ^ l0 lam)) =
    (if tgt (KK N lam) ((c + 1) / 2 ^ l0 lam) < KK N lam then fCv hX h (tgt (KK N lam) ((c + 1) / 2 ^ l0 lam)) else 0)
  rw [if_pos (tgt_lt hK _)]
theorem hypBI (T : ℕ) (L : List Trace) {c : ℕ} (hd : due (2 ^ l0 lam) (c + 1) = true) :
    WRelR7.HypB (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) (RW hX hC h) (PbI hX hC h (QI hX hC h))
      (bpI hX hC h T L) c where
  hw := w990 h
  X0 := X_pos hd
  lay := inst_layL' _ _
  d2 := by
    intro y _ hy
    left
    have e1 := zone_end (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC
    have e2 := (hJ hX hC h).cOff_ge ((pJ hX hC h).tj (c + 1))
    have e3 : (RW hX hC h).d2 + 3 * (RW hX hC h).n2 (c + 1) ≤ aQb (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) := by
      show aD2 (bI hX hC h) (n2v N lam) (mS lam) (mS lam) + 3 * n2v N lam ≤ _
      unfold aQb aWb aD1 aW1; omega
    show y < (hJ hX hC h).cOff ((pJ hX hC h).tj (c + 1))
    have e4 : (hJ hX hC h).zb + (hJ hX hC h).Z =
        aQb (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) +
          qS (bI hX hC h) (nTv N lam) (n2v N lam + mS lam + mS lam) := e1
    omega
  hne := hneI hX hC h T L hd
  bpre := rfl
  bpost := PbQ_bpost hX hC h _
  cbase := rfl
end inst
section gen
variable {w : ℕ} (I : Inst.IPar w) (nT : ℕ → ℕ) (n2 m₁ m₂ : ℕ) (hC : AccC)
theorem frC_gen (c : ℕ) (v : OblivCircuit.Circuit.Tape ((mkI I nT n2 m₁ m₂ hC).toR.cC c)) (m : Mem w) (y : ℕ)
    (hy : aQb I nT n2 m₁ m₂ + qS I nT (n2 + m₁ + m₂) ≤ y) :
    OblivCircuit.Circuit.run ((mkI I nT n2 m₁ m₂ hC).toR.cC c) v m y = m y := by
  obtain ⟨tp, e⟩ := CircC.run_cC (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR nT (fun _ => n2)
    (aD2 I n2 m₁ m₂) (cC_eq I nT n2 m₁ m₂ hC) c v m
  rw [e]
  refine (CircC.cCc_run _ _ _ _ _ _ _ (clay (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) hC c)
    m tp).1 y (Or.inr ?_)
  have es : (mkI I nT n2 m₁ m₂ hC).toR.src = I.zb + I.nX := rfl
  rw [es]; unfold aQb aWb aD1 aW1 aD2 at hy; omega
theorem zone_lt_gen (j : ℕ) :
    aQb I nT n2 m₁ m₂ + qS I nT (n2 + m₁ + m₂) ≤ (mkI I nT n2 m₁ m₂ hC).cOff j := by
  rw [← zone_end I nT n2 m₁ m₂ hC]
  exact (mkI I nT n2 m₁ m₂ hC).cOff_ge j
theorem due_gen (p : RPar w) (c : ℕ) : (withR I.toA p).due c = due I.P0 c := rfl
theorem nEf_gen (T : ℕ) (L : List Trace) (ip : ℕ → ℕ) (c : ℕ) (hd : due I.P0 (c + 1) = true) :
    (bpG I T L ip).nEf (c + 1) = I.nE (c + 1) := by
  show nEs (due I.P0) I.nE (c + 1) = _
  rw [nEs, if_pos hd]
theorem cDf_gen (T : ℕ) (L : List Trace) (ip : ℕ → ℕ) (c : ℕ) (hP : 0 < I.P0) (hd : due I.P0 (c + 1) = true) :
    (bpG I T L ip).cDf (c + 1) = 0 := by
  show cDs (due I.P0) (c + 1) = 0
  rw [cDs_eq hP]
  simp only [due, decide_eq_true_eq] at hd
  exact hd.2
theorem cA_hi (hR : RHy I nT n2 m₁ m₂) (c : ℕ) :
    ∀ g ∈ (mkI I nT n2 m₁ m₂ hC).toR.cA c, ∀ i, g.addr i < aWb I n2 m₁ m₂ := by
  intro g hg i
  have hx := hR.hxn
  have hn : (vAI I nT n2 m₁ m₂ c).length + 1 ≤ nV I (n2 + m₁ + m₂) := n1_le I nT n2 m₁ m₂ c
  rcases List.mem_append.1 hg with hg | hg
  · rcases CircAS.addr_cA2s _ _ _ _ _ _ _ _ g hg i with h1 | ⟨b, hb, h1⟩
    · simp only [aWb, aD1, aW1, aD2] at h1 ⊢; omega
    · have := (vAI_bound I nT n2 m₁ m₂ c b hb).2
      simp only [aWb, aD1, aW1, aD2]; omega
  · rcases CircA1.addr_cA1c _ _ _ _ g hg i with h1 | h1 | ⟨b, hb, h1⟩
    · simp only [aWb, aD1, aW1, aD2] at h1 ⊢; omega
    · simp only [aWb, aD1, aW1, aD2] at h1 ⊢; omega
    · have := vAI_bound I nT n2 m₁ m₂ c b hb
      simp only [aWb, aD1, aW1, aD2]; omega
theorem frA_gen (hR : RHy I nT n2 m₁ m₂) (c : ℕ) (t : OblivCircuit.Circuit.Tape ((mkI I nT n2 m₁ m₂ hC).toR.cA c))
    (m : Mem w) (y : ℕ) (hy : aQb I nT n2 m₁ m₂ ≤ y) :
    OblivCircuit.Circuit.run ((mkI I nT n2 m₁ m₂ hC).toR.cA c) t m y = m y := by
  refine (PRun.run_frame (fun a => aQb I nT n2 m₁ m₂ ≤ a) _ (fun g hg i hi => ?_) t m m (fun _ _ => rfl)).2 y hy
  have h1 := cA_hi I nT n2 m₁ m₂ hC hR c g hg i
  have : aWb I n2 m₁ m₂ ≤ aQb I nT n2 m₁ m₂ := by unfold aQb; omega
  omega
theorem lev_out_gen (j y : ℕ) (hy : (mkI I nT n2 m₁ m₂ hC).cOff j ≤ y) :
    (y < (mkI I nT n2 m₁ m₂ hC).toR.xout ∨ (mkI I nT n2 m₁ m₂ hC).toR.xout + (mkI I nT n2 m₁ m₂ hC).toR.nX ≤ y) ∧
      (y < (mkI I nT n2 m₁ m₂ hC).toA.sbP ∨ (mkI I nT n2 m₁ m₂ hC).toA.sbP + 990 ≤ y) ∧
      aQb I nT n2 m₁ m₂ ≤ y := by
  have hz := zone_lt_gen I nT n2 m₁ m₂ hC j
  have e1 : (mkI I nT n2 m₁ m₂ hC).toR.xout = I.zb := rfl
  have e2 : (mkI I nT n2 m₁ m₂ hC).toR.nX = I.nX := rfl
  have e3 : (mkI I nT n2 m₁ m₂ hC).toA.sbP = I.SpP := rfl
  have e4 : I.zb = I.SpP + 990 := rfl
  rw [e1, e2, e3]
  simp only [aQb, aWb, aD1, aW1, aD2] at hz ⊢
  omega
theorem lev_disj_gen {j l y z : ℕ} (hjl : j ≠ l) (hy1 : (mkI I nT n2 m₁ m₂ hC).cOff j ≤ y)
    (hy2 : y < (mkI I nT n2 m₁ m₂ hC).cOff j + 990 + I.cSp j)
    (hz1 : (mkI I nT n2 m₁ m₂ hC).cOff l ≤ z) (hz2 : z < (mkI I nT n2 m₁ m₂ hC).cOff l + 990 + I.cSp l) : z ≠ y := by
  rcases Nat.lt_or_gt_of_ne hjl with h1 | h1
  · have := (mkI I nT n2 m₁ m₂ hC).cOff_mono h1
    have e : (mkI I nT n2 m₁ m₂ hC).cSp j = I.cSp j := rfl
    omega
  · have := (mkI I nT n2 m₁ m₂ hC).cOff_mono h1
    have e : (mkI I nT n2 m₁ m₂ hC).cSp l = I.cSp l := rfl
    omega
theorem frB_gen (hR : RHy I nT n2 m₁ m₂) (c : ℕ) (t : OblivCircuit.Circuit.Tape ((mkI I nT n2 m₁ m₂ hC).toR.cB c))
    (m : Mem w) (j y : ℕ) (hx : (mkI I nT n2 m₁ m₂ hC).toR.xl c j = false)
    (hjt : j ≠ (mkI I nT n2 m₁ m₂ hC).toR.tj c) (hy1 : (mkI I nT n2 m₁ m₂ hC).cOff j ≤ y)
    (hy2 : y < (mkI I nT n2 m₁ m₂ hC).cOff j + 990 + I.cSp j) :
    OblivCircuit.Circuit.run ((mkI I nT n2 m₁ m₂ hC).toR.cB c) t m y = m y := by
  refine (PRun.run_frame (fun a => a = y) _ (fun g hg i hi => ?_) t m m (fun _ _ => rfl)).2 y rfl
  rw [cB_eq] at hg
  have hL := bsl hC hR c
  have hq := bq_le (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) hC hR c
  have hz := zone_lt_gen I nT n2 m₁ m₂ hC j
  have hW : aWb I n2 m₁ m₂ = aD1 I n2 m₁ m₂ + 3 * nV I (n2 + m₁ + m₂) := rfl
  have hQ : aQb I nT n2 m₁ m₂ = aWb I n2 m₁ m₂ + 3 * nBA I nT (n2 + m₁ + m₂) := rfl
  have hcb : ∀ l, (mkI I nT n2 m₁ m₂ hC).toA.cbase l = (mkI I nT n2 m₁ m₂ hC).cOff l + 990 := fun _ => rfl
  have hcs : ∀ l, (mkI I nT n2 m₁ m₂ hC).toA.cSp l = I.cSp l := fun _ => rfl
  rcases CircBS.addr_cBs _ _ _ _ _ _ _ _ _ _ _ _ hL.hS hL.hnT hL.hrz hL.hTs g hg i with ⟨j', h1⟩ | h1 | h1 | h1
  · revert h1
    refine Fin.cases ?_ (fun t' => ?_) j'
    · simp only [CircBS.blk_zero]; intro h1
      have : aD1 I n2 m₁ m₂ + 3 * nV I (n2 + m₁ + m₂) ≤ aQb I nT n2 m₁ m₂ := by omega
      omega
    · simp only [CircBS.blk_succ]; intro h1
      have hm := List.get_mem (xsI I nT n2 m₁ m₂ hC c) t'
      simp only [xsI, CircBS.xsF, List.mem_filter, List.mem_range] at hm
      have hne : j ≠ (xsI I nT n2 m₁ m₂ hC c).get t' := fun e => by
        rw [e] at hx; exact Bool.false_ne_true (hx.symm.trans hm.2)
      rw [hcb] at h1
      exact lev_disj_gen I nT n2 m₁ m₂ hC hne hy1 hy2 (le_trans (Nat.le_add_right _ 990) h1.1) h1.2 hi
  · have := sz_le (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) hC c
    omega
  · omega
  · rw [hcb, hcs] at h1
    exact lev_disj_gen I nT n2 m₁ m₂ hC hjt hy1 hy2 (by omega) (by omega) hi
theorem hD2_gen (hR : RHy I nT n2 m₁ m₂) (c : ℕ) (vB : OblivCircuit.Circuit.Tape ((mkI I nT n2 m₁ m₂ hC).toR.cB c))
    (m : Mem w) (mem3 : ℕ → Mem w) :
    Headline.Dict.arr (OblivCircuit.Circuit.run ((mkI I nT n2 m₁ m₂ hC).toR.cB c) vB
        (WRelR6.mrgN (withR (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR) (mkI I nT n2 m₁ m₂ hC).toR c m mem3
          (mkI I nT n2 m₁ m₂ hC).toA.L))
      (aD2 I n2 m₁ m₂) n2 = Headline.Dict.arr m (aD2 I n2 m₁ m₂) n2 := by
  refine WRelR7.arr_congr _ _ _ _ fun y _ hy2 => ?_
  have hyD : y < aD1 I n2 m₁ m₂ := by simp only [aD1, aW1] at hy2 ⊢; omega
  rw [(PRun.run_frame (fun a => a < aD1 I n2 m₁ m₂) _ (fun g hg i hi => by
      have := cB_addr (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) hC hR c g hg i; omega) vB _ _ (fun _ _ => rfl)).2 y hyD]
  refine WRelR6.mrgN_out _ _ _ _ _ _ _ fun j _ _ => Or.inl ?_
  have hz := zone_lt_gen I nT n2 m₁ m₂ hC j
  have e : (withR (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR).cbase j =
      (mkI I nT n2 m₁ m₂ hC).cOff j + 990 := rfl
  rw [e]; simp only [aQb, aWb, aD1, aW1] at hz hyD; omega
theorem hImg_gen (hR : RHy I nT n2 m₁ m₂) (T : ℕ) (L : List Trace)
    (ip : ℕ → ℕ) (c : ℕ) :
    ∀ (mL : Mem w) (V : List (Dict.Ent w)) (rr : Regs w 1021) (m : Mem w),
      Dict.Rep mL (bpG (mkI I nT n2 m₁ m₂ hC) T L ip).lv ((bpG (mkI I nT n2 m₁ m₂ hC) T L ip).cDf c + 1)
        (bpG (mkI I nT n2 m₁ m₂ hC) T L ip).bB ((bpG (mkI I nT n2 m₁ m₂ hC) T L ip).nEf c)
        (V ++ Dict.arr mL (bpG (mkI I nT n2 m₁ m₂ hC) T L ip).bB ((bpG (mkI I nT n2 m₁ m₂ hC) T L ip).nEf c)) →
      (∀ e ∈ V, Access.tagSt (e 1) = 0) →
      Dict.arr (CCall.svMem (withR (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR).sbP rr
          (WRelR5.wrX m mL (mkI I nT n2 m₁ m₂ hC).toR.xa0 (mkI I nT n2 m₁ m₂ hC).toR.xout 0
            (mkI I nT n2 m₁ m₂ hC).toR.nX) 990)
          ((mkI I nT n2 m₁ m₂ hC).toR.xout + (RWg I nT n2 m₁ m₂ hC hR).xB) ((RWg I nT n2 m₁ m₂ hC hR).nEo (c + 1)) =
        Dict.arr mL (bpG (mkI I nT n2 m₁ m₂ hC) T L ip).bB ((bpG (mkI I nT n2 m₁ m₂ hC) T L ip).nEf c) ∧
      ∀ k, (Contr.vImg (withR (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR) (mkI I nT n2 m₁ m₂ hC).toR
          (RWg I nT n2 m₁ m₂ hC hR) (c + 1)
          (CCall.svMem (withR (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR).sbP rr
            (WRelR5.wrX m mL (mkI I nT n2 m₁ m₂ hC).toR.xa0 (mkI I nT n2 m₁ m₂ hC).toR.xout 0
              (mkI I nT n2 m₁ m₂ hC).toR.nX) 990)).find? (Dict.fk k) =
        (V ++ Dict.arr mL (bpG (mkI I nT n2 m₁ m₂ hC) T L ip).bB
          ((bpG (mkI I nT n2 m₁ m₂ hC) T L ip).nEf c)).find? (Dict.fk k) := by
  intro mL V rr m hRp _
  have hnEo : (RWg I nT n2 m₁ m₂ hC hR).nEo (c + 1) = (bpG (mkI I nT n2 m₁ m₂ hC) T L ip).nEf c := by
    show nEs (due I.P0) (fun _ => n2 + m₁ + m₂) (c + 1 - 1) = nEs (due I.P0) (fun _ => n2 + m₁ + m₂) c
    rfl
  have hx := hR.hxn
  have hle : (bpG (mkI I nT n2 m₁ m₂ hC) T L ip).nEf c ≤ n2 + m₁ + m₂ := by
    rw [← hnEo]; exact RInst.nEs_le _ _ c
  refine img_gen _ _ (RWg I nT n2 m₁ m₂ hC hR) (c + 1) _ _ _ _ rfl rfl rfl hnEo rfl (le_of_eq rfl) ?_
    (lA_bB I) mL V rr m hRp
  show I.bB + 3 * _ ≤ I.nX
  omega
end gen
section inst2
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem schedW : Contr.Sched (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) :=
  sched_of (P0 := (hJ hX hC h).P0) (K := (hJ hX hC h).K) (P0pos hX hC h) (K_pos h) (K_le_N h) _ _ rfl rfl rfl rfl rfl
theorem frCI (c : ℕ) (v : OblivCircuit.Circuit.Tape ((pJ hX hC h).cC (c + 1))) :
    ∀ j < (withR (aJ hX hC h) (pJ hX hC h)).L, ∀ y, (withR (aJ hX hC h) (pJ hX hC h)).csb j ≤ y →
      y < (withR (aJ hX hC h) (pJ hX hC h)).cbase j + (withR (aJ hX hC h) (pJ hX hC h)).cSp j → ∀ m : Mem w,
      OblivCircuit.Circuit.run ((pJ hX hC h).cC (c + 1)) v m y = m y := fun j _ y hy _ m =>
  frC_gen (HBud.bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC (c + 1) v m y
    ((zone_lt_gen (HBud.bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC j).trans hy)
theorem ipI_mono {i j : ℕ} (hij : i ≤ j) : ipI hX hC h i ≤ ipI hX hC h j :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hij)
theorem ipS_le (T : ℕ) {c : ℕ} (hcT : c < T) :
    ipI hX hC h (c + 1) ≤ ipI hX hC h T ∧ ipI hX hC h (c + 1) ≤ RqP N lam (c + 1) := by
  refine ⟨ipI_mono hX hC h (by omega), ?_⟩
  have := ip_le_RqP hX hC h (c + 1)
  omega
theorem dueJ {c : ℕ} (hd : due (2 ^ l0 lam) (c + 1) = true) :
    due (hJ hX hC h).P0 (c + 1) = true := by rw [P0_eq]; exact hd
theorem hypDI (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam) {Sim : ℕ → PMF (List Trace)}
    (B : Adversary w (NPv N lam)) (T : ℕ) (hT : T ≤ 2 ^ w)
    (hS : Close (realExp (MPv hC h) (fPv hC h) B (ipI hX hC h T)) (idealExp Sim B (ipI hX hC h T)) 0)
    (L : List Trace) (hL : L ∈ (Sim (ipI hX hC h T)).support)
    {c : ℕ} (hcT : c < T) (hd : due (2 ^ l0 lam) (c + 1) = true)
    (v : OblivCircuit.Circuit.Tape ((pJ hX hC h).cC (c + 1))) :
    WRelR8.HypD (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) (RW hX hC h) (PbI hX hC h (QI hX hC h))
      (bpI hX hC h T L) (WInst.nW N lam) c v where
  hw := w990 h
  hS := schedW hX hC h
  due := (due_gen (hJ hX hC h) (pJ hX hC h) (c + 1)).trans (dueJ hX hC h hd)
  P0d := by
    have := dueJ hX hC h hd
    simp only [due, decide_eq_true_eq] at this
    exact this.2
  p0 := rfl
  lay := inst_layL' _ _
  btS := fun j _ _ _ hj => by
    have e := bt_reb (P0 := (hJ hX hC h).P0) (K := (hJ hX hC h).K) (P0pos hX hC h) (dueJ hX hC h hd) hj
    rw [Nat.add_sub_cancel] at e
    exact e
  btT := bt_build (P0 := (hJ hX hC h).P0) (K := (hJ hX hC h).K) (P0pos hX hC h) (dueJ hX hC h hd)
  btle := fun j _ hf => (fullR_bt _ _ j hf).2.2
  nT := rfl
  stSp := by
    show 3 * nTv N lam _ + 3 * mS lam + 3 * mS lam ≤ cSpv N lam _
    unfold cSpv; omega
  frC := frCI hX hC h c v
  bB := rfl
  nE := (nEf_gen (hJ hX hC h) T L (ipI hX hC h) c (dueJ hX hC h hd)).trans
    ((congrFun (nE_eq hX hC h) (c + 1)).trans rfl)
  cD := cDf_gen (hJ hX hC h) T L (ipI hX hC h) c (P0pos hX hC h) (dueJ hX hC h hd)
  hA := fun l hl => by
    have e1 : (pJ hX hC h).nB (c + 1) = 3 * EE N lam := rfl
    have e2 : (withR (aJ hX hC h) (pJ hX hC h)).NP = (hJ hX hC h).bB + 3 * EE N lam := NP_eq hX hC h
    have e3 : (pJ hX hC h).bB = (hJ hX hC h).bB := rfl
    rw [e2, e3]; rw [e1] at hl; omega
  nB := rfl
  hnBw := (rhyp_all hX hC h (c + 1)).hnB
  ipS := ipI_succ_due hX hC h c (ahyp_all hX hC h c (c_lt h T c hT hcT)) hd
  trD := rfl
  gk := by
    have hA := ahyp_all hX hC h c (c_lt h T c hT hcT)
    have e := ipI_succ_due hX hC h c hA hd
    obtain ⟨h1, h2⟩ := ipS_le hX hC h T hcT
    have g := gokT_blk hC h ht B _ hS L hL
      (ipI hX hC h c + Dict.cnt ((aJ hX hC h).pL c) + Dict.cnt ((aJ hX hC h).pI c) + nAI (N := N) (lam := lam) c)
      (nBI (N := N) (lam := lam) c) (c + 1) (by omega) (by omega) (by omega)
    exact g
noncomputable def Cbx (l : ℕ) : ℝ :=
  2 ^ 1140 * (nTv N lam l : ℝ) * (1 + (Nat.clog 2 (nTv N lam l) : ℝ) / (Nat.log 2 lam : ℝ) ^ 2)
theorem htcX (X : ℕ) (hXw : X < 2 ^ w) :
    OblivHT2.HTCostX (WInst.nW N lam X) (mS lam) (mS lam) (WInst.MW hX h X) (WInst.fW hX h X)
      (Cbx (N := N) (lam := lam) (tgt (KK N lam) X)) ((cCLv (tgt (KK N lam) X) : ℕ) : ℝ)
      (Cbx (N := N) (lam := lam) (tgt (KK N lam) X)) (cSpv N lam (tgt (KK N lam) X)) := by
  have hspec := ((Classical.choose_spec (Classical.choose_spec
    (hX w (nTv N lam (tgt (KK N lam) X)) lam h.hlam (nT_ge h _) (nT_le h _) h.hw))) _ hXw).2.1
  show OblivHT2.HTCostX (nTv N lam (tgt (KK N lam) X)) (mS lam) (mS lam)
    (if X < 2 ^ w then Mlv hX h (tgt (KK N lam) X) X else Headline.WHyb.haltM)
    (fCv hX h (tgt (KK N lam) X)) _ _ _ _
  rw [if_pos hXw]
  have e : ((cCLv (tgt (KK N lam) X) : ℕ) : ℝ) = (2 : ℝ) ^ 1140 := by rw [cCLv, Nat.cast_pow, Nat.cast_ofNat]
  rw [e]
  exact htcost_sp hspec (sp_le (N := N) (lam := lam) _)
theorem hcostE (T : ℕ) (L : List Trace) (hT : T ≤ 2 ^ w) {c : ℕ} (hcT : c < T) (xe : ℕ → Bool) :
    ∀ j < (withR (aJ hX hC h) (pJ hX hC h)).L, (withR (aJ hX hC h) (pJ hX hC h)).full c j = true → xe j = true →
      ∃ (Cb Cl Ce : ℝ) (Sp : ℕ),
        OblivHT2.HTCostX (WInst.nW N lam (bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) j)) (mS lam) (mS lam)
          (WInst.MW hX h (bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) j))
          (WInst.fW hX h (bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) j)) Cb Cl Ce Sp ∧
        Ce ≤ ((pJ hX hC h).cCE j : ℝ) ∧ Sp ≤ (withR (aJ hX hC h) (pJ hX hC h)).cSp j := by
  intro j _ hf _
  have hfR : fullR (KK N lam) (c / 2 ^ l0 lam) j = true := hf
  have hbt := (fullR_bt (KK N lam) _ j hfR).2.1
  have hXw := WRelR4.bt_lt T c j hT hcT hfR
  have hc := htcX hX h _ hXw
  refine ⟨_, _, _, _, hc, ?_, ?_⟩
  · show Cbx (N := N) (lam := lam) (tgt (KK N lam) (bt (KK N lam) (c / 2 ^ l0 lam) j)) ≤ (cCBv N lam j : ℝ)
    rw [hbt]; exact cCB_ge N lam j
  · show cSpv N lam (tgt (KK N lam) (bt (KK N lam) (c / 2 ^ l0 lam) j)) ≤ cSpv N lam j
    rw [hbt]
theorem hcostB (T : ℕ) (hT : T ≤ 2 ^ w) {c : ℕ} (hcT : c < T) :
    OblivHT2.HTCostX (WInst.nW N lam ((c + 1) / 2 ^ l0 lam)) (mS lam) (mS lam)
      (WInst.MW hX h ((c + 1) / 2 ^ l0 lam)) (WInst.fW hX h ((c + 1) / 2 ^ l0 lam))
      (Cbx (N := N) (lam := lam) ((pJ hX hC h).tj (c + 1))) ((cCLv (tgt (KK N lam) ((c + 1) / 2 ^ l0 lam)) : ℕ) : ℝ)
      (Cbx (N := N) (lam := lam) ((pJ hX hC h).tj (c + 1))) (cSpv N lam ((pJ hX hC h).tj (c + 1))) ∧
    Cbx (N := N) (lam := lam) ((pJ hX hC h).tj (c + 1)) ≤ ((pJ hX hC h).cCB ((pJ hX hC h).tj (c + 1)) : ℝ) :=
  ⟨htcX hX h _ (X_lt (lam := lam) T hT hcT), cCB_ge N lam _⟩
theorem hAX : ∀ l < (pJ hX hC h).nX, (pJ hX hC h).xa0 + 0 + l < (withR (aJ hX hC h) (pJ hX hC h)).NP := by
  intro l hl
  have e1 : (pJ hX hC h).nX = NPv N lam := rfl
  have e2 : (withR (aJ hX hC h) (pJ hX hC h)).NP = NPv N lam := rfl
  have e3 : (pJ hX hC h).xa0 = 0 := rfl
  rw [e1] at hl; rw [e2, e3]; omega
theorem hgkX (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam) {Sim : ℕ → PMF (List Trace)}
    (B : Adversary w (NPv N lam)) (T : ℕ) (hT : T ≤ 2 ^ w)
    (hS : Close (realExp (MPv hC h) (fPv hC h) B (ipI hX hC h T)) (idealExp Sim B (ipI hX hC h T)) 0)
    (L : List Trace) (hL : L ∈ (Sim (ipI hX hC h T)).support)
    {c : ℕ} (hcT : c < T) (hd : due (2 ^ l0 lam) (c + 1) = true) :
    gokT (withR (aJ hX hC h) (pJ hX hC h)).SpP ((pJ hX hC h).CX (c + 1))
      (sumLen (bpI hX hC h T L).L ((bpI hX hC h T L).ipF c + Dict.cnt ((withR (aJ hX hC h) (pJ hX hC h)).pL c) +
        Dict.cnt ((withR (aJ hX hC h) (pJ hX hC h)).pI c)))
      ((List.range (pJ hX hC h).nX).map fun l => (bpI hX hC h T L).L.getD ((bpI hX hC h T L).ipF c +
        Dict.cnt ((withR (aJ hX hC h) (pJ hX hC h)).pL c) + Dict.cnt ((withR (aJ hX hC h) (pJ hX hC h)).pI c) + l) []) =
      true := by
  have hA := ahyp_all hX hC h c (c_lt h T c hT hcT)
  have e := ipI_succ_due hX hC h c hA hd
  obtain ⟨h1, h2⟩ := ipS_le hX hC h T hcT
  exact gokT_blk hC h ht B _ hS L hL
    (ipI hX hC h c + Dict.cnt ((aJ hX hC h).pL c) + Dict.cnt ((aJ hX hC h).pI c))
    (nAI (N := N) (lam := lam) c) (c + 1) (by omega) (by omega)
    (by omega)
theorem hfXI (c : ℕ) :
    ∀ j < (withR (aJ hX hC h) (pJ hX hC h)).L, (pJ hX hC h).xl (c + 1) j = true →
      ∀ y, (withR (aJ hX hC h) (pJ hX hC h)).csb j ≤ y →
        y < (withR (aJ hX hC h) (pJ hX hC h)).cbase j + (withR (aJ hX hC h) (pJ hX hC h)).cSp j →
      (y < (pJ hX hC h).xout ∨ (pJ hX hC h).xout + (pJ hX hC h).nX ≤ y) ∧
        (y < (withR (aJ hX hC h) (pJ hX hC h)).sbP ∨ (withR (aJ hX hC h) (pJ hX hC h)).sbP + 990 ≤ y) ∧
        ∀ (t : OblivCircuit.Circuit.Tape ((pJ hX hC h).cA (c + 1))) (m : Mem w),
          OblivCircuit.Circuit.run ((pJ hX hC h).cA (c + 1)) t m y = m y := fun j _ _ y hy _ =>
  have H := lev_out_gen (HBud.bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC j y hy
  ⟨H.1, H.2.1, fun t m => frA_gen (HBud.bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC
    (rhy hX hC h (budP w N lam) (budP w N lam) (budP w N lam) cCLv (cCBv N lam) (cCBv N lam)) (c + 1) t m y H.2.2⟩
theorem hfSI (c : ℕ) :
    ∀ j < (withR (aJ hX hC h) (pJ hX hC h)).L, (withR (aJ hX hC h) (pJ hX hC h)).full c j = true →
      (pJ hX hC h).xl (c + 1) j = false → j ≠ (pJ hX hC h).tj (c + 1) →
      ∀ y, (withR (aJ hX hC h) (pJ hX hC h)).csb j ≤ y →
        y < (withR (aJ hX hC h) (pJ hX hC h)).cbase j + (withR (aJ hX hC h) (pJ hX hC h)).cSp j →
      (y < (pJ hX hC h).xout ∨ (pJ hX hC h).xout + (pJ hX hC h).nX ≤ y) ∧
        (y < (withR (aJ hX hC h) (pJ hX hC h)).sbP ∨ (withR (aJ hX hC h) (pJ hX hC h)).sbP + 990 ≤ y) ∧
        (∀ (t : OblivCircuit.Circuit.Tape ((pJ hX hC h).cA (c + 1))) (m : Mem w),
          OblivCircuit.Circuit.run ((pJ hX hC h).cA (c + 1)) t m y = m y) ∧
        (∀ (t : OblivCircuit.Circuit.Tape ((pJ hX hC h).cB (c + 1))) (m : Mem w),
          OblivCircuit.Circuit.run ((pJ hX hC h).cB (c + 1)) t m y = m y) := fun j _ _ hx hjt y hy hy2 =>
  have H := lev_out_gen (HBud.bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC j y hy
  have hR := rhy hX hC h (budP w N lam) (budP w N lam) (budP w N lam) cCLv (cCBv N lam) (cCBv N lam)
  ⟨H.1, H.2.1, fun t m => frA_gen (HBud.bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC hR (c + 1) t m y H.2.2,
    fun t m => frB_gen (HBud.bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC hR (c + 1) t m j y hx hjt hy
      (lt_of_lt_of_eq hy2 (rfl : (withR (aJ hX hC h) (pJ hX hC h)).cbase j + (withR (aJ hX hC h) (pJ hX hC h)).cSp j =
            (hJ hX hC h).cOff j + 990 + (HBud.bI hX hC h).cSp j))⟩
theorem hD2I (c : ℕ) (vB : OblivCircuit.Circuit.Tape ((pJ hX hC h).cB (c + 1))) (m : Mem w) (mem3 : ℕ → Mem w) :
    Headline.Dict.arr (OblivCircuit.Circuit.run ((pJ hX hC h).cB (c + 1)) vB
        (WRelR6.mrgN (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) (c + 1) m mem3
          (withR (aJ hX hC h) (pJ hX hC h)).L))
      (RW hX hC h).d2 ((RW hX hC h).n2 (c + 1)) = Headline.Dict.arr m (RW hX hC h).d2 ((RW hX hC h).n2 (c + 1)) :=
  hD2_gen (HBud.bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC
    (rhy hX hC h (budP w N lam) (budP w N lam) (budP w N lam) cCLv (cCBv N lam) (cCBv N lam)) (c + 1) vB m mem3
theorem hnAI (c : ℕ) : (PbI hX hC h (QI hX hC h)).nA c = (pJ hX hC h).nX := rfl
theorem htrAI (c : ℕ) : (PbI hX hC h (QI hX hC h)).trA c =
    trAg (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) c :=
  (congrFun (PbQ_trA hX hC h) c).trans (congrFun (trAg_withR (aJ hX hC h) (pJ hX hC h)).symm c)
end inst2
end Headline.WRelR10
end
section
set_option autoImplicit false
namespace Headline.WRelR12I
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.WRelI Headline.WRelR Headline.WRelQ Headline.Access Headline.Rebuild Headline.HInst Headline.HBud Headline.RInst Headline.GRun Headline.WRelR10 Headline.WRelR4 Headline.WRelR12 Headline.WSim Headline.PRun
section step
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
def MrgI : Prop :=
  ∀ (_ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam) (O : Oracle w)
    (A : Adversary w N) (_hNL : N ≤ 2 ^ w - 1) {SimO : ℕ → PMF (List Trace)} (B : Adversary w (NPv N lam))
    (T : ℕ) (hT : T ≤ 2 ^ w)
    (_hS : Close (realExp (MPv hC h) (fPv hC h) B (ipI hX hC h T)) (idealExp SimO B (ipI hX hC h T)) 0)
    (L : List Trace) (_hL : L ∈ (SimO (ipI hX hC h T)).support)
    (c : ℕ) (hcT : c < T) (hd : due (2 ^ l0 lam) (c + 1) = true),
    MrgHyp (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) (PbI hX hC h (QI hX hC h)) (bpI hX hC h T L) O A
      (WInst.nW N lam) (WInst.MW hX h) (WInst.fW hX h) (TlS (2 ^ l0 lam) (KK N lam) T)
      (fun X => Classical.choose (WInst.hyb_ex hX h X))
      (fun X => Classical.choose (Classical.choose_spec (WInst.hyb_ex hX h X)))
      (fun X => WMerge.MT hC (WInst.layX hX hC h X))
      (fun X => PMF.uniformOfFintype (WMerge.MT hC (WInst.layX hX hC h X)))
      (WInst.mGW hX hC h (WOL.wol (PbI hX hC h (QI hX hC h)) A (WInst.n1W hX hC h)))
      (w990 h) (fPv hC h) (hlayJ hX hC h) (fCv hX h)
      (rhyp_all hX hC h (c + 1)).hLw (rhyp_all hX hC h (c + 1)).hcCE c (hMeI hX hC h T L hT hcT hd)
      (hfueI hX hC h T L hd)
end step
end Headline.WRelR12I
end
section
set_option autoImplicit false
namespace Headline.WRelR13E
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.WRelI Headline.WRelR Headline.WRelQ Headline.Access Headline.Rebuild Headline.HInst Headline.HBud Headline.RInst Headline.GRun Headline.WRelR10
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem mrgI : Headline.WRelR12I.MrgI hX hC h :=
  fun ht O A _hNL {SimO} B T hT hS L hL c hcT hd =>
    OptORAM.optorama_reb_merge hX hC h (QI hX hC h) O A T L (TlS (2 ^ l0 lam) (KK N lam) T)
      (fun X => Classical.choose (WInst.hyb_ex hX h X))
      (fun X => Classical.choose (Classical.choose_spec (WInst.hyb_ex hX h X)))
      (w990 h) (fPv hC h) (hlayJ hX hC h) (rhyp_all hX hC h (c + 1)).hLw (rhyp_all hX hC h (c + 1)).hcCE
      hT hcT hd (hgkX hX hC h ht (Sim := SimO) B T hT hS L hL hcT hd)
end Headline.WRelR13E
end
section
set_option autoImplicit false
namespace Headline.RebMI
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.WRelI Headline.WRelR Headline.WRelQ Headline.Access Headline.Rebuild Headline.HInst Headline.HBud Headline.RInst Headline.GRun Headline.WRelR10 Headline.WRelR4 Headline.WRelR12 Headline.WSim Headline.PRun Headline.PData
section step
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem stepRel_rebI_M (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam) (O : Oracle w)
    (A : Adversary w N) (hNL : N ≤ 2 ^ w - 1) {SimO : ℕ → PMF (List Trace)} (B : Adversary w (NPv N lam))
    (T : ℕ) (hT : T ≤ 2 ^ w)
    (hS : Close (realExp (MPv hC h) (fPv hC h) B (ipI hX hC h T)) (idealExp SimO B (ipI hX hC h T)) 0)
    (L : List Trace) (hL : L ∈ (SimO (ipI hX hC h T)).support)
    (c : ℕ) (hcT : c < T) (hd : due (2 ^ l0 lam) (c + 1) = true)
    (Tl : ℕ → ℕ) (Sim : ℕ → ℕ → PMF (List Trace))
    (κ : (i : ℕ) → OblivHT2.StashKernel w (WInst.nW N lam i) (mS lam) (mS lam)) (mU : ℕ → Type)
    (mν : (i : ℕ) → PMF (mU i))
    (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (WInst.nW N lam i) → OblivHT.Elem w)
    (hMrg : MrgHyp (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) (PbI hX hC h (QI hX hC h)) (bpI hX hC h T L) O A
      (WInst.nW N lam) (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ mU mν mG (w990 h) (fPv hC h) (hlayJ hX hC h) (fCv hX h)
      (rhyp_all hX hC h (c + 1)).hLw (rhyp_all hX hC h (c + 1)).hcCE c (hMeI hX hC h T L hT hcT hd)
      (hfueI hX hC h T L hd)) :
    WSim.StepRel (WPW (PbI hX hC h (QI hX hC h)) A (WInst.nW N lam) (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ mU mν mG) O
      (aJ hX hC h).NP (aJ hX hC h).hNP
      (νAccM (aJ hX hC h) (pJ hX hC h) O (fBv hX h) (fCv hX h) (fCv hX h))
      (progAccM (aJ hX hC h) (pJ hX hC h) O (fBv hX h) (fCv hX h) (fCv hX h)) A
      (fun k => L.getD k []) (acc (2 ^ l0 lam) (KK N lam) WOL.glue T)
      (RelA (withR (aJ hX hC h) (pJ hX hC h)) (PbI hX hC h (QI hX hC h)) (bpI hX hC h T L)
        (WPW (PbI hX hC h (QI hX hC h)) A (WInst.nW N lam) (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ mU mν mG)
        (fun r => r) O WOL.glue) c := by
  have hA := ahyp_all hX hC h c (c_lt h T c hT hcT)
  have hdA : (aJ hX hC h).due (c + 1) = true := by rw [due_eq]; exact hd
  have hgk := gkL_of_supp hX hC h ht B T hT hS L hL
  have HA := hypA_gen (hJ hX hC h) (pJ hX hC h) (QI hX hC h) (srcsI hX hC h) T L (ipI hX hC h) c (NL := N) hA (K_le_N h)
    (by have := Nat.two_pow_pos w; omega)
    (by rw [nbB_eq]; exact lt_of_le_of_lt (nEf_le hX hC h c) (Nat.lt_pow_succ_log_self (by norm_num) _))
    (NPb hX hC h c) (hgk c hcT).1
  have HC := hypCR_gen (hJ hX hC h) (pJ hX hC h) (QI hX hC h) (srcsI hX hC h) T L (ipI hX hC h) c hA
    (by rw [P0_eq]; exact P0_pos) (by rw [P0_eq, lv_eq]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
    (NPb hX hC h c) (dueJ hX hC h hd) (hgk c hcT).2
  have hcB := hcostB hX hC h T hT hcT
  exact OptORAM.optorama_reb_generic (aJ hX hC h) (pJ hX hC h) (RW hX hC h) (PbI hX hC h (QI hX hC h)) (bpI hX hC h T L) O A
    (WInst.nW N lam) (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ mU mν mG (fPv hC h) (fBv hX h) (fCv hX h) (fCv hX h)
    (hlayJ hX hC h) (hdisJ hX hC h) (HLJ hX hC h) c ⟨hA, fun _ => rhyp_all hX hC h (c + 1)⟩ hdA hcT rfl
    (P0pos hX hC h) (K_pos h) (dueJ hX hC h hd) (hJ hX hC h).nbB HA HC (K_le_N h)
    (xlR (KK N lam) ((c + 1) / 2 ^ l0 lam)) (fun _ => rfl)
    (fun j hj => levRI hX hC h (QI hX hC h) T L hT c hcT hd j hj)
    (fun j _ hf => hf) (fun j _ hf => hMI hX hC h T c j hT hcT hf) (fun j _ hf => hfuI hX hC h c j hf)
    (hxfI hX hC h hd) (hMeI hX hC h T L hT hcT hd) (hfueI hX hC h T L hd) (hbtI hX hC h T L c)
    (WRelR10.hcostE hX hC h T L hT hcT _) (hAX hX hC h) (hgkX hX hC h ht B T hT hS L hL hcT hd)
    (hnAI hX hC h c) (htrAI hX hC h c) (hsrcI hX hC h (QI hX hC h) hd T L) (hfXI hX hC h c) (hfSI hX hC h c)
    (hImg_gen (HBud.bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC
      (rhy hX hC h (budP w N lam) (budP w N lam) (budP w N lam) cCLv (cCBv N lam) (cCBv N lam)) T L (ipI hX hC h) c)
    (hD2I hX hC h c) (hypBI hX hC h T L hd) (WRelR10.hMB hX hC h T hT hcT hd) (WRelR10.hfuB hX hC h)
    ⟨_, _, _, _, hcB.1, le_rfl, hcB.2⟩ (hypDI hX hC h ht B T hT hS L hL hcT hd) hMrg
end step
end Headline.RebMI
end
section
set_option autoImplicit false
namespace Headline.Pub
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelI Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.WIdeal Headline.PData
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem step_reb (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam) (O : Oracle w) (A : Adversary w N)
    (hNL : N ≤ 2 ^ w - 1) {Sim : ℕ → PMF (List Trace)} (B : Adversary w (NPv N lam)) (T : ℕ) (hT : T ≤ 2 ^ w)
    (hS : Close (realExp (MPv hC h) (fPv hC h) B (ipI hX hC h T)) (idealExp Sim B (ipI hX hC h T)) 0)
    (L : List Trace) (hL : L ∈ (Sim (ipI hX hC h T)).support) (c : ℕ) (hcT : c < T)
    (hd : due (2 ^ l0 lam) (c + 1) = true) : StepI hX hC h A T L O c :=
  RebMI.stepRel_rebI_M hX hC h ht O A hNL (SimO := Sim) B T hT hS L hL c hcT hd (TlS (2 ^ l0 lam) (KK N lam) T)
    (fun X => Classical.choose (WInst.hyb_ex hX h X))
    (fun X => Classical.choose (Classical.choose_spec (WInst.hyb_ex hX h X)))
    (fun X => WMerge.MT hC (WInst.layX hX hC h X))
    (fun X => PMF.uniformOfFintype (WMerge.MT hC (WInst.layX hX hC h X)))
    (WInst.mGW hX hC h (WOL.wol (PbI hX hC h (WRelQ.QI hX hC h)) A (WInst.n1W hX hC h)))
    (WRelR13E.mrgI hX hC h ht O A hNL (SimO := Sim) B T hT hS L hL c hcT hd)
end inst
end Headline.Pub
end

-- ===== solution =====
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelI
  Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.WIdeal
  Headline.PData
open Headline Headline.Pub

variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)

theorem solution (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam) (O : Oracle w) (A : Adversary w N)
    (hNL : N ≤ 2 ^ w - 1) {Sim : ℕ → PMF (List Trace)} (B : Adversary w (NPv N lam)) (T : ℕ) (hT : T ≤ 2 ^ w)
    (hS : Close (realExp (MPv hC h) (fPv hC h) B (ipI hX hC h T)) (idealExp Sim B (ipI hX hC h T)) 0)
    (L : List Trace) (hL : L ∈ (Sim (ipI hX hC h T)).support) (c : ℕ) (hcT : c < T)
    (hd : due (2 ^ l0 lam) (c + 1) = true) : StepI hX hC h A T L O c :=
  @Headline.Pub.step_reb w N lam hX hC h ht O A hNL Sim B T hT hS L hL c hcT hd
